import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s27466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371657641756916432920) (lf 57349) (lf 57349)) (node (lf 7852204083) (lf 1004392885984198664) (lf 7852204083) (lf 7852204083)) (node (lf 1080987069898670284) (lf 1153022670682914852) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2089207)) (node (node (lf 11476787339) (lf 7527109338470707314718) (lf 11476787339) (lf 11476787339)) (node (lf 34638576115755) (lf 1004407182856798264) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 828755793951522858) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227907)) (node (node (lf 2080595987) (lf 1080977167783411752) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 1153019370268934152) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1153022671622438962) (lf 15369543845) (lf 15369543845)) (lf 3424585)) (node (node (lf 11611234443) (lf 8855392020763685584954) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 129754184122388) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182222) (lf 1153052360450097232) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 1144021517937393688))) (node (node (node (lf 1335443) (lf 9371765728147973521432) (lf 1335443) (lf 1335443)) (node (lf 7852040213) (lf 122609505796116) (lf 7852040213) (lf 7852040213)) (node (lf 134154915848402) (lf 9002947946860493013028) (lf 134154915848402) (lf 134154915848402)) (lf 17248985273)) (node (node (lf 13892706443) (lf 7600977379558972555294) (lf 13892706443) (lf 13892706443)) (node (lf 69823350956091) (lf 140751649931332) (lf 69823350956091) (lf 69823350956091)) (node (lf 2089183) (lf 8707800044979138199594) (lf 2089183) (lf 2089183)) (lf 3522833)) (node (node (lf 12953313433) (lf 8265069181109560524844) (lf 12953313433) (lf 12953313433)) (node (lf 8412634141899923931268) (lf 1153035862943596552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 140749836877880) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 11879686309) (lf 8855365002464456196160) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465414) (lf 17180360724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1974385) (lf 1597480))) (node (node (node (lf 1543577607) (lf 109961363914776) (lf 1543577607) (lf 1543577607)) (node (lf 101717107859607) (lf 140751649669156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 828753594928267302) (lf 1728711) (lf 1728711)) (lf 17114816747)) (node (node (lf 5704425491) (lf 864791188308672552) (lf 5704425491) (lf 5704425491)) (node (lf 12819325111) (lf 6272631650169745866760) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 104465416306748) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 88255274378863047984037892) (lf 8265006136212335362102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 96766553194510) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1044942872669356092) (lf 16040960235) (lf 16040960235)) (lf 3244397)) (node (node (lf 16040419495) (lf 9371873840927309676616) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 7674593222366639472676) (lf 1712209) (lf 1712209)) (lf 132507057856721) (lf 13087752250))) (node (node (node (lf 2751668233) (lf 139648178307096) (lf 2751668233) (lf 2751668233)) (node (lf 35737953558569) (lf 14161412156) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 8707908129171172032550) (lf 14564368585) (lf 14564368585)) (lf 140204578824383)) (node (node (lf 6715326495144419672198) (lf 1008911876090232872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028284) (lf 8707610875103090622472) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 140750643134532) (lf 7852597349) (lf 7852597349)) (lf 3359035)) (node (node (lf 22542605918217) (lf 7822284280641524072506) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 1153051256509267982) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 8560226103384309628990) (lf 132507057873069) (lf 132507057873069)) (lf 3416479)) (node (node (lf 132504104607917) (lf 116562057658446) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 936845490522816548) (lf 62128917192777) (lf 62128917192777)) (lf 111830139851395719213236274) (lf 1080977173353726030)))) (node (node (node (node (lf 1106053) (lf 918817891967893528) (lf 1106053) (lf 1106053)) (node (lf 3422855189) (lf 1044957718224109576) (lf 3422855189) (lf 3422855189)) (node (lf 1745107) (lf 1062939679261163556) (lf 1745107) (lf 1745107)) (lf 16577880247)) (node (node (lf 1679499) (lf 102265185058846) (lf 1679499) (lf 1679499)) (node (lf 138001260109995) (lf 122608297689148) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 8707691958588081111082) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 14227767336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 8707691939896383438856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 140749434224690) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 15772115115) (lf 123157785346106) (lf 15772115115) (lf 15772115115)) (node (lf 12249124504285802504260) (lf 855781789896425492) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 140203907735783) (lf 878301993499017246))) (node (node (node (lf 4630585349) (lf 8264979098121896673304) (lf 4630585349) (lf 4630585349)) (node (lf 34638307680295) (lf 116010289233956) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 1153049058962374692) (lf 974937) (lf 974937)) (lf 17248755897)) (node (node (lf 927828394254614662) (lf 8265069173412979130398) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638576148511) (lf 1098994321514725456) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 1153049059365027882) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473689)) (node (node (lf 123158188507288) (lf 131952938975276) (lf 123158188507288) (lf 123158188507288)) (node (lf 5302198343) (lf 1153051256106614792) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 8560226100085774745656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490145)) (node (node (lf 11879669927) (lf 116561118134336) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644899552838074382) (lf 1062963868517138452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129722695761) (lf 878307492667850806))) (node (node (node (lf 9597689991) (lf 8855355973274968883224) (lf 9597689991) (lf 9597689991)) (node (lf 100617327796375) (lf 1004403883113906214) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 855775192826740774) (lf 2023647) (lf 2023647)) (lf 1144052310303654074)) (node (node (lf 2080579607) (lf 12214255656) (lf 2080579607) (lf 2080579607)) (node (lf 17114325179) (lf 7010501413119470108680) (lf 17114325179) (lf 17114325179)) (node (lf 1925351) (lf 129754184122428) (lf 1925351) (lf 1925351)) (lf 3326247)) (node (node (lf 1026915284114751620) (lf 7600977392753112088630) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 7010591488410552565774) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 1062963868517138492) (lf 16846282987) (lf 16846282987)) (lf 3211631)) (node (node (lf 12819161231) (lf 123158724870216) (lf 12819161231) (lf 12819161231)) (node (lf 5436465229) (lf 1153012775078117412) (lf 5436465229) (lf 5436465229)) (lf 132507057660081) (lf 1008913531800387648))) (node (node (node (lf 79791760605869319544422404) (lf 927828389891735582) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362543129) (lf 122609506582608) (lf 4362543129) (lf 4362543129)) (node (lf 1843417) (lf 828759099868381226) (lf 1843417) (lf 1843417)) (lf 9445881518900173848766)) (node (node (lf 10330573011789929414664) (lf 918844280247222312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575609) (lf 765686707470549000) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 1098992670099800144) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 57727112241161) (lf 9371810782835944980538) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 90163980304404) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057627309) (lf 1153035866567475262) (lf 132507057627309) (lf 132507057627309)) (lf 3441023)) (node (node (lf 102816619585683) (lf 9371954909019137376334) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858317001) (lf 1098975077108449316) (lf 114912858317001) (lf 114912858317001)) (lf 16577880243) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 1080947480969150488) (lf 1597573) (lf 1597573)) (node (lf 4094107669) (lf 122606552645652) (lf 4094107669) (lf 4094107669)) (node (lf 1744981) (lf 7674701308757696561188) (lf 1744981) (lf 1744981)) (lf 17249001717)) (node (node (lf 13758734469) (lf 8265006123018195828766) (lf 13758734469) (lf 13758734469)) (node (lf 137451504287914) (lf 17181597756) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510321741) (lf 936842186350624810) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 86441664369572064459407374) (lf 17046683688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 1044909887320457224) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1153035865762168882) (lf 15638257863) (lf 15638257863)) (lf 3539279)) (node (node (lf 59926403964965) (lf 7600959383852160712768) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 855785088431357972) (lf 15906480331) (lf 15906480331)) (lf 17114734831) (lf 1008913529518686238))) (node (node (node (lf 1122437) (lf 7379562404179991855128) (lf 1122437) (lf 1122437)) (node (lf 93696104703966975552176150) (lf 1004403882979688484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 581655) (lf 1153055656032239652) (lf 581655) (lf 581655)) (lf 1153056760913395896)) (node (node (lf 18254266382) (lf 116558836432926) (lf 18254266382) (lf 18254266382)) (node (lf 106115691405495) (lf 140753059340392) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272273) (lf 97868346523698) (lf 15101272273) (lf 15101272273)) (lf 3408159)) (node (node (lf 417827) (lf 7527109351664846848054) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 8707601871202370748430) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 1153049060304551992) (lf 15638257865) (lf 15638257865)) (lf 3195235)) (node (node (lf 12819243175) (lf 9371954901322555981888) (lf 12819243175) (lf 12819243175)) (node (lf 114912858267791) (lf 140753326931988) (lf 114912858267791) (lf 114912858267791)) (lf 132507192107217) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 8855364980474223640600) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 116010289283114) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 1062940778772791334) (lf 2023575) (lf 2023575)) (lf 14093884496544365527102)) (node (node (lf 10671562903) (lf 927843783054671912) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 8781388844198808289288) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 936853187909517374) (lf 1925315) (lf 1925315)) (lf 3244331)) (node (node (lf 10847144904496058220550) (lf 9371873831031705026614) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119311039013061) (lf 936826793187835918) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 1062977062656868412) (lf 15772246187) (lf 15772246187)) (lf 3457393)) (node (node (lf 1071961176731369638) (lf 8265069198701746569292) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6510223439) (lf 7010528450110397169700) (lf 6510223439) (lf 6510223439)) (lf 141303419117745) (lf 1144021520621748288))) (node (node (node (lf 109960357789828) (lf 94568603549726) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953526455) (lf 129757338796140) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1044931881982558250) (lf 761931) (lf 761931)) (lf 17249067201)) (node (node (lf 10268893321) (lf 1080973869248479272) (lf 10268893321) (lf 10268893321)) (node (lf 17248559295) (lf 828759097586679816) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 140753059053672) (lf 16443580645) (lf 16443580645)) (lf 3506497)) (node (node (lf 57728185999369) (lf 9371846811632964010042) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 140748494503956) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 1153055657777070142) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 878288798956634136)) (node (node (lf 837769598262853778) (lf 123159530176596) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595529) (lf 7010564478907416199204) (lf 132505178595529) (lf 132505178595529)) (lf 7852679253) (lf 1144037463741677664)))) (node (node (node (node (lf 1597575) (lf 7084369463003828371480) (lf 1597575) (lf 1597575)) (node (lf 7852204053) (lf 122607894986772) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632852) (lf 1153025969217847332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249001657)) (node (node (lf 2080497671) (lf 7822320294045380313118) (lf 2080497671) (lf 2080497671)) (node (lf 4362575917) (lf 1062965523287736382) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 140748897353770) (lf 1040479) (lf 1040479)) (lf 3408145)) (node (node (lf 999903581552427150) (lf 7600959372857044434988) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125908377247941) (lf 8560145008904202862600) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1044936275599523896) (lf 16040911015) (lf 16040911015)) (lf 3408215)) (node (node (lf 11879686315) (lf 8265060184905422045248) (lf 11879686315) (lf 11879686315)) (node (lf 15906480325) (lf 104457765879828) (lf 15906480325) (lf 15906480325)) (lf 17114718439) (lf 102265520603176))) (node (node (node (lf 1613957) (lf 105563317338136) (lf 1613957) (lf 1613957)) (node (lf 135802102669491) (lf 1004417077119418404) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 828759099599945766) (lf 1827033) (lf 1827033)) (lf 2056315)) (node (node (lf 3422724115) (lf 9372026940224896368670) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117047) (lf 828737101985120264) (lf 140200686117047) (lf 140200686117047)) (node (lf 843877) (lf 936849889374634040) (lf 843877) (lf 843877)) (lf 3522847)) (node (node (lf 1466531) (lf 8855274924974350483510) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 765690006005432334) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 1044939574134423612) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309929)) (node (node (lf 16040583345) (lf 8265060189303468556360) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 792724804888477732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419363537) (lf 900822190994817082))) (node (node (node (lf 13356032135) (lf 8855446045267516456984) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 1062965521945559082) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1153025969352065062) (lf 6510288969) (lf 6510288969)) (lf 141304358985967)) (node (node (lf 12282159251) (lf 1144016568389681192) (lf 12282159251) (lf 12282159251)) (node (lf 35738356260921) (lf 6789149491433807593480) (lf 35738356260921) (lf 35738356260921)) (node (lf 1597603) (lf 140750240481342) (lf 1597603) (lf 1597603)) (lf 3359031)) (node (node (lf 15503646887) (lf 9371954895824997842998) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 140747018305550) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429734148749317144652) (lf 1099008059235991612) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3252619)) (node (node (lf 1071961176328683662) (lf 8855446073854818779212) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436448841) (lf 828759099465728036) (lf 5436448841) (lf 5436448841)) (lf 9445818464107209818288) (lf 1144024269602144328))) (node (node (node (lf 2885804043) (lf 100066161770526) (lf 2885804043) (lf 2885804043)) (node (lf 1531963) (lf 17181696176) (lf 1531963) (lf 1531963)) (node (lf 679963) (lf 140749300908074) (lf 679963) (lf 679963)) (lf 17248952513)) (node (node (lf 14563877001) (lf 1080976068271767592) (lf 14563877001) (lf 14563877001)) (node (lf 17248559281) (lf 1044931879700856840) (lf 17248559281) (lf 17248559281)) (node (lf 15906676933) (lf 140753461706862) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 10994736881380184383522) (lf 7822347331036307374138) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15772278987) (lf 101166881374228) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 8707908152260916215888) (lf 69826572574799) (lf 69826572574799)) (lf 918841536568459288)) (node (node (lf 8929061901273685835922) (lf 131956428636256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353741) (lf 7674674287159932289060) (lf 132506252353741) (lf 132506252353741)) (lf 2023543) (lf 17047249022))))) (node (node (node (node (node (lf 90117) (lf 819738698689347608) (lf 90117) (lf 90117)) (node (lf 4094058533) (lf 1004393985495842824) (lf 4094058533) (lf 4094058533)) (node (lf 1080987069898670280) (lf 855774093315112996) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2023655)) (node (node (lf 13624270987) (lf 7822257243650597011486) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665754) (lf 1004417078461595704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827019) (lf 7231952432688632627242) (lf 1827019) (lf 1827019)) (lf 3252619)) (node (node (lf 2080595979) (lf 13825065000) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 828737102253850632) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 855781789896507442) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457353)) (node (node (lf 15772000427) (lf 116560715481146) (lf 15772000427) (lf 15772000427)) (node (lf 12249052440094493458500) (lf 17181310996) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140203907735787) (lf 1153055658985029712) (lf 140203907735787) (lf 140203907735787)) (lf 89620801191966))) (node (node (node (lf 1597587) (lf 7379535382582227583000) (lf 1597587) (lf 1597587)) (node (lf 11363716799950966112276) (lf 17181597716) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 134154714497220) (lf 1153035864822644772) (lf 134154714497220) (lf 134154714497220)) (lf 16443580601)) (node (node (lf 10671480967) (lf 8265060166213724373022) (lf 10671480967) (lf 10671480967)) (node (lf 35738356211743) (lf 1044951125986181200) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826975) (lf 8781587021274110623786) (lf 1826975) (lf 1826975)) (lf 3375385)) (node (node (lf 1581209) (lf 113261241024556) (lf 1581209) (lf 1581209)) (node (lf 8412670170696942895236) (lf 8707908112678497615880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 7674701319752812838968) (lf 62129453998121) (lf 62129453998121)) (lf 3408225)) (node (node (lf 130304007577765) (lf 113262583201856) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 936853181466918932) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856946281) (lf 11544059948))) (node (node (node (lf 2617319431) (lf 9371846792941266337816) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 140752454975524) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 7674674288259443916838) (lf 2023635) (lf 2023635)) (lf 17114816699)) (node (node (lf 46730922074117) (lf 900819985864507432) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015911309471) (lf 792723703497785352) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 107763951239228) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 94569074278532) (lf 105565330604086) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135164195684672269221896) (lf 936845489046421518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 1071964470836232252) (lf 16846266603) (lf 16846266603)) (lf 3309933)) (node (node (lf 12819193999) (lf 116561655005256) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 8560036937906308562980) (lf 44535523156041) (lf 44535523156041)) (lf 132507057856689) (lf 1144021520219095098))) (node (node (node (lf 4899151881) (lf 819741997224230942) (lf 4899151881) (lf 4899151881)) (node (lf 35737953558553) (lf 14966718524) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777877) (lf 8781695105466144456742) (lf 1777877) (lf 1777877)) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 1080969471201902632) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 8781397851398063046664) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 1044949474571255888) (lf 7047258181) (lf 7047258181)) (lf 3391803)) (node (node (lf 57727112241189) (lf 8265006138411358617658) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 96768029392916) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307900154029) (lf 8707800055974254477374) (lf 130307900154029) (lf 130307900154029)) (lf 3359103)) (node (node (lf 131954281685164) (lf 9371900865823608832078) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510223433) (lf 1044931881579905060) (lf 6510223433) (lf 6510223433)) (lf 16577896691) (lf 13825761358)))) (node (node (node (node (lf 1138821) (lf 927825091356852248) (lf 1138821) (lf 1138821)) (node (lf 7852154917) (lf 140751649439752) (lf 7852154917) (lf 7852154917)) (node (lf 1728707) (lf 1071946878650122276) (lf 1728707) (lf 1728707)) (lf 17114783975)) (node (node (lf 13758734475) (lf 9371783745845017919518) (lf 13758734475) (lf 13758734475)) (node (lf 104466155454634) (lf 122609505796156) (lf 104466155454634) (lf 104466155454634)) (node (lf 2056395) (lf 8781478934883053535274) (lf 2056395) (lf 2056395)) (lf 3178761)) (node (node (lf 10551960982613777399830) (lf 15033172008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 1153022668803866632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 8707718984583891894322) (lf 7449927719) (lf 7449927719)) (lf 3408207)) (node (node (lf 8633913990596238000266) (lf 9371954898024021098554) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432139) (lf 1098976173398310932) (lf 14027432139) (lf 14027432139)) (lf 132507192058063) (lf 878307491057238046))) (node (node (node (lf 2483200005) (lf 8855274908481676066840) (lf 2483200005) (lf 2483200005)) (node (lf 93694038668630720082395158) (lf 122607359000612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729111) (lf 8781713118765142343716) (lf 729111) (lf 729111)) (lf 15638143161)) (node (node (lf 5435940873) (lf 113260301500446) (lf 5435940873) (lf 5435940873)) (node (lf 69823216705591) (lf 1099000918584492112) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457348696) (lf 8781713122063677227050) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490073)) (node (node (lf 303139) (lf 139649520484396) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 1153055654153191432) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960348811304) (lf 8707800052675719594040) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3514795)) (node (node (lf 12819243179) (lf 9371900858127027437632) (lf 12819243179) (lf 12819243179)) (node (lf 131405666967755) (lf 1098992666072973332) (lf 131405666967755) (lf 131405666967755)) (lf 1657386792662138960) (lf 900827140072210486))) (node (node (node (lf 10134560903) (lf 112160387203096) (lf 10134560903) (lf 10134560903)) (node (lf 135801968418983) (lf 950373881725190182) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 882796790993616934) (lf 1826967) (lf 1826967)) (lf 2089087)) (node (node (lf 3691192343) (lf 1144014369366392872) (lf 3691192343) (lf 3691192343)) (node (lf 140200551866527) (lf 7674584199774221926408) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 130853695766588) (lf 1990887) (lf 1990887)) (lf 3424553)) (node (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8707691943194918322190) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1071971067906097212) (lf 16040943819) (lf 16040943819)) (lf 3244399)) (node (node (lf 16040386703) (lf 131954818023496) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 792727003911766052) (lf 53331750412361) (lf 53331750412361)) (lf 141303419314385) (lf 1080971125838446656))) (node (node (node (lf 110511187370119) (lf 1008893184392364062) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825541145) (lf 127557510234216) (lf 3825541145) (lf 3825541145)) (node (lf 1777865) (lf 96768432242730) (lf 1777865) (lf 1777865)) (lf 9408965512754617893054)) (node (node (lf 10330573028832560988180) (lf 927851479636181032) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197744825) (lf 8560054936911655288840) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 140751448440912) (lf 7852564549) (lf 7852564549)) (lf 3408193)) (node (node (lf 31338833158153) (lf 7600959380553625829434) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262138234951729288) (lf 855774093314916372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307497500845) (lf 1153049060707205182) (lf 130307497500845) (lf 130307497500845)) (lf 3473791)) (node (node (lf 133603213631667) (lf 131955220676686) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573325) (lf 140749300858916) (lf 123709085573325) (lf 123709085573325)) (lf 16846315699) (lf 1080987068958376032)))) (node (node (node (node (lf 1138823) (lf 10200875032) (lf 1138823) (lf 1138823)) (node (lf 7852236857) (lf 116009885581332) (lf 7852236857) (lf 7852236857)) (node (lf 64327135043605) (lf 8560145024297365651492) (lf 64327135043605) (lf 64327135043605)) (lf 16577896681)) (node (node (lf 1679533) (lf 8855301933377975222302) (lf 1679533) (lf 1679533)) (node (lf 4362575931) (lf 17180647484) (lf 4362575931) (lf 4362575931)) (node (lf 6241820749) (lf 1044928579018129450) (lf 6241820749) (lf 6241820749)) (lf 3211535)) (node (node (lf 10671546511) (lf 100067101294636) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 1062924286098374664) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1153055656971763762) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 59927477723179) (lf 8265042170506912530496) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323589) (lf 936849882931986452) (lf 130306155323589) (lf 130306155323589)) (lf 16175194319) (lf 10940039198))) (node (node (node (lf 11074084997) (lf 7527136356769936703512) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091763) (lf 116009483075620) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 765703200144965670) (lf 974871) (lf 974871)) (lf 1108019664322756792)) (node (node (lf 149538950201352) (lf 123155906297886) (lf 149538950201352) (lf 149538950201352)) (node (lf 12953575611) (lf 140753059438696) (lf 12953575611) (lf 12953575611)) (node (lf 17248821465) (lf 140749435174962) (lf 17248821465) (lf 17248821465)) (lf 3440927)) (node (node (lf 1351843) (lf 7600896327959819272246) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 747675607495917582) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 8781713129760258621496) (lf 16175145189) (lf 16175145189)) (lf 3178857)) (node (node (lf 11879637135) (lf 131954281152576) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967695) (lf 140753461166100) (lf 131405666967695) (lf 131405666967695)) (lf 132507192107185) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 113259898847256) (lf 11208351879) (lf 11208351879)) (node (lf 9076626847213796245654) (lf 122607359049770) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 1071947978161750054) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884494345342271550)) (node (node (lf 10268893319) (lf 1008908577555300392) (lf 10268893319) (lf 10268893319)) (node (lf 17114325151) (lf 1153011673687425032) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 1044939578966605886) (lf 1925283) (lf 1925283)) (lf 3309867)) (node (node (lf 88859811120682653817520134) (lf 116560447045686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 1044913185855340558) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 1071984262045827132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023)) (node (node (lf 1071953479747289230) (lf 8855365009061525962828) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 7583965263) (lf 7674611236765148987428) (lf 7583965263) (lf 7583965263)) (lf 9445818464107210014928) (lf 1008916280780783688))) (node (node (node (lf 109961364447366) (lf 6863008537417445982238) (lf 109961364447366) (lf 109961364447366)) (node (lf 12416639129) (lf 130856045117550) (lf 12416639129) (lf 12416639129)) (node (lf 1007709) (lf 1062946280492073002) (lf 1007709) (lf 1007709)) (lf 141304358904033)) (node (node (lf 12416393367) (lf 13422362664) (lf 12416393367) (lf 12416393367)) (node (lf 12953526449) (lf 96766150541320) (lf 12953526449) (lf 12953526449)) (node (lf 15638241477) (lf 1071986465498316908) (lf 15638241477) (lf 15638241477)) (lf 3522881)) (node (node (lf 10920724715757726105608) (lf 7600977394952135344186) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5302231115) (lf 96768432095252) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 8707800059272789360708) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 837759151089598488)) (node (node (lf 1089973376620322978) (lf 131955623329876) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132506252353743) (lf 9002812838871671652388) (lf 132506252353743) (lf 132506252353743)) (lf 16443662549) (lf 16107724912)))) (node (node (node (node (lf 1204363) (lf 7600878297068635340824) (lf 1204363) (lf 1204363)) (node (lf 4093943829) (lf 14160461844) (lf 4093943829) (lf 4093943829)) (node (lf 134704738771141) (lf 1153029267752779812) (lf 134704738771141) (lf 134704738771141)) (lf 16577798329)) (node (node (lf 5301854223) (lf 8265042151815214858270) (lf 5301854223) (lf 5301854223)) (node (lf 1564735) (lf 1071972722542493758) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 8707718980185845383210) (lf 778271) (lf 778271)) (lf 3440913)) (node (node (lf 1302681) (lf 8265042159511796252716) (lf 1302681) (lf 1302681)) (node (lf 117111747289221) (lf 1153025967338799112) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 1062950674377441336) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 11611234469) (lf 112163071557696) (lf 11611234469) (lf 11611234469)) (node (lf 1062963875027697860) (lf 114354578489364) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16040911055) (lf 107214866432040))) (node (node (node (lf 13221798021) (lf 7600959361861928157208) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091751) (lf 1044957720103157796) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 96768163807270) (lf 1777863) (lf 1777863)) (lf 8523833459)) (node (node (lf 12013723795) (lf 139648580960286) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 855758700151996424) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 1044936280431722552) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 1351717) (lf 102266795671606) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 8560054940210190172174) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1062953972912341052) (lf 7449976939) (lf 7449976939)) (lf 3342697)) (node (node (lf 16040468623) (lf 8855355999663247949896) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 6789149506826970382372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419363505) (lf 1080966176089964602))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362543159) (lf 1098994318964588586) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 8560226090190170095654) (lf 6510288921) (lf 6510288921)) (lf 141304358985919)) (node (node (lf 10671546503) (lf 900825483422728232) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 747672308961034248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 936856486444400708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 15503515783) (lf 131953610063926) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 1153025967741452302) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 140753326932028) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3449251)) (node (node (lf 12953460909) (lf 123158993305676) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192781) (lf 96768029589540) (lf 62128917192781) (lf 62128917192781)) (lf 9445818464106941382832) (lf 13691543628))) (node (node (node (lf 1171595) (lf 9371765731446508404766) (lf 1171595) (lf 1171595)) (node (lf 34638710399027) (lf 116010422599730) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007691) (lf 801734196187250730) (lf 1007691) (lf 1007691)) (lf 1157564758318907584)) (node (node (lf 14564139161) (lf 13690830888) (lf 14564139161) (lf 14564139161)) (node (lf 1153027620231119024) (lf 1062946278210371592) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 140753864360052) (lf 15906676901) (lf 15906676901)) (lf 3227973)) (node (node (lf 10994736873683535806474) (lf 8855364999165921312826) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197963) (lf 11811651604) (lf 13893197963) (lf 13893197963)) (node (lf 110621361578709332567834702) (lf 1153049061915164752) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 1008913529116033048)) (node (node (lf 4094107699) (lf 9372026976508780085344) (lf 4094107699) (lf 4094107699)) (node (lf 132506252353737) (lf 8560118002699601379364) (lf 132506252353737) (lf 132506252353737)) (lf 8523800691) (lf 7379409281792660979736))))) (node (node (node (node (node (lf 90119) (lf 837753097467265048) (lf 90119) (lf 90119)) (node (lf 4094058517) (lf 116010289004552) (lf 4094058517) (lf 4094058517)) (node (lf 1080987069898653896) (lf 936838887815741476) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2023607)) (node (node (lf 13624500363) (lf 8264979101420431556638) (lf 13624500363) (lf 13624500363)) (node (lf 105015911276715) (lf 1044957721445335096) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 7674674290458467172394) (lf 2056415) (lf 2056415)) (lf 3326211)) (node (node (lf 3959676955) (lf 1144027563506122792) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 7674674271766769500168) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1062947375842558002) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 129205167038635) (lf 9371900854828492554298) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124497688531386436) (lf 828760191729549332) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192090831) (lf 1153051262549065832) (lf 132507192090831) (lf 132507192090831)) (lf 107212987236382))) (node (node (node (lf 7158066364012550996100) (lf 7600896311467144855576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 1004393987374891044) (lf 1499191) (lf 1499191)) (node (lf 729171) (lf 8707908128071660404772) (lf 729171) (lf 729171)) (lf 16443449529)) (node (node (lf 13892706439) (lf 112160789856286) (lf 13892706439) (lf 13892706439)) (node (lf 69823350956087) (lf 1062965524495695952) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1153035865225297962) (lf 1843297) (lf 1843297)) (lf 3408153)) (node (node (lf 1843353) (lf 116559775957036) (lf 1843353) (lf 1843353)) (node (lf 8412670172895966150788) (lf 8781695088973470040072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040712) (lf 1153025970560024632) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440993)) (node (node (lf 15906250925) (lf 9371873836529263165504) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929465358) (lf 140750239547412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946257) (lf 13087637548))) (node (node (node (lf 4764803079) (lf 7600977376260437671960) (lf 4764803079) (lf 4764803079)) (node (lf 105015642841255) (lf 116010289250342) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 8560118003799113007142) (lf 1728663) (lf 1728663)) (lf 16846315707)) (node (node (lf 5704458261) (lf 927841584031383592) (lf 5704458261) (lf 5704458261)) (node (lf 140200551866551) (lf 6789140484234552836104) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876163) (lf 114361021104188) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 125355869642914) (lf 9371810780636921724982) (lf 125355869642914) (lf 125355869642914)) (node (lf 99135754527527676485877768) (lf 140749300678670) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 140750642249788) (lf 15906726091) (lf 15906726091)) (lf 3342701)) (node (node (lf 16040583339) (lf 9371900862525073948744) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412365) (lf 8707610890496253411364) (lf 53331750412365) (lf 53331750412365)) (lf 141303419347153) (lf 918841539252813888))) (node (node (node (lf 4899282953) (lf 837756396002148382) (lf 4899282953) (lf 4899282953)) (node (lf 31339772715033) (lf 116011631509572) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 1153049059096592422) (lf 14564368537) (lf 14564368537)) (lf 9445881521099733975230)) (node (node (lf 31337759285257) (lf 12885426216) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223011896) (lf 1153012773199069192) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258149) (lf 1062963873080770640) (lf 7047258149) (lf 7047258149)) (lf 3506491)) (node (node (lf 31338833174537) (lf 8855301948771138011194) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769540) (lf 801730896981164052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057823949) (lf 8781587032269226901566) (lf 132507057823949) (lf 132507057823949)) (lf 3383707)) (node (node (lf 1466419) (lf 8855446074954330406990) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 1062946280089419812) (lf 7583965257) (lf 7583965257)) (lf 16846332147) (lf 13826023502)))) (node (node (node (node (lf 1204357) (lf 954846689523728408) (lf 1204357) (lf 1204357)) (node (lf 7852154901) (lf 140752454746120) (lf 7852154901) (lf 7852154901)) (node (lf 1990867) (lf 1098968476816998436) (lf 1990867) (lf 1990867)) (lf 17114783927)) (node (node (lf 1417349) (lf 7600923336363444011038) (lf 1417349) (lf 1417349)) (node (lf 137451705688242) (lf 129756532932668) (lf 137451705688242) (lf 137451705688242)) (node (lf 137453853360330) (lf 1153022671085568042) (lf 137453853360330) (lf 137453853360330)) (lf 3211529)) (node (node (lf 10551960982613777399822) (lf 1144037459110920232) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 882780298319200264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 9002866889763781591090) (lf 16040927463) (lf 16040927463)) (lf 3440975)) (node (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 140749434142740) (lf 130305886871749) (lf 130305886871749)) (lf 16175194343) (lf 900809546275553310))) (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855654) (lf 950357388916310052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778263) (lf 1153051257985663012) (lf 778263) (lf 778263)) (lf 1153056760913527000)) (node (node (lf 18253725704) (lf 9371873817837565493278) (lf 18253725704) (lf 18253725704)) (node (lf 69823216705567) (lf 140751650029648) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348688) (lf 1153051258388316202) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522841)) (node (node (lf 319523) (lf 7084387493895012302902) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 6272631653468280750094) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960214593576) (lf 1153035866164822072) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3539297)) (node (node (lf 11879669903) (lf 8855446067257749012544) (lf 11879669903) (lf 11879669903)) (node (lf 114912858300559) (lf 140751447654420) (lf 114912858300559) (lf 114912858300559)) (lf 132507192107241) (lf 918841538581725238))) (node (node (node (lf 11208302727) (lf 9371864807339775852568) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 1044957720237375526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 936839987327369254) (lf 2023623) (lf 2023623)) (lf 14093884496544902529118)) (node (node (lf 3691241495) (lf 864793387331960872) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 8560027915313891016712) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 134152230699068) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 10846928731713944436742) (lf 8265069186607118663734) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455614601) (lf 855761998687207438) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 1098992666072973372) (lf 16040943787) (lf 16040943787)) (lf 3342703)) (node (node (lf 16040583311) (lf 9372026963314640552008) (lf 16040583311) (lf 16040583311)) (node (lf 5436465225) (lf 6789167521225479897124) (lf 5436465225) (lf 5436465225)) (lf 141303419314353) (lf 12886237248))) (node (node (node (lf 83572078723204) (lf 10603528222) (lf 83572078723204) (lf 83572078723204)) (node (lf 35737953443865) (lf 127558315540584) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 882802295396925482) (lf 14564270233) (lf 14564270233)) (lf 17249067249)) (node (node (lf 10330573028832560988168) (lf 954873077803057192) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575601) (lf 8707628889501600137224) (lf 12953575601) (lf 12953575601)) (node (lf 6778560549) (lf 1062977067220303976) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 57728185999397) (lf 8855337977568157040698) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769480) (lf 936838887815544852) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152652) (lf 1153051259730493502) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506559)) (node (node (lf 133602945163411) (lf 9372026966613175435342) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595533) (lf 6789203550022498926628) (lf 132505178595533) (lf 132505178595533)) (lf 9224480056519836713138) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 1143997876691861528) (lf 1204359) (lf 1204359)) (node (lf 3825508373) (lf 14161412116) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632900) (lf 8707718976887310499876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577896633)) (node (node (lf 112161729888388) (lf 105563719991326) (lf 112161729888388) (lf 112161729888388)) (node (lf 35738222026797) (lf 17181696060) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 1062942977796046890) (lf 794719) (lf 794719)) (lf 3293455)) (node (node (lf 12819095703) (lf 102266124582956) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 1071931485487333384) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 855785088431390776) (lf 16577847527) (lf 16577847527)) (lf 3490133)) (node (node (lf 59927477723173) (lf 109964048269376) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432133) (lf 1098979471933243412) (lf 14027432133) (lf 14027432133)) (lf 17114718443) (lf 13087522846))) (node (node (node (lf 13221568645) (lf 7600923333064909127704) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957927) (lf 1004407181514620964) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 8560054953404329705510) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1153056760108089528)) (node (node (lf 18254266376) (lf 9371954882630858309662) (lf 18254266376) (lf 18254266376)) (node (lf 140200686117051) (lf 140753327874156) (lf 140200686117051) (lf 140200686117051)) (node (lf 17248821457) (lf 101166881407032) (lf 17248821457) (lf 17248821457)) (lf 3473695)) (node (node (lf 1368227) (lf 7822257256844736544822) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 7010510423617259749390) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 1153051259327840312) (lf 15638241481) (lf 15638241481)) (lf 3211625)) (node (node (lf 16040468647) (lf 139650862661696) (lf 16040468647) (lf 16040468647)) (node (lf 131405532717199) (lf 140753863868436) (lf 131405532717199) (lf 131405532717199)) (lf 132507192074449) (lf 1144021519950659638))) (node (node (node (lf 13355835527) (lf 9371873814539030609944) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 950360687853895722) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 140748628918310) (lf 6510288981) (lf 6510288981)) (lf 115457101795695841518534718)) (node (node (lf 12282175639) (lf 1080966172666970152) (lf 12282175639) (lf 12282175639)) (node (lf 9371810785588751548574) (lf 6272640657369000624136) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990851) (lf 1062953977476120638) (lf 1990851) (lf 1990851)) (lf 3326251)) (node (node (lf 10847144912192639614982) (lf 9371900852629469298742) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 1062927584633257998) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 140753058463804) (lf 1941613) (lf 1941613)) (lf 3506545)) (node (node (lf 1071961176731369614) (lf 9371873843126332932172) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750395977) (lf 8560054952304818077732) (lf 53331750395977) (lf 53331750395977)) (lf 9445818464107210014896) (lf 13423108168))) (node (node (node (lf 109961364447364) (lf 7084369466302363254814) (lf 109961364447364) (lf 109961364447364)) (node (lf 12953526425) (lf 134154580000884) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 1071953479746830378) (lf 761883) (lf 761883)) (lf 141304358904001)) (node (node (lf 101715094462601) (lf 1144024264971190312) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197695665) (lf 882802293115224072) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 1099008063262589036) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 140748897206292) (lf 13893214411) (lf 13893214411)) (node (lf 1080994217999302828) (lf 1153035866970128452) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 878304192119652376)) (node (node (lf 1089971177395601554) (lf 9372026969911710318676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085556937) (lf 1153019372147982372) (lf 123709085556937) (lf 123709085556937)) (lf 16443547861) (lf 1144046259834699888)))) (node (node (node (node (lf 1335435) (lf 8264961083723387158552) (lf 1335435) (lf 1335435)) (node (lf 7852236837) (lf 14965768212) (lf 7852236837) (lf 7852236837)) (node (lf 1098997070630109380) (lf 8560226089090658467876) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17248985321)) (node (node (lf 9961593097067773902854) (lf 109961766567966) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35738356244535) (lf 140752455188542) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 1153025969620500522) (lf 1843423) (lf 1843423)) (lf 3457297)) (node (node (lf 1581215) (lf 109962706092076) (lf 1581215) (lf 1581215)) (node (lf 8412670172896167502018) (lf 1153029265873731592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 1071957873766400056) (lf 15503777959) (lf 15503777959)) (lf 3391835)) (node (node (lf 130303739125925) (lf 7822347334334842257472) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 129749620326420) (lf 1695823) (lf 1695823)) (lf 17114718415) (lf 113260637044776))) (node (node (node (lf 1105927) (lf 7822320290746845429784) (lf 1105927) (lf 1105927)) (node (lf 105015777091735) (lf 1062965521542905892) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023641) (lf 1044931881714122790) (lf 2023641) (lf 2023641)) (lf 8523833403)) (node (node (lf 115460667523219) (lf 11543085096) (lf 115460667523219) (lf 115460667523219)) (node (lf 17114341567) (lf 936823494652624904) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1062950678941237304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 3020234789) (lf 9371783759039157452854) (lf 3020234789) (lf 3020234789)) (node (lf 44535120437257) (lf 8707628892800135020558) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 140750239547452) (lf 7315742763) (lf 7315742763)) (lf 3178861)) (node (node (lf 12819194023) (lf 8855365006862502707272) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 747687702123823140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507191877809) (lf 1080971125435793466))) (node (node (node (lf 1122313) (lf 9371954879332323426328) (lf 1122313) (lf 1122313)) (node (lf 3825655849) (lf 140751649718314) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 8707800042780114944038) (lf 5973286937) (lf 5973286937)) (lf 140204578889967)) (node (node (lf 12282224791) (lf 918839882200645672) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702584) (lf 7010510420318724866056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1044942877501489220) (lf 1876069) (lf 1876069)) (lf 3506487)) (node (node (lf 1035927981061849222) (lf 139650191573046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 8707800029585975410702) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429720636300764741676) (lf 140753461166140) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3187075)) (node (node (lf 16174686381) (lf 131955086458956) (lf 16174686381) (lf 16174686381)) (node (lf 6510223437) (lf 855780697230000164) (lf 6510223437) (lf 6510223437)) (lf 9445818463007429755056) (lf 13691805772))) (node (node (node (lf 1400971) (lf 7084387480700872769566) (lf 1400971) (lf 1400971)) (node (lf 34638710399019) (lf 1004407182454145074) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 8707664936990316838954) (lf 614427) (lf 614427)) (lf 3162371)) (node (node (lf 119309428007049) (lf 1144026463994478632) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 1098975075229401096) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 828760191998033970) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 10994736881380117200906) (lf 113262180548666) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634004080183119200394) (lf 114361021104148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584177088541573222) (lf 9003074071839315427408) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 10939990040)) (node (node (lf 3825623077) (lf 139653010145376) (lf 3825623077) (lf 3825623077)) (node (lf 1008921229322191048) (lf 8707691955289546227748) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523800631) (lf 7600770210677578252312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864774695634141208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7852236851) (lf 122607358771208) (lf 7852236851) (lf 7852236851)) (node (lf 696403) (lf 1044925280483246116) (lf 696403) (lf 696403)) (lf 17114783987)) (node (node (lf 1417355) (lf 8855274911780210950174) (lf 1417355) (lf 1417355)) (node (lf 138001528610995) (lf 1062972119954849848) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 8560118005998136262698) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 1302559) (lf 1008922871206674472) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 8560117987306438590472) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1098976173398392882) (lf 7449944167) (lf 7449944167)) (lf 3457357)) (node (node (lf 12550758539) (lf 8855446063959214129210) (lf 12550758539) (lf 12550758539)) (node (lf 12249124504285802504266) (lf 97860561813524) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16175194347) (lf 819744752982736926))) (node (node (node (lf 2483101701) (lf 7822257240352062128152) (lf 2483101701) (lf 2483101701)) (node (lf 34638441930791) (lf 950352990869733412) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 8781695104366632828964) (lf 729159) (lf 729159)) (lf 17248886969)) (node (node (lf 13892837519) (lf 7822347315643144585246) (lf 13892837519) (lf 13892837519)) (node (lf 69823350956063) (lf 1071972723750453328) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 8707908131370195288106) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424537)) (node (node (lf 1843393) (lf 123156845821996) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 1153049057083326472) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 7674728341350577111096) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473761)) (node (node (lf 1062946280693907620) (lf 8265096213702441074752) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929432590) (lf 936856480001851412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856913489) (lf 837769597188259894))) (node (node (node (lf 2617368583) (lf 8265060162915189489688) (lf 2617368583) (lf 2617368583)) (node (lf 135802505322675) (lf 122607359016998) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 8707691956389057855526) (lf 1827015) (lf 1827015)) (lf 16846250171)) (node (node (lf 1237015) (lf 1008906378532012072) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 738665109706276872) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 127555160834108) (lf 1876131) (lf 1876131)) (lf 3227943)) (node (node (lf 125355399856260) (lf 109963377180726) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 828740400788733966) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1044949469739221052) (lf 15906726059) (lf 15906726059)) (lf 3162479)) (node (node (lf 16040419471) (lf 8855446071655795523656) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434573) (lf 8781397866791225835556) (lf 62127843434573) (lf 62127843434573)) (lf 141303419347121) (lf 954870336271843392))) (node (node (node (lf 40134926082057) (lf 864777994169024542) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362543145) (lf 116012436815952) (lf 4362543145) (lf 4362543145)) (node (lf 15101272265) (lf 1153051258119880742) (lf 15101272265) (lf 15101272265)) (lf 9445881521099197104318)) (node (node (lf 10330428896601853558792) (lf 1144019866924613672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691389105) (lf 792727002032717832) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693637) (lf 1071971072335528016) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 57728185999399) (lf 105565599039546) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 828752495148040212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823917) (lf 9002947961154144174142) (lf 132507057823917) (lf 132507057823917)) (lf 3408255)) (node (node (lf 3959873587) (lf 123159127523406) (lf 3959873587) (lf 3959873587)) (node (lf 7584096337) (lf 1071953479344177188) (lf 7584096337) (lf 7584096337)) (lf 16443662515) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 1008889885857480728) (lf 1335429) (lf 1335429)) (node (lf 4094107685) (lf 116009482878996) (lf 4094107685) (lf 4094107685)) (node (lf 1728659) (lf 140748494700580) (lf 1728659) (lf 1728659)) (lf 16577781943)) (node (node (lf 1679493) (lf 7822284265248361283614) (lf 1679493) (lf 1679493)) (node (lf 137451705688234) (lf 17180549180) (lf 137451705688234) (lf 137451705688234)) (node (lf 6510321749) (lf 855777391849996330) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 10551960982613777367054) (lf 16107044904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 936823494652952584) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 1153025970157371442) (lf 16577798375) (lf 16577798375)) (lf 3457359)) (node (node (lf 33538124898341) (lf 139650460008506) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980293) (lf 101159096746004) (lf 13758980293) (lf 13758980293)) (lf 140203907735759) (lf 900827138461597726))) (node (node (node (lf 4630814725) (lf 9371783742546483036184) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855638) (lf 1004400584444756004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 1153052357497307172) (lf 974919) (lf 974919)) (lf 1153056760913526968)) (node (node (lf 149538950201352) (lf 8855392005370522796062) (lf 149538950201352) (lf 149538950201352)) (node (lf 69823216672799) (lf 140752455336016) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315920) (lf 828760199782662194) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359007)) (node (node (lf 352291) (lf 7379535399074901999670) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 738668408241160206) (lf 13490512007) (lf 13490512007)) (node (lf 16175145191) (lf 8707908139066776682552) (lf 16175145191) (lf 16175145191)) (lf 3162467)) (node (node (lf 16040468651) (lf 123158187999296) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967751) (lf 140753058463764) (lf 131405666967751) (lf 131405666967751)) (lf 141303419363565) (lf 1008913531129298998))) (node (node (node (lf 13355786375) (lf 8265069170114444247064) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 140752454991910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 1044926379994873894) (lf 1630359) (lf 1630359)) (lf 14093884496544902398014)) (node (node (lf 10268893331) (lf 900822184887795752) (lf 10268893331) (lf 10268893331)) (node (lf 17114325175) (lf 8707601867903835865096) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 17181311036) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 10847144912192706764834) (lf 113261912113206) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147913) (lf 882783596854083598) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 140751447654460) (lf 16846250155) (lf 16846250155)) (lf 3375473)) (node (node (lf 855780697633505422) (lf 139651399532616) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192783) (lf 765702100633337892) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625) (lf 13087801408))) (node (node (node (lf 900803497552822404) (lf 1144001175226744862) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106115288719513) (lf 129756533489772) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777817) (lf 936845490925469738) (lf 1777817) (lf 1777817)) (lf 17249067233)) (node (node (lf 10330573028832560971784) (lf 1008916274136809512) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197744817) (lf 1153014972222357512) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 1071984266475061352) (lf 15906709733) (lf 15906709733)) (lf 3473729)) (node (node (lf 57727112224777) (lf 109963645616186) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 1098968476816801812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080994218402152620) (lf 1153052359242137662) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539327)) (node (node (lf 133603213598867) (lf 139651802185806) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573321) (lf 801730897652367396) (lf 123709085573321) (lf 123709085573321)) (lf 2007157) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (node (lf 7852204069) (lf 116010422517780) (lf 7852204069) (lf 7852204069)) (node (lf 102762089264516544363790356) (lf 9002866882067200196644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17249001705)) (node (node (lf 1171471) (lf 9371810767442782191646) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 1044951124778221630) (lf 4094124077) (lf 4094124077)) (node (lf 778319) (lf 1071950177185005610) (lf 778319) (lf 778319)) (lf 3375377)) (node (node (lf 12819095695) (lf 105564659515436) (lf 12819095695) (lf 12819095695)) (node (lf 117111478853765) (lf 140746615652360) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 936849882932019256) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 97318390292645) (lf 7600977398250670227520) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513101) (lf 140749836845076) (lf 15906513101) (lf 15906513101)) (lf 16040943823) (lf 107214597963816))) (node (node (node (lf 1351813) (lf 8265006119719660945432) (lf 1351813) (lf 1351813)) (node (lf 101717107957911) (lf 950373881590972452) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 1153014974235623462) (lf 1777875) (lf 1777875)) (lf 1153055660596461752)) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (node (lf 12953575607) (lf 96766150213640) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 855785096081817656) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490079)) (node (node (lf 1400995) (lf 8264979114614571089974) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 6789167509130851991566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145161) (lf 1153052358839484472) (lf 16175145161) (lf 16175145161)) (lf 3228009)) (node (node (lf 12819243151) (lf 7600977402648716738632) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 6272640672762163413028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074417) (lf 878307492936286266))) (node (node (node (lf 11208417415) (lf 116558433779736) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 116009885728810) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 8560145025396877279270) (lf 5973385241) (lf 5973385241)) (lf 141304358985975)) (node (node (lf 10671546515) (lf 12482723880) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 792724803009429512) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1071961176730878014) (lf 1990819) (lf 1990819)) (lf 3506485)) (node (node (lf 12282290311) (lf 123157516910646) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906181) (lf 1071934784022216718) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 1071986461069115452) (lf 62129722466349) (lf 62129722466349)) (lf 3391859)) (node (node (lf 1071961176731336846) (lf 116561923440716) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843418185) (lf 1153014974101405732) (lf 62127843418185) (lf 62127843418185)) (lf 8892402629997261095088) (lf 13423370312))) (node (node (node (lf 1138699) (lf 8264961087021922041886) (lf 1138699) (lf 1138699)) (node (lf 105565532897432) (lf 17181597872) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007699) (lf 1098975077511102506) (lf 1007699) (lf 1007699)) (lf 17248952545)) (node (node (lf 12416393353) (lf 1008918473160097832) (lf 12416393353) (lf 12416393353)) (node (lf 17248559289) (lf 936845488643768328) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 140753327489132) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 10994520700901422022666) (lf 9371864826031473524794) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15772262603) (lf 97868346441748) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1153051260133146692) (lf 1957999) (lf 1957999)) (lf 900827138058944536)) (node (node (lf 1089973376418857106) (lf 139652204838996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178579145) (lf 828752495416639524) (lf 132505178579145) (lf 132505178579145)) (lf 134706416615636) (lf 17046986878)))) (node (node (node (node (lf 1597579) (lf 100065759117336) (lf 1597579) (lf 1597579)) (node (lf 7852236821) (lf 116012436029460) (lf 7852236821) (lf 7852236821)) (node (lf 118761551708356) (lf 8707800041680603316260) (lf 118761551708356) (lf 118761551708356)) (lf 17248985305)) (node (node (lf 10671480971) (lf 9371846796239801221150) (lf 10671480971) (lf 10671480971)) (node (lf 35738356244511) (lf 950373883738456132) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827023) (lf 8560226092389193351210) (lf 1827023) (lf 1827023)) (lf 3490065)) (node (node (lf 1843359) (lf 112161729380396) (lf 1843359) (lf 1843359)) (node (lf 7822338331541218279556) (lf 8560226073697495678984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 1098979471933276216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 15906218155) (lf 8265069192104676802624) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 134148203708436) (lf 61028331806735) (lf 61028331806735)) (lf 9372026984762366017742) (lf 123158389325864))) (node (node (node (lf 1006706695) (lf 8265042148516679974936) (lf 1006706695) (lf 1006706695)) (node (lf 135802505339063) (lf 1099000915631702052) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777815) (lf 140749300875302) (lf 1777815) (lf 1777815)) (lf 17114816755)) (node (node (lf 46730922074131) (lf 837769590141796392) (lf 46730922074131) (lf 46730922074131)) (node (lf 140200686117023) (lf 6125057697579801018376) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 140749837828152) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 6778363941) (lf 7600923349557583544374) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 1153014972625010702) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 936856480001851452) (lf 7449960491) (lf 7449960491)) (lf 3195245)) (node (node (lf 11476983951) (lf 113263120072776) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 7010510435711887654948) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419347177) (lf 12483584058))) (node (node (node (lf 1677795333) (lf 131951596797976) (lf 1677795333) (lf 1677795333)) (node (lf 3825655833) (lf 122607895969848) (lf 3825655833) (lf 3825655833)) (node (lf 15101272277) (lf 1153035864956862502) (lf 15101272277) (lf 15101272277)) (lf 140204578889919)) (node (node (lf 12282159239) (lf 927847081589604392) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047702584) (lf 8560036922513145774088) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1062957276011003972) (lf 7315726437) (lf 7315726437)) (lf 3522871)) (node (node (lf 31338833174565) (lf 7600923351756606799930) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013001) (lf 8707908115977032499214) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057873101) (lf 140753863868476) (lf 132507057873101) (lf 132507057873101)) (lf 3219847)) (node (node (lf 16174817457) (lf 139651667968076) (lf 16174817457) (lf 16174817457)) (node (lf 7583965261) (lf 882802294994272292) (lf 7583965261) (lf 7583965261)) (lf 1990771) (lf 1080977171206242382))) (node (node (node (lf 1663115) (lf 7379535385880762466334) (lf 1663115) (lf 1663115)) (node (lf 33539064487979) (lf 1099000916571226162) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 1153019372550635562) (lf 1007643) (lf 1007643)) (lf 3187075)) (node (node (lf 972878684850667656) (lf 1008919572671741992) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 140749300629512) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 9002839868166017318962) (lf 16443547813) (lf 16443547813)) (lf 3342661)) (node (node (lf 12550774955) (lf 9371873833230728282170) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 127555160834068) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995278) (lf 1153051260938453072) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 13087473688)) (node (node (lf 3825623061) (lf 139654083887216) (lf 3825623061) (lf 3825623061)) (node (lf 1080978823360118984) (lf 9002839860469435924516) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2023667) (lf 86871619387416))))))
set_option maxRecDepth 524288 in
private def p27466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c1724ed380ca02d2759c49b1d653b4631a851108a53b3e30086309ca3126c7284ecd819203aa717c06101d9364624d82af1b212b8e2508e2e8e2b05c45694703868a1c0c35446f58e561c52350c6f50d412b46353869a8e132c94568816315c503be3b2870881cf03bc21580e69cc718b47318e429d9703ac764c6a70dd91076204841c9d8f1cb437982e48ea31d4c3a84ec5887e11443184ec38c0614bc3164ec188a618b429b83369d7f1ba41714ebd87e2371275dc29f019238e616f8e390e253ae61628da31d693ade1568d9d89323672727c4991c9d3ad625180dd0231093e1ba848c849b0934228824e9b3b36740854e2f858a38ba759c10b1d6338e41714de188123782371c7610dc53abe01880948db31d9436c45958b2a3ab238bc7650e2e10d2756c6070c16136a755ce6505c53aa623f8e549d4f12741fd8467096d1bce37a86f29d4b1dac387c7530e1d3a8e03180ec9d43018c74fc0c501d1394e1b78e529d3b10342464e5385820a3414781eb1ca539d603f802487f30fe425b472988b20f8c25446af8dd21bc43b2872b0d5e1ca473a810a9ca33944064872d02161ae637a86b89d37181474cc2c104a13a5e10e8bf49d2b1acc11786db8eb61b6a749c7250d4f1d6c3534e918c0617fc26d4e8f88d21082746c6e90de21d9439586af0e52042c23a84aa9d170a947268e5a9c6f38dc3b14e699cd21aba744c6410c7e136a731c40d0c7e17b235bc6b71cc60b82743c4a10c860b2c33544218812108220ec30f08393a16277856e9d07102420e4e818e561ca26cfcd9f01d539fe06487129cfb025c0584e7b89420b4c73cc5910cd101d610d8b8280e701cc00480749c8714cc72146378a1a13bc31b4e778aee16aa73ac42b095539ce29082590c6939c62f985f51cdf16542cc84da9cdb1644331458989e217da2c1c5830b12136a735c25f045d392624c8e489cd31d943904e4989561c843b286af0ec63922352c457080e1a9236fc72d045e1bd436f4e679b260b7c732c7291cc71cac3784e6188d614dc31a4e5f8eca1d8a72ec5370bb9396e24c85fd054a193a72cc7211b25395e076821101d1395624c85fd055e193a729c18909b5394622d84aa9c9f193c726c7630eca1ba416f4e4b86560db2389c49b053e041408546a5883203ac38987610d49392608584330c9d391e16486649c8b190c30084a10ce20ad43324e438c02128429784db0c82160c3314e41813602ca71fc4090bea152426d4e3d8e561ada71dc2df1c731abc71bc7650dd138d606a860d04a1050601781409c67118420f4e318a3a146c2294e2f8c8618343324e2d9c42179c01184da80b304d428e80588d571cac3554df78a8e01f40cf818a829f089c285814e960b11ac2294acb960a37dc565820f161d38362a18e188bd304e42f4824b1c1a0572715c4cf0add38a629f8e249c4f014422944b1887610f42584e2580f205ea711c24b08a5053e095815f029d2af66fb8abc9c4304e42f381f49c3f04e42f581f48dfb1c7c37e4e1d8d861aea70dc139098607d270cc3910919385e1c7848c8abb14f42ae4e158332062a709c32f0049384617e84130615383e09c801503e9383600a81f89b1314fc6c44e0b8b4215b2704c46108a5370e6e185388c6f16b429c405980b20572317c62f087a18da39bc7590e6d381e2a0856e9c0b0acc1454e038da21a0c6e9467d8cfa001a700c4fb0add37fe3ac8740864b0bfc1cc83248d5b0bf4275841306191a2607686890d59051e09984f5028d37f627d8dfb8266051a6fcc05508a5375617f83248e8b04cc6ea46878d0e1d12361c75d0d85050e099818d028537de6f68af69beb04cc01d8501028d1b1e09984ff006e051a33fc67f0d851a0e34186c682f314f40bc4df38ada37c62a18545091919fe33f87330a4d37be36286cf8ebe1b3a6f6c1a11bb5050e01b81429bd7171c2b74de989fe379e0998de6829304cc0a44de7806e05226f2c2ff007614041904de3825a053a0a2c13309ea0512366c75d0d99378623084209bbf1d6437d4ddd8bce07da6edc0371bb304cc0a14dbb826600ec6dd46bf8eb21afa6ebc551010a062a6eac4ff0bce07dc00681488aeb1b343ae873c8ae315c426085749ba704bc02381509ba31a5c6e7c7650d5d373621a86b30eb61c6a55ecacb161e086c55e49b79b9a26dc4dd83c9137926de1ef83d3136d37361f283d9079a274a6e5c0430a1205426e4c085091912c624e84b30962198c24583b68e071d4c3814dc7893a102422f84529b8b127c6d54dc386ae0d242294dc1997616a465e4dbf8a92167a6dec29106df191c32284da86d30dbc21d83689b7714040a445498a9615242464db986f212342a483be8a5b1c8c295c7610e2512e629684b90a5536de1b983829b6b0dec1df4db38942114c32b848c8cbf1284229865f091936c616382d312e110b6219842d0c9d36be24f832b06ea0fa41dc4dad893a0fbc6d5c32b077936a632186669b4f12741fa84b69b4b0dd41cd4da389421834321866b038e0a3a6d0c0ed1b3f1abc3b286a29b3b193c35b872b0ed9366e283853f0afd366606b81189b2f0a8c6c84d958b4e16946a84d93892a115424784aa9b2303340854d8f89220f741c14d8d892a0f9c22d84ae9b17124424a83dd094f116c253407f80fe12326c4c12f04fa05e26c3c12b0281) (q (ReplayFast.packedGroup 6 0x1840734fd588d614dc1b24fd383d617da003c6ff000d3f4604080249f9f029c1df4e018a8e38027e6c60d1f6d3f2e79c83a69f9303a472b80ed03fe0a0a7e3c0c51f8b097c0754fc39b263f0675487209f7f0fb41dd4fbd809a3bea7ddc1f50036003404a4fb9860612327dbc5910cd13ed62c88da89f0b09c40ef8f849f671cb47d8c6a101653ebe33c8e609f5b077c7d5c2b305f53ea624784a89f4f0af42ce86689f4b14347444fa388a204627d0c1e900493b3e33286691d9e3e7e31a86410c7e143427884da9f3b018c48e4f9b8c7e17da7cccd9305523e5e08287211b9e3c3a7cac6dd0db638f43b48d909c930414156863d1c913e4e27d8de69f23018445e4ecf8ce23b3a7c7c59d12453e36321828c9f17037408c81cb04a93d4e04d8f5307493e260c4828e9f0f026c0844f4b820a3d2a706c3771c1a0e6a7c2c2b705f51d8603087609f071bfc3604f8189f20c827bfc33708a53df61ca841e9def033477b4f2381363c8a7adcf5b02113dee3378ece9ef33a042554f778c8619aa7bac44d06d93dce19583b69ee300e418f4f6f813604326dcc3291b71105e247845507aa0c1c20b4f159e2a10627b6c119013f027c05180249ed7025c7b4c3ed06ea3c5a3a9c3290ea536961f68da49ecf0b143354f658cda180431a4f638c02198a2f6c1eb0bd93d8621d844f01fd39de04b8e77077d3d7e2808dd49ebb1c3c3934f5b88620e8a7acc2a9020a3c3a7abc5791eab0e9c1d284311ea711f40844f51865610027a7c7330e3615f27a6c44d077d3d2e1568eea9e9300e4190470d8d4e1c327a3c07b01290d16194809b0e1a1c041a24f458e020d0a7a1c0391ba93d0623085f5062a3a0a77bc1051ded1d4e04d87529e7f0b4c79ec6430cc93cee1d28f398e1e1ad2352c0c50d493cde22686349e6b11f41c14f3388f61932798c47f0c9d061e0c3828e9e5f01fc04a4f2d8d463aa66e78e5f1b233aa46c84f2b88be12da794c3790b0a0eda793c55b0e3e1cd2792c28909193c6e1ba859d07751c36359870d0ea539561578f1b1ca90ed62a483b506f93c8e19483a29e4300d418f4f1f861e38ca78ec37709191d6606f87589e371db471e810e9e3311a433b84b69e2f164c1dd452d8a5a105278ac52b0e4612aa20bc4170a561c8c25440d781ae0092789c45b095d3c4627e83209dff0dd41db4ef78c7a0aa46ce4e9386e60e8a746c47d0745390e2728d869c7f035c05e4e2d8c421082712c4f30641385607686a70e4a12ba6e5cdcf0e4212ba6dcc3730741368e30286328ecb0cac1b2476184ca3a4a3afc035083d1d7606f875b809e114a3acc0d900491d5e2f98e3e8ea7125c77f4495892a3a32357c4950d5d1d363368e428e8f04e4716473f893e36e239dc2c11b451cc610f8ef68e531254394414189da0502397c1371c291cae0968e24893705a46e54179825e05e2086c49b02190536096814c895f12542574151825a05420aac12d02a905ee097817a82ef04bc0bb417d825e05f2184c2fd06110c2e17e830a861b0bf418643a3892e0e8a20cc407083110562038414895b1254256464f8932193a088c49b0221042624d8108821f126c087465189321942326c4990c99195624c86548753125c1d443a7892e0e9a1d0c49707410e9624b83a48d3f1cac34f46818eb21a0238cc75f0e311be63af86f88d7b1d7c35e471f8ebe1cfa383c7530e0d1a763a9869c886b1d6c21a46cb8eb61b2a2f0c7610bc112063b084808e0b1d8438246e18eca1b82373c6e70e991c76373873a8dff1b9c37f46958e3e1a52347c71f0d1d12f63ae84bc8cfb1d7433e471b8eba1d1a2f0c7570bc112f639784bc8e331cc425e44818e3a120221ac71b08691a1638c8434800f1a1400346818d02001a75bc63d020a3ada0a9c12d02a53c3e066810b8936042a786c45b095312542544f0b803607da784c5e7017608dc0fa441d88c21072329c4990ca5365e24d8d969db311bc76c4edf87e23b7a719c4091c6517a628d85e88d5b00b43564e29825e38a26eec1391bb936a62508da89b6b127c6da431d85fe0c72191c2ff064517b620685ec817b103c05e415d826a057225bc49d096d108e2048422883f102420f437d86060df218fc2ff063d0c8617f83208773127c1dc433786020cda0c5c13703150eee24f83ba876f127c1db43bd893e0ef21dfc49f077d19ae250866a8cc7128433146678942199a0fbc13903ed07e609c81f883eb04e40fa41f1827207c20f9c13903e5199625086648cd312843344f0785863ad26fbc1371bed375e09b8dd69b4f119c6d34d9989463662782c0dd059a046625181189cf3128414d8e789e07032406280ea9e030cb42294eff821211f41d14e938196129e22d849501da3a4c25346898d121cb277ec1590a3d3bee018806c9df3127c19584529def08641108bf69c8f05a45de4dff8942180472346fb9bfe1bea1fcc49d07f13bd627a85389de718043368eee9de3035407f4eef8942391e3218e46895712542554eed87d60e6a775c49b0192042a774c6a701d938de71b82e29dcf1ba417047018eb61c02772ce9301cd3b8e13b8d209dc311740764edf8b2636aa3b1c76509321d8c3274e6d894239b276ec63d09320aac2fe864e9c93392476dc42b0852367276cc60504e618d276bc40f08a536ae25180a71b55105e20384169dab) (ReplayFast.packedGroup 6 0xb243218fe896632d54598818f167909fe63e8c9b1a1609fc69d4c7d9a0a325413d8c7c9a0b0a0413e8d04a1b70c0420584528b97172c67885c119ed172e2e585c519d943660da81b10cd5435e0d581a904a9435606780bca1a7330c5ef819519bd4346069805aa19f2c6c6b5816f1831433609c813504a5432e6618ccd08262dea43dc29f10f543261b68367218f13cc6ea50b988ca42e2862c049006201c2688cca51a2209fc6a750c38b263dca860c0a11b691e263c38789004942fe3c98795004942e6857842109fa4044190487b853a0a8443d4a039406291a6e0cdc1197139560668e5490fb0a9443e504982da4122825c219209542a625090bea03b0bcc8544f7b80663762704c4691ef5050609581408ecf117c20f46e58af24074328460785061b943718e3d0ece42e21bdc3bd07760ccc1bd45838c16181c74485830ccd0ed62048e088107123404183b4a08b0dcc82250bf88160c042378eed8c02114a631c7a50fba155c3f94bc785fe0c0c7764b2588be3a0a384cb250e1205a40b78bc6984f19242464b25964a318c0b08c269fb3123c7ec50bd85fe0c04236836aa177185422950b9820a42de15690b58c9e42ce219810a894f01842534a1d8c1a28727b7c2ad1edd42c623883a4a15f119420f47078e0e1c9a56bcad715f22f8c0b08c3c9fab0bfc1808fd4a15b118c20f4f9f88de102c1808605143b03542294a1981ba0952508ca11143a083c50c472f80fa1cba728c66d1ec52486820856d0a86198a3b2c3f10ec9246e234866f0c023dec3348f9f0cc9246624f849d123224841e6891a92330f441f1891894a711cc23f8e509457298c515818f14a540c6004801301292ad65318a2b032a29c2527c8e710ce0abc4604325807213e41924a4d8b1a161c26d4a3b893e12748184a25893e127455790311569282609c81370521126e096849a940728042e68a4f148605845064a019406289451d81691401280e5268a0302c62822526c16102de2932855c04d00d940268048526950b04dc0c584d1004929265248a851476057c5264a8582ce05b45124a4994922a140b18a30a153127425190a781ee04a20a6ce1d029942960828eeaa14713d4850c0330291427e38d8732a13b173c0f1509b8b86078a84ac4851fd141de0c18181212a41dc0ae45198a32057252fca5f145605ac503509986c201c284bd04f03a94256266815b0049424e5158a0702de29b2848c51302b94236026804903a51ede25084a30f6e1f44156878aa0f71284251907b211a21f4847d06d112d423683d84a1094621d44a2892d855a24b2845c6d10a16011c3418154a113144c843c04d02b9421629e817aa10715d47144a47948e281c0b08a2aa10314ec2ad507f873e366a83eca2b14da058c5234ef78bfa3bda83dc4a320f621ce15382a5054221ca83dc4a1094641ec49e829f10f541ee25084a3053a0a8c44550798942127433d4fe7890a12842518fe705a941de00c84daa0eb123c7245073855a239a838c2a110dd21f615782ab10f941be021905ea0db0aa44b4506b80f205ea0a9c04302a5413e24f84a300f6413a834c6c31bc5419e29f817aa0cb141c2945063850a0b52830c04720bd1a16023814c8bc3178434248d9854e236282fc50b02a141762d090408ac7158c26d505b80f602a282cc3d107ce240282bc4ad095e11c421383a29f5311547d4505587a212ba734ce69021d414e0a890518a521c74364504f809202a2116c22d14bd41362378634a097084410a8c0c845b29b40b68a2a845708b4219822aa09305bc5785047804e361a5c2d047170a086c5f65047840a080c5b3504586520f2c1d15043814e3c1a820c5410ad9162e2c58331076d40fe1ba83ed0aca0c641cd503d86b613cc01a8322a0770f24720503989de13dc316503788b212ba622c427086212a4734810a978700d4279835b06412b7e0ce8f92959b2b7c5fd8bc302ca2b3256fcc4502be05ac56f4c45960e058462250298ea21c9a56bd02902de058c56b5029a0522b0a81accc717c6063c638503382c62f6a818c397080140be5ee8cd5032a330264ec27f193940b6350872ca0570fac25b502982d22ee2424c3dd07ce2122813c3a5204b11c4254502389220f6c2544007800e0c2a810cfc10955407e2ce8da8a03b11ec1d0437b86f6009280dc3bd2033113c08c50178a8a0df280ac46106d9404e05e8024a02300e420f500f9d5a19a2806c0371bf9165633285950ccd402e22d84aaa0131c74360500789160e6a802c43f089e0daa801c4e51b0e38740a84f15891e3c52800cf8306113ffe40f81e710590ece1d984009ffb0dcc1d24ffb82fe0a2a7fcc48b0ccd3f2e2bc865281af036c06b4b8984062e2236bcfcb022110662bb82bd0cd1088e20c86d704453fde0c7819119913fd627f81489b3f03246cf8eea9fe711cc255450f8a22143c2294ff1877207341db4e97831e31e2689cd131fe23a5c6844ff1840e082c6074d139862344c6af4fd99fb212a27f7c0cb01d529fe4a988b1055e27da51fc07902ed28be51f8a7f043a28ba51fc207040628fa7f6c47508e63672689c2031a253fae1598fe982fe0a3a7f3c17f05213f9604d8b588deb061426d46d78dea1b5a7f1c32b07e20db27f0c3e709593f7e15180cd092a0b7a7eec3171c653f6e13886051f5d3f663b187209faf))) (q (q (ReplayFast.packedGroup 6 0xa3c24681ad035e11041df521386ea0cca906c0612419402e7408e3d1dd7402c23a8eea94a7116c06482af0bfa408452984751b3948462fe8d9c9f430224047875904aa09440ab8fa0a41f39f46d7520d84ca03b2872c0c90e5a1a8439286a721ca03b2905c09b07a21c846e780c9231611d4084520989fa0e6a7d6c67904e23eb28c5c45b01921cb435087250d4e018487284a68b0b191c2c2918aa40f03bc6e7809b1d1b043c08684311d194816064810ea407164c8c5848b07da3bfc2c5830106de15941cd84f30bad462e24f837507da462c77f520187ce399673284aea3ff113c12a517b806e45ea8fec25904a13ee62058fb8a3f7364c25783e713e547e66c989f6a3ef026c4be51f587ce12ba8f9c3e7139547c61e88990a3df42bc1878994a3db0f9c4d951eb87a226728f4c29712cd479e0f490d4a3cb0dd41dd51e387c2251a20ac48f08294786207840d03f1477e1ba918b077d477614a82e0a2cf0f448b351db812e026c7b4894e9f33250c4d48f9912cd40fe3e689951eb60f2c4d14fbf86ea3efa7adc409093e0dd41f6858b207d093e24f824e88f70f4404d80ef1b9e11fc23d8f5aa3b33dac08450c386ea430a8ebc49f06ea0fb42c58da50aca157c74e4951820a3d64084809701363da44a84e1587c6018c70a4f5781363d5a8eacd4f05ee345a87cc0a121f1473e0ca8c00a39347248e751d38a520c248e8c6f90e69473e1e88f52a39b026c7aa51cb8eb209528e4c431074d439687280e8a38f0dd41f48f72a04b018c05943a38d6a373c3878721204a0e8a8e0c49f0b163a728b5cf5d074912a61e8849109521c846e780ef238140fe81f916a9e530fb41ba858b093e0cac7948e9d0aca0c446d24e9d89b60dbc74e51c588ea12a28e1c60d057219a28e0c37301363d6a78bc0971e2d409e35a8dcf0e1e1c8481351bf818a260a8dec1e901792c7e58f8c1d02c2316a73ac44501a639d28ddc33108a5061e0c38024a37313e46ea506d925a41b44a24f678c1a3d9a1f0c3e1095d46de3909036a36b1b9c36448d9853e2362788c41f1e2210827bccf790de146ce06682a3021d46c67328d92a35f04e409a825690f70a9c43d5029a05216aa8d6cdcf0e2546ae09c8137051546a611a81d6a34f13e427b8e828e231c4435c8108a34b13242b751a3a3460f841e5897aa34725ac1e7896ca343134c2b74e2780aa389a8cfc0490049467606480cd103d466e15180cd1d6537466e8810ca333131401243198632108a8cbc6f305c146560828f6ea32701fc1be5191818e095235bc6b7021536e61e18db8a31f39bc8ab518d861e42ba8c5c44109193d167a287248aa70ddc0c48552a31316448ab518781de3d4a8c2c3af08a5460e2ce91569d270f1474951218c1a0b148905181819a0ca48b7492d855e24b28b2c37322c945fe1b9914e9b933724246517d8c1e3c028b7c09b06e645ba8bdc19b220145e60c68f2ea2ef1d7c07f51758c1a0b147bb431d89f20c728b9c373013645928b8c46707de12da8b7c10f1e7245928b6c60d059e19ca6e4c6431b920a3c2a8c55106f936de1e48db6a2d70dbc24651698aee3dda8b3c09b016145961e483a29e470f641b98f229f6b0b247da516388ce0cac1f78366a2c302a40e74e138602384a8afc6970165457634b80b0a263117c8089130a2b713e42778364a2b31bb417151578c1a0b3c33551558c1a0b3c7db51538d3a02ca8a8c0870eb119ce3398fb6a29f0f7c2ab83869ba3374405844b18ce6163c1f984b1096d453630682cf0cd1452e2d781d2a2930a9c1518958a28f026c0848f391ff9451614c82dca2870cd428f5141a282258c153898aa2830a7c15689b097ff347c10d8bfe970b2e145fb8cfd04122e3a89fc487077d44f6718815ca23f12fc88f4c2789aa13441818c26a277035412a513983423dea406c06510193d7e01d8f5ea26f019458e513595a202ca7cacf95055e08ba899c4c109861922882c4231bc244147a44c8d980232340c78d20a263117c2108f110ecd44be1aa875f06410e261018bfe870b0e142388388a25b44b415682a912b144b64c582af126d34061028d00a25732d41028caea253449427c848d0c8e15b2712c3531c49449e321828ea24b13e42a2856ca24707d468951218b3a3dda88fc4c90ad944762f28648a237026c1d15119809201b288bc4ff0342379a88ac24d04aa03640fb51138eb20094888c15704a9443e0cc9100a21b13f47a1510b8c1a19a2884c1a50ae110e621c848ca20f12846eb807d091a19040c5510589ee13e4211510389f60522880c07d012943fe27f8dfa86670ccc1df50fd9ef6303a87dc17f03a143e60528024a1ef086c61150f5939e3d2c4b750f3865a147a2c1c5831f6d43c62b084da9f9b0af47db4675857219d47e650c387e2430a7a8c36b1ea20da2877c04d00e114b61ea83070a5a12a2876c28b046a0742875c3bb077e0cac2024dc98942190c6e4828ea1d3076c17d48f180c623c2873c4650841439607280ae927b032475b487b85460a7c49e487390e621ec4454e4b88ce0fbc7254eb19d62043a871c3730136042479c83a29ae735cc67b50e185263aea86fc29905c9437667d84b519d135f6082829f1d6535ce25a8ce4975335f45d484131ae5342e66784b51989341665c84b5197d31f62ab898c98e72f947fb8c72967b) (ReplayFast.packedGroup 6 0x25c4178892f218610546c9882712f2116c82a441587ee041c2528129105a14dc0778dcf0cf2032420a8ea912fe0f449178f52882b116c39286a70e4614ac20a825904e203b403088be882b11ac29b86791f5e18bc22686050bde0d9420a89349ac710ec79b49719b9e3c7c49781051aca25c47b480970212032443049719b9e359443081050192042404d89ee925f041c252812905e236741ba83ed125e0f8c6b19238925f25c4754892e9ac720b433c8d4f0e4a1a9c064845b1ac625c40318e569ac73aa449780631ac524be33c8f85125d39a691c84af08b6208a6cec2f11b3a20b44be80c901de373c3a990f49b3b0f441f1896a9acb041472f8dcf0c7a42da6b1cf1721c935866b28d630b463582543c0cd2421255615182a712a91ca604d83d1150e12bc23a8471084e043479c911a892b10ac388442d88ea12b2178c2f11b3a10b2178c2f1085a12543948e690c02190c77f80d5058a09cc12a81c1051d3bfe73485770c02190c77f83e71e2a3f842578d9308ea11c42158a310e23026c38883a49e2b0f9c2bb86010e421cb407786f31e76253c1518f149e77026c85885849dff256c4f580cd0546026c1e88585021e11c479d4e698c0248aa518d23b231a2782394c2f1024610b424a8a3113461674321824f081226a424786011ece250c0668728946347b43008643013639a42bb8585146211c48b54e698c023ddc14d8a31207e1c82394c64309423ddc14d87289cab099c45e4729849e11048ef8eff012e0f043944d9d8c021f9e2ce922a8e5339a4256458581360f4454384ad05361c843358dcf01de15dc8e444959de610b61788123094a10b433d858508de26d424a895d01aa18141398ed90c6213c43f389f71fa617dc6c98251081a1914390829b049e40fc4f74495819a0a8c39489f708aa125478a4729a31a024c4e791b712551616252867b1caa11bc7b585850e520a9c6ce8f299d521ba478ac25b05c53676153895308aa2f741708f1505c51ca6204918d01263e841278639054e3ca47e080cd0bfa367423a84ad0e5247ca7e0c95b128e11648f14f29854e1c843968ea90de63ca44894fa1929e3f0491d4f6b88de268c8f68a310e421cb475486a11286035430282731db218c427882c104aa056490785389463364c518918d13513d1622a8f158422084c78a4e9da32e1cb274ccea924493956252867b08de39542c2c0d50c0a09cc76c863109e21f9c2c24e55a412489c390918d14620a9c72a4a31a3da40dc4ca47e781aa28c22c5c329074516167e98e98885b0bc4091846f085a03543028273219a1f9c3fc89b50b1616144f7458b81aa0f4474e89f71b261cb437980931222162c4954e9da15e463418280ff139e017422c83291e8a40da3f3c2f10fce11bc06a82731d393ca614c82e09d3b181474e90db093e1f9274ed0cd05823e82541d03d006a0c8c27e86328fcf0bc40918a830fce364c4d483d1054e12bc256842b08523fb23f3c2f104e611bc39686a105e2035404d83d10166017407f442d9d3a10b44da89f712ba123c6c980cd05461c845438dcf13de3dac087442da44e10b43908d930fce1fa44f08f292472270a216cdcf1cbe3aa44a191db054e0434087847f0859489e08392090e42364c4a98a7f244d4826754894307a20a9c9034e9da15e463417f809324123a7491b8ea90e4248ec91c9230a47726fc91cc3e3206d48de3d88f5b129d48264da89cf125625748dbc25b053211647ef4e9d9d3a0a9c81f87211cab2a1c239809b07a2395481b8946a07f0f449034e9d9286265481f8ea9236d162e13390de8b0b127c1ba83ed0b0a162c74e85330aca4824319523584ce0b92543c3d1095a481c3904a8384e6181406a846f146342bc8c6831b01fe0b0412a815700e124665438a311506065448c52338b360efa565c3e300c62b2a918c7d50fae3d6a917c57703be176a916c46308a548ae1648f76a43b164472842f185e212940838e4502511d8e3b186e8a167373c72f86510ca611fc85952038bce47ee27f85f697bb0a9c37486f1092a397c7408ff3085911ee12d8e8a85e30bc408384a502510bc623d82f123f62f7443051fb8efe486a5eec8571f86207a178c08f01263c7c856921d05fe0e5490d886123f6207c90182af05e20bdc17c8cc1196e083c5ee45238a462c9a913c09b07a239549038473244b1c8425651fb87c62102476c06311d94756298863488f7475423d80c9094a041c0949225244e47ec914c0c513ed489e12f87f924362572912c45b1e3e273c70a921f84d624428eaca5308f61294083812923aa487c8fd80c512a61fa490d51fb88b63b34353872523f5487e0478093243e084410a8dd9181e0be45ed521fa442487a911c4f70bed488604780931bb1475608384a50252023c04980c91e3e487491090ad072a488c8ea920305ee2fe410d8b92a447116c70a91f2a443041c25281290126023c90e8f1f243e0844072821500e62b1a90fd21f17420be45bd521f841e2dc417c8b62a43b3fd418c8148a4370acc8d582710c0a3e82901cbad1a9e43dc10f8ff51b0511ee08384a502520acc0ef91ab24063eb422d921b01360f442578721241611ec4888e551191486e4f78a53129d4866207840d03e943de87b8d4ea42f098417146e58ca610bc3724eeb8d461a9c6e787251dd510561828414a42b)) (q (ReplayFast.packedGroup 6 0x22fe006800903ea132c0ae487b818a0c2a3f1c33f06111c065c78b95043a2d9a0e6c105053e0432050c1cd0142048c6c98700839b0c6445f86010fc60bc443d80d504e60734237827301aa16741679157126638d431f80ff00e200340fb487b8e42373c43d8f590fc6048c4a14933814a484a46ac0d50c0a24e245fc72110f61f8c0918d65136921ee46a87e2839b36bc8e381cb039a09523f1c0a1094a041c0948319063719c43008fa686330c6418d83d10fc6364c51847e386360c641e883e307ce21ec45f829f0e5a1bcc3f148bf85e20c6c1e8897c90f7048c178895f132226848c6853723d639642378dcf1eb224fc1398f6510f50c6e18c831b117e3ea451848bf917e24cc14f831b0e5a1bcc8ee8934927309cc86649358126248a499c31b0632048c4d1492f9d12463a45fc2f112fa0c6e18d88bf053e1f7a45fc31905e222fc7d4923912de46344c148bf8e5a1a848b3431b8fbe0c64091831b1f521c0691c91ef13510c6e380829b117e0aa4082809b0c020c64237812305e21c846e78827104a04242bb80c70cd642a4244848b1b660c6c497832d128609cc86688511d1218cc18884f701fe0d341cd492f8536048c1788f990c021284237827304aa03fc0268e31066d0c6e18d894291ab048c1788966917f0bc418c812312cd214629a85311d111c0618c812305e21c0439488511f5222fc4f788d1820a18f476d84ae917f25e48c6923912d52146380872110a235944f7487b9aca2692428c2f10e0225f2394c729055a0a7c4d2472992be0a9c4bf47018632048c17888511f521c0439482ad053e0aa44d5831b12891c064288fa90632048c17887010e520c6c4c282a712c11c0609182f10e021ca2439c10f021a10ac8e24851813620ee39686a1016120ae76c863109e20c4a413c0ef1b9e473218dc2730c0a0a6c06a825108de42bc873918d063617cc0fb80ff002a01c2380c87b125a25a218cc3e9094a041c09480a106320f441f183e710761c04428431987d2214c05084a5020e04a43388601104a1c841f487291f52180414d86650cd218fc42b877d0efe0c647374495895a12bc2388494904b026c6e780ef240e0a6c33485771ea91f8e14982e08fc30f443efd2070e421ca21f4c0e30142129408381290ce218047d383e8863317d418c47bb9b9642923a9c26921c1182643d88728bdb18242f6438d871a44922c5cec31d8114ae09a9076883b02ac73b43e98142041c252812908b61d4c2958dcf0e420fa42c5846b0c0219c425082bd0cd219942cc848b0c7e10741e083e70fc21f7c737831120720e6a20ecfa913c21f8c3f287570839162e30086710b150fa629587530142180408384a5025219c422d83e90b17026c1e88419204d14ae3a980a10c02041c25281290ce20324178858b0a5604147ac90a502120a6c04d86690cca18fc23586010ce21f8c3f2894f1cde09c429a86348a571804338852a8b171d4c0508601020e1294094867101920bc429581050212026c1f4c3e907ce0f8c4de43e9894a100c4df806307d114ae295858b12f91d4e08384a50252194405047018c0219c42358faf07ee3c7c29b82f305d218b42ee866509ee3e6a328c6010ce23f322c5c0c901360424087847505363c3433487210aee461a253cf4d0cd1105613584a687d301cc55e43a3855a041404d83d11ede31141d140e988b20f8c04d858a8143105405080e907d2218420a80a101d20fa408280c91e3e19446c687211b9e042404b809b1b5e27ba328c9f51b261c846e78109012e026c6d789ec87d3392431e82ad1aca123c390872907d23c7c42b43e9a01636343b686510aee471c4f540e987d2105405080e910c10fa620a80a101d20fa41f383e313990fa622d84af0e42373c39286a705e2116c06483e9243e03b21f4c06321e903a66b28721247221046b28721247236344e540a1882a0bc4074898f05e23c7c05088271056364c1f387210e5a373c07786a11eae483c41243138bce17da050cf1f020e129409482f114a60c4c1f3852b0f7a1eec49c89811b5e471c13886051b2615dc39090b3053602840e58255011e1d62189ca5308b6032478f8107094a04a417884af0e42373c72f87011b5e471c04b8577021211fc32685f90e42373c0648daf012e043c14d810908ea0fa419591c708b611ac872918b00ba0d9c17f8313117e1e6413880a10396472a380c2f108b612bc39087250d4e03bc6e780c90e023d5c4bc8e9f00c22342380c97b24162352295c3e707a225ea074c2f101d220b21a1c061119d03a622d80c906860bc420a87011cd21c94353896f00c646fc074434385e210544c782f1105a0bc43808e690e423aa408384a502520d0c295470187ce0f8c4b6434386ea116c392870105e225bc03190e5012e42b41828343064e0e541dc452b8192129420191a30a5609c43a9896b00e62b2a3a9c0ef1b9e3d5c3a9896c8a5703bc6e789391eae24ca20ac107094a04a420a87210a5624bc78f8fdb1b26254c77b91f8925f105439086a324722104064845b11e620861358e2e8a5710543908d93020e129409482f10a563c7c7ed8985104e294c49a452ba47225ba20ac107094a04a46e78971082a35947ac852b1fb6208406489508a5714ac6c99239138914ae08287250d4e218406491d9020a032422d81090136270475089e2882b) (ReplayFast.packedGroup 6 0x43c2bb8097013636b4491521188b603247758f9101d9483e0628925241b118c2104f8f8e42373c7ac8e451229161622880d501a2244c4388f59122a190c91585851f1d0e96153810d8af20e9404d810c8107020c7bb4e1d9c3a411a781c2691e05482e1948fd28e1b026c1e6832901921c346e44f6b88ba018c1a2401d802e00740548f6a90e70d8420240e9813603a481f8872a413127c22941f783ee09428fec4f11f491f8e01487e2a3f3006401180e121b50b6e13182db1b9147ce300846b10a218d28f7c73115b53e96300883d1f4a1992770c6011e2a4132767c6011d9d019e0338ee0a1c3205c48a90e110e147b616782bd04ed47ae0658dc8a3c7116c8efc0cb241947761ee876088f309041218478a3b7026c413915ea26b018c89a8dc8a3b3372448e51cb89de16b42b74e25872a38928e4c4f31e91461e2848167230d471e229824322794396283852921ca1cca70bc0391c2e3cba8e2c12f00f200fc33e51bf831a05128dbc71b0afd46c630d8f94a0a31bf48d8449b82d2126a4b6c03100f643140dd8e57238e025224dc509067e00a4273896d0936155c8284dd9831a37628d8c7390a4938460168e10a34b06346dd51a3831a3dea8ccc16322cd464e02580f500d9463e30d8452a0a7058c284804720a5462e2849187808e19fa8b7c18d1bd145ae279887b80720c846f08dd48d1f1cd439c887b0d1e01a28b3c5090cfd4566226862ca24b18b430290f58bfe07d2872c6c3093543368e884b8a16f133c2b94e8d867201ba23cc15708f10b6e76482da8d730a9c85943a58d721dbc35a870f013615e41d2470b8e161ac47464f8389da0c2c7c18140a1630a9c8598ebea0ef10a4076506b88c201ca82ac0d708a540de23280fe874f0ca41e683a69cc71804731502788de3fe6300866d1e2a18b279ec66f0c023cf279bcec901cd129e7fc84a69d9f0af413a846f1d9d367e8d882931e6d152e0628d9e86fb152c1be50258d4e456280dc0c904da2ffa34fc69f0de102be03080aea01712fc28685f70c593fde2358ef89fdf13fc14585e71bea19527f6c139026a09323f1c4e30fc538d632182cb051d143e285853f1c6912ee36186cd1ba612ec395434f888e10ec22784410a1e0d3c29c4b1f9fda2f040b48b1e9fdb04ec0b78b1e8cff19fc0a84fd3854e03248b74fcd89de15b27e0c2d3014e19ac2459019077d20ae302827308de20aa7d0d0a90fa13b9677284aa9f370a4c4444f998a7a23b27b3c0cd1af9335e20681f699ab02a40e9407f8942196403f8f670919334e6698cd70b46335250ec4a114393e56069875a9f0b464c2464f6f897e46927b5c135026e074a73ac0cf1ce93d9e2a483ab06f936562318322960b14e43028b049a97352c6ca8d470b4635226a5cd4b1aa616a46ab4f5797b63fdc6354da19a42303c0af8c5497ff018422b8da121491cc60b5816517791c06380873117fd2fb610e8bec9eab3d54100821717dd3d565fb820b19f9347e82587311a3d1b5e19483cd01361b5a7a9c5b51e2903ee07d80f308a5054e01381531c3a361a7a6c0d504a134966928d3d04222e92303c63d020a0ab43034ecf8ce23b3a7a1c07101fd3cee7bc82e09e6f0a8416f4f3387e63c62798c6011e3b19bc7774f179e3a136a1f5c3eb23c933fe0648cfe9e2b1d3431f8e509e1f0b3c48d4e39852638e25eec6e917ba1abc72f84291e6136be1668dae9d17098c7454eff9ab6303c0c88c9891a323446b287209ccb09a422d8e6505bd3b6e7d1866a9c77096c71d8f0e9d83159426d4e0389de18ba476ce030e5520f63008668901b203403088ec901b203441e4ea58a7a41aa751c381067a0c22750c43f0482341a74fc4f31e8539de2898d0780b2057402b845297e70efc1ff4b8b8026002c038420d841a341c73b821d04062e2a106ce9f17e630341068bee97e7081410f8bf29d3f2d945b4820716dd39de6838b8704162e7a683c221043608246834e698026002c0364e598b4a420272bd1190092046c0544e3d81fa0d8c0394e3582a200140bd4e2f85a61674053901a9b9b098c7f74dcb88ce12da6e4c45d1d4536ce2368e13004a01ac1b34daf81ba029c08c4d9d8136209c8ae4cff820a1ada622c5fd1f2915760c8855c97eb058461f4b95939a2e3e7a8840496cf2d9c5c78b71040a2fd25c7c21b04062e325b3cc0f174208246844acb962e0cfc6a24a31865a0daa4fac01f002202524f6c01d001e02524f1c4fd1e91273623584690809271601786bd0df205042ab8308937b0de41df49ab87ba20ec238417782ee37bc6f14981826646646fd497b99e2169c67549798bce07ca4b8c4df0a120d042d4852892db138c24d896b861225a637c86c490f713b437c887a92c3190c2508dc892bf153c0c5438987122fcc683820f19fd0e261c48c0d03fa347a1c4c1fb071125462518fb8929f1c8439686e10de60a0c16f81e523f924e62198762926b11a425b476d88de18c232ad0ad0bed1256019814688f338c47bf447783ba29342ea447189220f7425643a18e9e1d540778e81095a12bc2388427074110d6204840d0bed10b61f19024874b0e9c1d2842f1e650446216864f0ed21db421a8e3d08f20442216c47f08ee373408843a987a2209c390842d09290436087810d086210cc23e847f07523a9432a48738e4221ca499c6430cc5)))) (q (q (q (ReplayFast.packedGroup 6 0x3e843db878b0c7a109405087c481d309d413c84d500460434074812103ee133400c879702ba1e043d787e50022008c00f801901521e2415d82ad0ca21ed215dc09b07a22d2459a903f02ca457a074c10d0cf209d43c087e50022008c00f801905360adc3d783d1057611440688e610f1203a43d542bb821a0adc3c087af05361f940088023003e006485487b50c7a1fc40388fd507ee1eb415d842589220dcc1e88497020a026c38584a9084a12023f8c3d10022008c00f801902421e2407487ab0a6e42f2086c46f0f0209e43f2840b0602367c3f587af07a628744928e7b0fe21e4414d810c9b3f09e43f280110046007c00c8d9f1cf6256c1e98ebf02421e2275fc7df07520ab42bb87b50ce220f273dc27509aa008c0fbc0d50c0a07da6cfc29b0fca0044011801f00320adc4ad83d30fbe0aee15d8788984f0044011801f003242fa491c1b90cc91e061e58771824e1f3a1e5c9230efe1dc41e5849d1f3e1eca3b8c3cb1b3e1dc44918125044a11a424e91f90c023bdc3c043cb87961fba3f4c40b184d1dc61e58791124604943b843cb9b3e1e5473d83cb0ff242a406387131b9e1c846c982ff215e1fa21e5c29f0fca23441e783cb0fe539ee491877e9b3f248c6cf8e790efd367e13c84d109aa367a73cc0d121510f2e3f283cb07823f543eb4e6b87f63f521fcc4690cee0fe2491c92304f2134426a87530f2a367e32489509247248c3a987949247180407187e50022006408f8d9f0fde1ecc491846b00de39143eb83d100c639962018abc9c8b18043368e7a9b3f0a74131811f12561fbc1498e66925724ac3f44cb784da0b92495c46305fe107a494c2691b3d249e24e846921b5249630289238946037486d491f89121214229491d81923daa48bc56721e1245637386d4922737c4742487188d219bc3164197832e42822c0c53f0b01205e0658fc48ed33b743b486db055617f44a747a581961b920bbc50902ed1e8e134875f85c63b246e446e580c611741318675a04a03b22c2c2a50dca3afa1f0c75d0ebe01b21a2c15f1975061e5048186857312341c58f2e81d739ac15c89170b0a205c45e826d068a244c65b83e110e203246be80eb12290f8615c89170b0a205c73c8929068a244c45e826d196e116c06e83e705a212bc08c872d00c2025c7d842b9868a244c2c288170f4a047443880c9057224547d6892907ce486c48f8491082a22f215cc34512261e943d1892512560f8448e82b90c1a09c433891f30cc90f861a28913124a24ac306811d10e204142c288170192116c33a892907c21c846e78f87124619c47d34925823a21c40828585102e032422d8e491aca3d2c31e82ad0922123c35186b1123e24943718f1f1f3a3f221a2ce45068a249c73288710b0a205c12f92109c8b39944388585102e0d144938a5312560aa415189151c8a245a732ce651cd70d144934e659cca047448b4e658b0a205c12f8e65125617f41528f1d07ce39e44944e659cca161440b829d122a116c3d287a31cf218044948e871b1a1c94353920f1b9939962c288171cf224a4735891505260f9c7324e6b8b0a205c16b825f243d253e06581e71cd516162c2811b10e116162c28345124e364c3908dcf129e244c7548f59125624541648f8f122e46cc04d89230b3a39563008f76929f42cc4a78915024616141a289271b261cb43798917224224ac1538e5505c5253e85980d50b0a0d144938d93091e0414724892b059e18342ce866b0c723b3c48b829f0526253a767c345124e16142478e4912561e943d18ecea16716141a289271b261c8424787a50f46248c81f90b3122a392414f892b1d9e245a859c345124e248c1d485770b0a364c390903f22ea24ac1538123122d16161a28927124a1024232811b10e2438448f83dd08e21c846e780ef0b0a248c81f809b06e6446c1938123122e46cc1538913143a24aa2c2c345124e046c43890e1123e11c439089252166247423284090b0a24ac754891301aa181477c4585868a249c870891f08e21c846e78491124a42cc48e8465081216143008ef8a1c32494859918d123942ce1a2892724721cb41a289270d420f8c76988bc9dbf0a9490b4e79868a249c1348edf0c0219b473c92111cf621c27c8c66d22a93b7e4958345124e09a465b891314a621c415285fd1e3a0f444918edf0b26029c48e8fbf07aa247a78ec0cb08b612bc73287210e4a1b64353822f040a373265bc92b068a249c22d8cb710e2037416681191b5e025c49183d1095e1cb43508f91016532de1a28927054e48421a2c469024e047c092891710e2205c0648cb7125219dc1fc8ea71e32247c48e83c107e6117403189230e1a0d1490582590a423d944954cb7824e245c8ec85a1024a205c08f8871117a09b487090b31e3a0b8c65b892aa3b3049440b811f10e2049c48b86050c02244c4958ee7854a3aa41318ebe996f32dc3744e1d9aca3b9a1d2c3d3074936b670e906e996f245c65b8e55204932de48b8ea91aca244c48a8e55196e205c0648dad23b132de160827303c632da372ce5f01de15e41e986e4a1670a6c79e892b023e21c415390b281d7032422d87a50f46180491585910b3a24a449183cf095e1c9435380eb241f03149078e711249487e48b86011e3a249c22d922b0b2224a42ce8923079e3aac25750b3824e245a6d6cdcf2166) (ReplayFast.packedGroup 6 0x2f1e11e8452977318fc3208e6f201d2dbe69e8b6f1a112e7e09a813703a12dbe1408c9896bb079c5ae467f8a12139433f4b5d83e63422513ca2715b52d268d3856c9687118c5a185f50c59296e21f8a5b1d892d0e27984f11d052cd600680709603137c29d8f4f0a4d297630084691c12296e278863494b307fc5d04a27944e313a111c0c508ae088a52bc29f054624ea52acdf509fe1952528c267196928f637086e8944f05bc5de4a13881e335a4e2c2c71ed926ee07b807292a30d54790492d918a24141578868863b1024220843723720c7401a836c924b16c482048d1881a10248fd47f594a21fd451381a10fea376c51348718b8a15b242cc0352371212627281630a1214a2423c33900e51fd63fa822114251fd652d87f514aa188452e47f5841e295a3f8c0310816103c03d919e8fd71fac51e8193144d1fae0ca818f14b110e621b84388fcb05843efc50b20c21f4e8da857e8fa30f8c1f389ba8f97102424647c787be0f9c4dc47018e021f1c8258b69042e2e7a3e4c4b508091f1e380904b041e084c5b741538a16054a3e2c09702311f0e19f830a8f7b170c88447b78b7a0eca3dac2a717b91ece2288ea08f5f13b44e247ad853e23423d5c45d1c29001601780048f5312448ee479f805e3e0a3cdc4e71d451576274855c89031244240430d89da0c320cec19d1c011e5e30088708f2315048e544eb89d638423c5c03321fd1e260d08144810b02142a84781978e03a22c5c0e90b151dee16090ec8ef303346224777854e24b2186c02f06191dd61fb86791cb91dc635b82e10856480238bd19b05c611d43788e811fc117b60ac8254829b19142f6400589da40040a04003800a000c0a68d868daf00e41928399202a3e0232bc4e91b0d161609e8ac50a5b2fec0b48bba868b14b41a28bd902ce2f8a296cbb9187205b461e434582c60d12257c4cf098217da254c84910b20f7c423442d89d2411a203c59d1f810e8e169859d014e129c7e086571db504866bd8d7f0b463602074c1210f2a101c1d180e90fca10b425784a90f8614b47c887bc8a5b19bc24e8f9f0eea181404d83d3104a1a5c05980610f3512a625784a90ff112be1d1842d0fca12bc3f9849d1f3e39ac1fc877f0fba482c3eb44af874a1f92216c42d0f6512a679883a2885b03a43e083a31e620e8c3f287f9085a04941d1442d8efe098c20c870d0fe639ac3eb41218242047c3f7441984c61612203c771074704843f74389967a03aa15ec4911d310aee0b68ac282430af407487e5003e006409080a905760e242bb87e507521e521c4c3d10f2a1f041d087f907120e8c3e782a70fbd0e8e0ef842c87431804336893287130f4414d87de85770aec3f280e90f820e2430083d10f2a1f7c1d4829b22d10e2625287e507a20e2215dc4a50802006400f80a90fca101c26284d10ada0f445ae8c6303b62d0a090c2bd05761f7429681210efe1f941e884911e1a1c8407783a30f6647743d042bb8f9e0af415d852d0fca0f443fc87dd092212b4390872d01de1bcc1d187b3054a485c3d043898ff219ec1c487f2857714b43f283d1094a0bfc1808601083239e474384010fe61f743bf857708b60aec1d085ab0fae14842358364892f11ac1b543a389461f941e884a5002200644928f071f3e11ac04b83fd00de2af41d18779208a1dda216c1d7099a00647d6815c857b14b415e82f102361e52203c09b0f290af63bf82ff095242b415e852d08b61f941e887d7080e3c1c04b84af0e5a1a8421644078fca0ca429682bd092e48e41e5845b023a1ecc39286a70e42032c6e486d704c6101c3e346d78196098c38b85fd0fa112a629682bd08d612a4492845b0fca0f441e58951023a18e425787211cbe1b5c4ad87f51cb61f2a36bc7b30dae1fe215ec52d0ef60f2c15e477b894a0b5c094470b84d2039a36bc5790bfa1932296c0e90f8112a61fb8fd4883318043368f3e8797190c2508fb8874f03245ff42bf8db2253a15dd0231eba36e2084c1050192438a074c3cb0f9e03a415f810905761e04008801900de1f941e8842508310afe15d86710c021284074846b21b60e9c0118019238619a415f80e0874f0aec30084a108d6436c254830105fe03a400c801100da0dac29087e5021215dc1e887f3074216aa084c2bb0c0203a43c083cb04f21f9400884d5004600643e4877b0ce2042415f883d074e07e403687af099a00643cf815d00c22b9458d8229160112a623582ff00220c047d7853723260daa20cc6511cc90e9e1388f8a821319c430084a108321e443bd80c9020a026c08486b50ea21c3c2548271074e1f4c2358fdb0c6a1fac29083d30b5512a63bd8791019204143d791f9055211ac36b87d28903115429644258efe0e8e03187d687131f9426884cd0b4215e42cf84011b010aee3c087ef04f213543f283cb01d21fe426887cf0c921dfc15d849112a21f7415ec0a1184d0aee22d80110046007c00c83a3023a42fa086c2bd21d103a608680e9057609d413c802309aa08940fc81e709020e242128bed1ea9120600884c51bf510961c482131ea90aee17f90af09aa13142fb41f78c3a2d9a086c0e90f020f2c3f282ff0f920f44086878b01a23e8431e85fd055642bc3e384551fb104363e483d105521f7a074c46f0f020f2c13c87e508160c0407487c90f52035450e8f9f124a)) (q (ReplayFast.packedGroup 6 0x1ba235bcd3d0d6e20b41ef80c905c21ba4903897d22e225bc16786e512751ade08286b7059e46724b2cebb053e098c69e82cf12b524c6498884b19fe25d2498c29b053e0a8c498910b199e16740dd8fe512e5200644a8129133620044d949218536167441e480190020a6c41c8967107a03241ef81050aee16748a389a29003200445cc9951072018c0398b16910f18042348920900334f48b889a301362d640db8cce8ad743b48728ccf110e356c2b8818d1f3234f44b2846722e212dc1e090f10e52406c46c82a7100232dc04d80610ad5221e443900f1171406e84589b4a01f42f42ab901b13bd22e645c8f991a7a25960398b1712ca3d0644e80630ffd259684589b5201e218245ccf41110f221c69e8f99112706340f14887910e25944ff4887912622e4150888692cb0a9c1568964a03725d470e88a49e83078c0c68f411f3234f480d90f19112225415088baa037422c4da898f10c227dc80d8910a1170ab415389669f330b540d581b9036e06c41128c991aba2d6462a908b1c513d0623384b71fba3d040f18dfb031a303c8788d550b4635740dd81b5035e2d6462a8c990a12058c7cc50f188220ce41a98361164a351458b86230f3e05ac69050ed824e439609490ed21ca15c2876c1291ab63c84872c1db199d438e0da8da09e4327e479089daa1c3137c8b350db91123b7443c4e2b898638aa2a7c54f0c9142de26190b68bdb183c2f650bd9366155c4cd4a87855e2a1a1e3c579078d42ce031806111b51bd61b786f49d7f052c75f41e183c219e417d42eb85d60bbc65a50a983ca3fea37ac6f5051d420625a8abca0ff018c0328814a0a7018c032880486f72f941bd45538c8e154a041c4a101053a0e3028e829383137c4e047c389c61f0a825c5a720fd1ece22287b292e305a44b84ea386023a8a5eec02717b9296e2288a5a94bb19bc52e479b80521e6a712c0391c49411e24f92148933021c2b8411189320442347c02b0d1d41160b490e49dc319b4770454b88ae152a731c66d1cc539d62258e7482130f24084504189ca414a58fc05d163d406e14f901a923b0f3448e503f9c260db2417c09b1ba12006417829f100137be7188deea04b0e7c3ef5023963e2af2203c60d080d405624f860f23753e2e1d884529d47131426a8f8a97730c041818ea28b2b2ee42ca500f8ea6263a800c2630e2f0a8c38b4ffd92ae3bdc4c44fb19f623d3a7edc2d50c1234f27ecc2a312b93f5e3368f3e87c310241f04fd58eba01b27e7c06100c623d27e2c0ef22c93c5e030826d01d93b2e1b78f169c9f393c16f843308523b2a7e0c409234e37ca7dcc6230bb53ece1dc80e89f63098c13688c69f5b04d409b81ce9f4706446ad41859be215ba0a6c27311aa18142378ecf029a18cc299852f0b9a16fc26d81851eb93a6e13980d51d3538761538e1c9f430b041284f9d8c0617fc48b4f8f854a0a9c43b4f8d84b6099c4634937854a0a8449b4f8b949a0c0c7e780e89f0f10fc228862c9f0714dc23587649e9b18147a64e8b8a2e36fa048c2631d15022e045809101ae3db27c0c3e3139520ae1638fe88ddf13cc29c42518c0a0354139882b04a115ae8a986ee8ac715ac2b14f7f89f20da250cc60d05a228627bbcf771d0d3de616981d49eef0b2c7d1474d84e603a4237866d0c02128429b86230e9a398c2068f5703e13dae1c5848c9ebb39ac0d34f57802a033c7bf4f558d8e069a7a7c81d04c2203a67ece891ec5330667e8c4104523452113ccb51982089c61d42dd84b60b7271dc2a31c753cfe2508ed911aa3e7c16791fd1d9d3ce6136806105ca1a7c05643c7878e3ff2791cf231e724652790c55701d53c763008921a0722482786c26b1fad3c2e8758400821b19c40864ee98c5e17fc2fb4ee589163faa51ecd211742296410c8ddd1abd0b7614e829303ce28f416e4eb79aca1c848fa842b08523ada51eca3d05053b3e13986050ed93a7674e8fe09d9301249094ec18abe3b0275fc57721f53a8e1df80e89d2f18043354e8b854a116c16f8e971d153a866a78d2d04222eb274bc4731ef1020e1658643089e1134220808302313a0e06a827321ad38de72d82631c6d39ee136806105c2393c376843308523ba256cc16315b1381609b81391c0939e625181f5243217ac2464e6f83ea0832723ce47158d39ae01b81469ccb058c6204e5d962e303c0b78d5490073974134825b10053976460825f100d387e22d8ee496c72d8c10f8be8971b31bc5f0818f198929665c681fb14b12e366848211171931b60c78c6c9c2b2dec1048cb09c23063c10d8b729c0302ec0704def949a07426dccbeb15fe05ac65f4c73999e3a5c5f54be586020c0c1db80e897973d5c6398be503262f2a639cf57032a31ca6cfc07d0315335e21d9158997729342ea4b798bb214342ee4a4d8b2603a45264b7799762ddc5bc4cbba2562dde5bb821103fe32c25bbcb7b03f62dda0f6c1ed04ad318e3028254988b13042618f0b031530f60f981f1099e006c0c54c3987ce3ecc6c6483b87ce20ec6c646858516387c1474177947e37bc3424003800605da47cc3e707ba23e2478cd15180608545cc46658c021992408c8f11021309e2fe86db8d661b6c4a74bff997605ac5f14bfb9f663ea2357c105053e1abc16f4bed85963e324e0c5a32101227e4e0809b113d2f76272816f1b0d) (ReplayFast.packedGroup 6 0x1ecc30d83b48edf00e42748b17085a1b04343869387ba0f9c88786930ab5001660784e9162e0cf41c0879b000a1bf40b0874318aa39640da8d5c834713ec0d190a08e8b1edc0da8b5918aa058c25d86bb02811b9e0d98b588da7063488146c986760c2234ac50d1de91a4e29e8c988ae306ec5ac41e3831a15c20bdc4f91e9105e61a0833d1aaa47246a2409d8ada3f347bf401d8c36341a001c003003a027466781790b9224d20bcc179024a3a9c0398b1704f2356c0bd81e318aa06cc0d881b503522d646ae8c9900f214ec0be86d50d0e1a4c6dd8fef1a8a1d9c6af880d08262e82349c5a1181e397427481910b9e47242ad8d4f070235120f1c16102d2303c3c48d5482f722f40bd8c990322303c0a28dbb1aaa2b2c479417b8b4206a40d681af18aa2d646ae850b0a7641843ef86c9073e1c746a785cf1aaa137c293417983ba333a04ec09d024e078c667409d999e05fc13c81db034a32640c6812515222a546ad81790da21afc04e84670342303c0468ba10056088432b821516ce357c690862304ee397411c8fd482ef37d46a2409d831a01cc58b81a1181e10b472e816102d63154690862304ee08d4689400382ee027400e817b02360b0c06e8f0723563a8c3498695199e46ac112827915222a540d981ad18aa3264302853708d618b46aa917d1bd2394c60784dd09ee058c7d180028d2b0b0c8d58ea31e0e05fc14581e9011a027a0bdc09d023a046c0bd811d02361e1a217c33907f905de04e801d02ee410c2174177803a0274412842f058e029c0bf8d990d09027600e81770139160622b8f0282f7250441b88e104ca3b8a0bbcccf15222a547da81df025222cc0bd8d3d235612c406a8e830c0a09cc2378ed91f3e05da0bdc5a104f206dc0dc81ab03622d646ae8c9918aa01e429f850b02fa1b54373809b0afd05de1478ed10a660dba0aac58f0741027600e8ccf104a2cf40ed812902f634f404e81b3116612c406a827318c50276412817b1fd2122c0bf828b1a7a076c64c8b3d085e0e740c6827916b243ac03c8a3f036a166c36886d318aa1a0c34a8047013a12c4112817702aa14246aa8581217209422c0c0d515222a54195846d08a62c1411c84f51b4112c68a489b1055e25020bdc82503b605fc64c842f073a063413c81b7037206c45ac8d5d21d6315403c8a3f0a1614fc245804702f61b4436a88ed0522027434186e703ca05542c0825d0ef1007600e811f003a12c43a2878d059a34f408d811d01ba04643b787c1012e20041508f3911a5200679c890c8f8320a4150885c8edf333c0ee876e8f1b0074258878d199d1e560c680948f1b07740ef811b0ede1e1e7d88ee28d271a4c0398b1700c222123b7c8e1106e018458b8e691d5d1da601891188e8b007472284b08d9f427c292469380e6203c41f8b1682f714fc34986cf112605ea2b5cacb1aa912c600e811f085e007408e83a3096226b44c389fb054234f4166898713f618f44d6847b12b512c62588d4f0e8a36bc2b547458e8a1e522b5c3a3023a12c46a7856b0d6e34f46d581b9199d1d161eb87c68ad70f7c4cc44b1874604745488405023636bc25889cd0ad61adc69e81151df226242fc87450c7a193c8cb876e8e8b17e44ac82e1057e1ba235bc9370d6e262a2b5c829103a0a747a7856a8d6f0a744ac456b9052207442e8e4d1db912c608d8daf12c6250441b8769136110be2008d4f085e27641e489e4885f10046a783df0f8100762b588870d6e0494753801d09621d1449a83f300e62c5c3c3806300c23f3c47488eb085e233a3c3c073162e1e1c83f806520a6202c79188088f0f210c70e8822885f24f42178fd28e8b3a9c09288b88afb20c4032880689633a9c092810f80e63d0458b401d803a45b435b401d803a3f6c43b8800803b1adc75381250b42192c258859101d23574234883d05361e1c3a2857d003a3c547b2825905be1ba46e7919d0e2647dc08747458f0e164441e829b09621d1441888331032460441a47878b2220f414d84690962225407485910ffe225c3c387a50f19225e78a8f6504b20b7c37686a7113a47ac43c474580e642cc58b46b782521adc44d8897228218147678ed901aa09cc69e8ccf1f3207740d581b10b8632641298d5b0e8a0644607489b935e180432585a10b223edc6ae8ccf0afb0a6c0db81ab03620b845ac8c9918aa1ba402380790a7e142c6e7857d0e961d2434186cf02aa3d640be46b78252228c35b88971db214dc44d83d9199e173c6a746b79122180443582671a4209cc736863f0d6d225e7ed88771121221e2b581df199d221603188ee907f019441f487785aa41b469e4801912e0b5443a887d1a791b960da8c548d6f22145ae88768ad71adc091856a8d6f1adc2b5812511651ade35b856b024a26bc4c48105053e38ec3728d3c8d6f15ac09291411a7a20940c68f99199d15ae35b88010ad520962b88f211ab5200609389f913b60f7c6a786011f4e10023e0c40113a20f4c6a74795880a26e41f28d4e8dcb0b3c4ab46b78ad604a440086b7116e1b9414d88890f2a1e4c3ff829d10f216543068b43116203145d046e582521ffc66787930f2a34f44438d5b059e21e40dc80cb0dca35747b1889d0b4621446aa46b78d6e217c4b2898c8d6f24c435b829b053e295c3df87c10c1a442c78783df0b3a09644be82e5104a))) (q (q (ReplayFast.packedGroup 6 0x303c0d78c990a7a06440a08161162e06ec5ac804700f21cac3688077005e065a0a0c789181e06bc64c81910a1a16dc0dd8b5909761aec2168141162e01de6a2835b0ddd00ae00281b5199d0016015900d005635740018c0f00ee35540028c55072e0e641868d4f1a8a1bf42d3833b0e722122186c4e506fe0e5c1cc8d4f1a8a00bc36440059aba01dc6aa8c0f09ca00ac667800306fe156c64c83970732353c6a2802f06760c2437b871b000901de607807700563574667800306fe156462a830d072e0e646a78d450aba2c5c84d896d05da07622aec4ed005e0584021833d12d6417a2acc4ef0b862a4454a81b30a262d641cb8d4f01562c5c1a790891f7a0354582450f920212661f388fe861b333c01585c300ee151c74241979bbe04ac17e830d0d0203045d0407780560694667402b9aba333c0018d5b0056063403b81971932064487e4197831a3dec6ad8c0f09d206b40d48b5918aa011c0cb8d550b4646620cbcc0f031a06a462a850b035a2d64274853b06fe065c6d085e11a9e16941cf81a38afe1d2438f8558832f011c274853b06fe417c36281971a8a12641ca85a51a9d065e37c850b0256068a03bc02b031a376c03b41778682411203bcb17005635746ad853b199e000c1bf8c0f09d2064464c817718aa05840cb8d550b4601dc24cc395035a15ec6a741979aba142c0b08d5b0056064464c853b0006065c5ac90610d8a12646a283951a9e169481244998df2356c274812b0a760dfc0d1c2fd061a1c6420885f10bbe16246af4197835a333a0bbcd5b0056303c0c8855b193101de58b81a31a8900ae6ae8d5b0a76333c001837f0932355428385a313821cf43a086cd0e36377c0158177162e00cc0cb8c991c52419c2bf8b5900ee0e7472b4197832e13fc2808d5f1a8a1ab45d0417780563574001837f13821d046ef87e302ed00ae6ae800306fe270439e86cd0d86333c607802b193238a45ac81b318aa058c287402b80060dfc4e087410d7e303c2ad8c5502c6195c0158ba0893312643c48cce8933356c6ae8ccf0006157458b8c0f09d214ec1bf8a91152a17ec64c849918aa142c2ba8b591c5223b436a8da10d0e38f472c8d4f06c201148d880728aeb13a402490c5008a0ce41ad8d4f1a8a396401786fb061112660d9849916b2353c71485751cb117ee60784e90a760dfc0cc88bd035a06a45ac8c551b42142c2f08d4f0b4a39641cf91b70e7917861b0909d04ea01ca2aecc0f09d2357466780030bf632642f0837f03662d6471486d50d0e15722fdc4e90ab6178662a81611b59156e0d48cce8a5300040a84499809a01121afd0cd0fc5068e56587e323a21e32002d04b0dcd000e001800506be333c24c81a3181d126666781a506be00c404a84991aaa01ec8878c990ab614a42d991088a5313946a78b591aba169c1cf8d9b0e961cdc294816d1cd203dc69045298a0e14a419c8b8a8933170c24c455b999e0d7c018855a885f0e7421745bd89ca142442487330e6a1b0c35e81510002361a1afd00d06bd15ee8128b588ab706942e4849901290d7e607855b1aaa139472e835f1a9e2c5c66781a515222a542bd8369007213e479785430ae515ee1a084a5008205ec3e385b31a8a357428385290e6a1be41ee87e28ab71ef4667435f999e172488440fd949a43ca002c003000a333c89c80311ab62a4454a8c0f0af60d7c6aa816d02c6348462a91931f7a013407e913d046a2d9a1afc4a5181e0d7c6a78031221e32640c884e91786351401783810ab60ce418486fd0e861a4a2adcbc31a8a0e04018910f193214f402090c50b4216dc5ac855b210635721afc03115222a541af8d5502da058c6908c5523263ef402680fd00e244f41a682438486114a2bdcd5b0062443c64c8191094a15ec6a788bd03ba23e22bdc031221e32640c884e90a7a0d7c6aa857b06720d546a2874502823574360871d0f1915ee1af8d550062443c64c84050b7a357428390c500e22d6402688ed18a90d7e2e7887282f3464c038834d06be471a022c031213101061ee87d0800b00146f68cce800b000c6678c0f162e356c0028191193201040b080448083356c6078005032232640d78d5d09d22c5c01384a500820ce40bc8d4f221e00e45d08d450af635543c687350d1e1be401f89ab061115ee88780391a8a0ce40d78d5d0b9e10041ce853b035a06a45ac8c550fca41843d786c482f3064464c81ad01562d62022c1a918a901066ad81af1aba14ec2748027025612945478a9302f2353c887840507fa00e42d085cf073a2e846a28d5505fa1dbc19f85070e661cd434784bd0e361be402080450af6088418585fb0c76082422a85e082f305e46a287878072443a0bcc1791ab60e044744005981e13a458b84a5000a353c3cd842d0f0e1aec3608e2500721c6c38e8d55221e32643cf83390f1a35743db8b5909761b923cfcd4f094a10141fe85a10b7a0e746cd8d5c8f37303c58b8a91152a39740b0816b0b9e31546908401080a144c31587b30656463a3c3c787011a22f23c6c5a320c91e1e6a28d4f094a2c5c27481410d821c743b784050672443c64c879f1f521cb435081410d761b343c38c5503663a945ac4787897602c23b7c5a10b9e16f46aa8d5d067e4192002cc0f162e2a541e080051a8a00e43b78e5d02c205ac8e483570692315469090c90a26) (ReplayFast.packedGroup 6 0x3d2c7ac895c92474674430881f055a17f47ac8fff1d291d1e4c4809312451946328874693633cb48ef4747823a1d1c2a5c1cf024e09d413882591216204c46488d710da032c08282a91eb2152c3598dcf12121a9c3908dc91b1623cc78f88fa8e8f04743a349239276248c41649a187d225d23a3c12704ea09c40e7825905ee0ba417987471342256c4ab8879233a1a224d0c2591342032c4d889b90d1222ca4dcc2a919b126c634489888e8f207c41687ff05521d1a4d6c8891312294c4c749a1916e27e44c6885f05523bac8f1468988b601843448d8c90bb309c7ac481d993a343a3a3c2e919b10afe35182ab0bfa0afa0e7c127039d1b7e90c80a900a2005487a43b795fe2fd45f541cf823a09c4159817f051607947f486450912191c59e9095039e09640498123011a07d400a80bb1df60edc36f890a876f118c2108f1112a20eda36fc8b30dbe255c4fe89f100c203141578aba8dbf20743bc885c876f17d43a341cf823a09c4159817f051607947f48489167a076c772909504b2024c09182f7011a021c4d68685002a02ec77d81cf1192244443688fb019617f415786df1b15073e3d4817f039e016400e913d0a32057423181d5097e025c0548dfb076e433c1e08a7f00c22fea0e7c17f039e268404b89b114a6251445b49b1928a256a3d4c95d0f52277a4d6c2b302fe0a2c09181e5167a09643ff881f0ef221824d0c17f21f6073c2c980a88463032c2fe82311d7e19324cccc030412340a4c9cddd131603fa4c8c5410b3d262e00a8b34930f40a42554973856643a24b8c91f0cd50bae1758d2092d70f8c8f849699ad209f4652496587a226824b1c5a319cd25463018f00928b018461c494187e20da249bc409049d24c61e8890292471ea44ba4885879222120bbc5a702ed16f60b185bc923b0a9471b48bd8a0e22f23e3d12f12a110b60b0842c8df7083c37d478d89be1e322ffc5ff0f8d24061398f4c8f67112c3d9417b873205ea476c4d91d451d36297874c919f103c7ab48cd9c22385245ec5a3160122e63018ed09147118c716415382c2054a04fc0a701d2027a323c6471f110b8615382e08f6b0a9c3da42e185c21ed637487b51b9e397c23a84732169226e5c08cdf082633d244bc2d11d69129e169859d014e129a448c59d2299221e164901e910b026c903915c90fb058c57248778ea62282129c60501aa09cc129487584d242c2418c70d1ce6247216dc0c905460b6a304c609106121ce025804f1b8d1a7e34f80b490870f4c720483f936a259c44a8ef712850ed61a583b4906f09744a1483390ce41cc46648318eee423c4a24829912a0abc4a147778eee21f443a482584e63bc2408c4c909961922407c2691da920261e99206900f0a941538878847f08fc5e347d3a0fe23d238fc00d1cdd101638f87d28487021c80942418482090a1eac7af1d2239821e2c39708090f0e4cc83c307aa0f144c847c380521f0a400c2151a2d1f960cf87bc8fbf02ec0f844b1896222423e9cd47161e0cfc69f4033806637ea3e8c0731df611ac02783648f8f118c2f9862c8f830c041818fb28cff011c33f43ad875a02123dec07d1d5d0f0e4c983c3133d0c86190851e8f5f13dc70145e18bc230ea3cfc3dd11b91e6e48a857e8f23051c00490908edf331c65a817115e51d7607b8fbc8eb72f6c579816f198d177e2ef8af28e932454825442d832210b23a2c4df12e214f479345df8bbe33121afc33f06bd12ee19c8404885b12ec35d842c8e87012c3ad47418086438232ec065132917862f08bda8a9318044918f628a2b152428a865d0b3d1cf60da81b110791ce623580728e6f320468d819117ed1cc61f287c68dcb1b948f78c408dcb1b940b0873117ed1b96563815f16051ab635686e51a32057c603472b9816064464b471f8e3e35041a08b0c8e3f0cec19e8b108e3b0f641ee88ee8d931b246a84719958e2c4c0c88ae88dfb1bec5f781ff16d11bee0fe8215170d1bbe3028485091201b4039846b0eb91b9637286ac8d0f1a1c6a446e7991e300c0c88d3a8dcb059c0b18bf68dab11bc13b46c18d82289a364cc070322324a360c6c102c605a456346c5965e064459c44e589ca05bc8048bdc8d83301c5888161189d1af6204922c8d5b313c5de816d18811a4e24b83fc8d0f32440c88c048caf0644619463b867e41020a2c037012605147fa87968c3715247c245fb80c220422f0c16115e5177e0558b408b1303e407884528ae3132c28a900a807711ac2b8803b08d628c401985708af71ca44464575894641522b8d0ff1d85156e83d8a888ab3035c08c450b8c0a09da028c0a900a237e21b1c4430912198a1a7c07100e611bc7ca405180a202a2190c43b0c590c3603188f2832f045c094401d8a2618ac00e4179809a00c40bc41418a0e142c6274077846a3882017c339064100ae28587d320dd001609b836f12bd000e015900d000a333c01585b315222a54607800321c600bc58b81b518aa058c6aa84ef069e18dc1b1861b08a600c48c9402f981e0584372400380560014667800300ee32640da8c55181e06940dd8b590f223554284830d12d2374a015c005199e356c0158d55005e37b4607402f836a31540b181b518aa14240d78c99032214f44768570805700146678003005600bc62a4077999e06bc002402f8a1a16dc6ad837f0f12)) (q (ReplayFast.packedGroup 6 0x42442ea417f82fe03aa135c80304ba099c1358818876b0ce429c430385322392180cd991e0e388217fc4f706250bd6237863285df133c32a42eb88c642b41da8f1085cf31f44ba42d1946e28e424642b1856a0ac41e483d113b10ad61e983df07ce2742158c9e507ba274a140ce3f013d03a60998139034e03a2049c09301d509fe76391f484df183409a813905a2037412b41db8c862822007c00f0f99073e1498e1c834f2d9c310820c81d303a40998139170903a6099813901c3073c37e4095834e2f2c075400f818603ac09b813901d20a2c11484d30266131c0ed800f012a03845b78bef032237ac13f41db818603ac09b813303b631ca114c2970f7d076e09b8133018603ac5e584c709a619e42b740e9818603ac26981370266131c0ed8bcb0ade19e406180eb01d20a5c70287be83b7049c06180eb05de03a414b87ed0f7e048c08e82b505621df43c987f714a61ec2074c0c301d604dc0998139181e342463981fd05ce0baa007c0e9026e04e414580c301d604cc0078135002e1e6409e8c03177a08a43d38fed04de1dcc0368061158d03a609b81390516030c075813317de04f43cc40e1812a030c075829702660a0447882f51a79025606180eb052e04dc099813918f62f3c0fe8c8105ea2dba043c08701d5008e7f480ea803f025c0574019802204dc7e8401180321fbc0088f3301d1006625286e100220254476812880230044370877e80231b8407480230032076c07081db023e02543e787f303b6004400f86e105fe03a48b18469093e0c0c26884d508160c0426284cd0f822f947f881c70376024c254848d0ada19240d38ffb240610945798ab7043e2bf2266c2ff01d2458c1e084b5099a131426c878f00c614e4291878489b3032426c8bb9012e09a489a87d9054e3ac226cc57704d242c43fc40e18c0219bc493811f11220382008c6e10022006403643cb818a1c2a0edc7f3003e024c3f7892b08ae47d439686a107ce02d43f783e71256115c24783cb0aee261c29081db05fe01740318f510fad0f2e3f78bb9012e25143d041db803e025437081290126004401184d9139a027c3e0401f89a213142b789f5012a1b8400884c502921e0407580e9003e04a41d18922803f1344262856f0f0203ac0088023003e006454281db079619ec18dccf7199e06545f540958186004400f8095024e0c6c08e894e863703a424f87e9063603a24a7c0110046007c00c90bf05e21fba49ecccf18f2064c67b49238cf61ac2370c2ff215e135426285f709aa03a424f8f9f004607d400f80110032260410642df8a9612b2141c397096d079e14e81e705be1ba437886e11d020a0c255422b84b61c5a0c3c46f01aa09cc8f382c101fe00c40c341319fba3c7c7a3412d825a04c411547dd81963f1a3d4c7b5054e0b7a383c7071b1d1cc616085ed1ca51bee7a282e28dc7033412d8e3888f718f4149847a8dbb152c724428388ea11cc14144a79c5e12d425346db8dd21bc40778e8120ad1b2e1a5835908a51ac677f86b1185a064c5eb46b1831e06546564681964e058463243c78b4e169461283c398c2058459142bd92f633e215bc2b719c633b42d28cee856f0adc2d485a719e50ade4b18ce4855b25ac1e141fb83262cb20f0c46522ed076e0d781ad1771073e5c286fb042207ec5b24173947a29644fd414b87ca33aa086c473150d010602086808187049c06181cf02e6030c08e810d1166048c3ff81cf116e363439286cb0d4e076c15b83e70ffe1814436806104d6052c5788cb9091e01cc1aa90ad116105ce15b81e0829705cc20a814b232104361e380c3056e048c42d80c9039e04344fe86050fde0af44c481050c7a0ab46b2893d1e961a8c21486b10dc63f24030890a8d031cc44e383d913b112a60468f10885f02348a843c78186073c1e3842f09520fa415b81e10d0212441ee8e4901921aae20a88d68d03277475b89748953030c30280c9039e0ac404981e1057a1fcc3ee83e7092210543d0442f878e032406181cf05ae043415b81e10142277c24889ff07ce105448843c7878e10bc04984a91c92048c41644a98922048c425442f818618140e782b102461dfc15e43c7821a048c43042bd9fda3fec0f4808d010e444a12fc42f0afd08c604d83c68187049c08e823112ae21e40498123103e46744a5849107ba105446440bf818602fc3404231823a08c408689fd11660abc2fe812310b6097c15e82b313121b6c85242bd9dee26b485487788463047425482bd021a073c11881e1053619e445d85fd12a222244a786dd0d56478c4364231917622dc6c687210db2397c86d81db05663fac7fd8639046112a608e82bd02461ffa118c1e504be08c215ec2bd021a024c52987a912210af615e810d020e048c49142bd821a024c4a881230cf212a443082bd109528c66118d2d02be317a491c923103d289e2d48cc693f734045cb49c19dd218d24dcd0191b6a15624b9c3fb00e525460e78972924721844168ef70ffd217623589508e8f180c23591d48d4b27f47fe88b2821b073c086417380c209ac7868cb5043605ca328cc291a6205ac593454b8922123c4eb42bf818a387a13ac4930d49073e08e854b039e09641388275024e19443a3885d0ffe22cc43c88bb057e478a42ec92310b6255c4fe912d10b9248e8ce892300c2116c07686a31b9e) (ReplayFast.packedGroup 6 0x309c087811f115d309e3b383551e5619dc08f88b697fb116c22b80e3139227c47ee89890fda22cc1638e69223215623b4c4290ca6116c22b80e31f962a344f3845b08ae038c039876906aa38cc4f8476980e615dc3b48dc4951b15dc0398a8d023e01cc45888ab1fba44646e24a8d86aa0fbc3b389e092a3032415382e31d661ba4376847f1cbe1a9c83b864e89c7169c27143218c060c82254c09309510bbe26082ee8e3f00dc38f403b8a6200ea06fc0df12a11f7622b87dc9503050c06149c78186271a475c5eb1519221609a8a808f470b048d5836f051a191c0f584da8e9b04e42f384da8deb03a43a64243811a090a2fcd1ab0de90ca627d84f50ba50446150863d04d203141498e4e821f0444153810f024a0fe44258f33110a214a088c10f024a047c3ff410f823e04444368677023e0494753811100e62ff4087829903b904461538f330652026c9028dcf0dd2044413682e282230a9c79983290cee3a9c234811111e50ca633b8ea7023e049419485f9054e032441887a311d520c606482a704da0b8c75986e90dda11fc72f86a70c9e10a478b45f98532043a194c1dd0cee0494753807317fa240a088c45d019220c4194809b0bf204425fec06115fd2fd62188fc497df1fd4530819314dd2b760b18adc979b016c012457da16615f239bc73717de2f340ca8c8897df063c0c98bfc951b0a242a747eb945229840ca8a6e83231fac3fa8a8d032228ca5f2c36906ca3bec226874297c737144c5837a97772f8c6724ac3959a1364561853902d205c45dd4ac38a722b345628167157d07b657d81ed15852f8e0ca8be091bb236c1ec88dc83db0654579408189de15ca00cc081026e00643ac81ec97bb030c472453f8a7e01e40be4a8180f6014c0124a07940e28142464a6d94d629b42464a7d818a01a20f3c29303cd0bd630282f486fb0eac1be4a359a4606ac64241fd946a29f40fe8a8097b31e2c07f46d58c5e1b543164bcb8e2a24ca5e3c70b0cd525ee251897a9773338419d8cea8b0719b42c14b8397d62e0c1108cfa974b2ffc0b78bd89557127c8c24a398bce1952510ca39144208845554ba38c120b546b38ba3044230425aecb5d03a92e5e07b8abc9717183412b420b9ae230641058d0e970f18246b88c1904422e925b4c46b07f92d962b38def0fd125964b28b6387ce0f4c4cf4b5d8476074a59ec5c70b863b6259ac13d12152cb66f884f90ae52c9e22d827e8f7f16443df4b238fce27aa541c4fd150610d43654b139cc200c41a747bb88b61eea3e7c5910f9d2c3e05e8024961b15340c54b0b89f615ba584c7f90d792c0628f84da95fb46941cd44e389c60cec28391d295d3469c2b947ad8f5a2b964fc812510bd2b2e02a80248f5b27cc42f864b094a048c33d8465215e03544d98ed904e6046c07f88b717860d6c17889cb131a0f8c3d6418d831a367a55dc18d1c0d1b860c690b6885f06343704131831a04c2075c42f01d512a625480ea95273fec07540c3818603aa547c18d1e8d2a1e0c68f6e8487090c0754a85831a40c23dec18d0f7929fe0c690a094b306347154005831a001237ac6f501d5206640c80ea8ac7158c075408b811603aa0c2c18d030920ae41580ea829b05340754a579eba03aa51fcf5501d528f60c68c449413063461e49fb831a3a12489c18d12251fa63f480ea8573063415c496d831a25b24fac18d1c2d257e0c6895e88ef11dc07549ed831a27b24f2c18d1fe924660c6891893b3063488049d3831a441a4e6c18d2145271e7f380ea8a5714ac07549c5a12a03aa4dcc18d1f2526b60c68fba930f06346eb419b833603aa0d0c1a101d506960d280ea833f067c075408d811a03aa0ccc19901d5060e0c180ea830306040754981831a379a0a4c18d029115862b080ea83bb077407545698ad203aa2b9c18d0ae5062e0c6818a8acf159c075456f831a15ba4bdc0dd22f925ae27b84da92c70a5c00149518582444249bc12313650bae237827301aa03fc30084a10812439c0f082eb0bea0c6480a870b126d253e08d88b6928b0a64528492f852a3872495c7f514c2063c5144927823e1822402c80500ca208a491cced032631c2205c5190815061e09e8bfc802300440c3473180221cc2217c011085d246e00890f8922f00444dc48f1802224ba121c01104850f5600883d4800b00440024575802215d22acc0110ab123b60088cfc8deb004437a485180223b2a40cc0111f39158e008856281170044045414d80220532401c0111d811fe60088e908fef00447b647f3802227122c1c0110b05165600885948fdf004478747e98022245a3ecc01123e51f5e0088fa48f9f004477047cd802239c206bc01101ad1f0600890268f7f00447fc47b18022398a3d3c0111ce91e860088f148f2700447a94477802211da3c7c0111b651e1600888508f0300448eb477f802247023bec0111eb51d6600887588ee7004448d475780221d5a38ac0111d591c2e0088e8886df00441b746fd802236f226dc01109b5009600880248dc3131c8d0465195822edc0b28bcc8a73065429c8b0902be2b8229cc16b02c2311a291c523184a063c6534523832a064c5ea44d989b205b473244d9977a059c5fb44d59af231740b38d2a89a31944268816d02de2c2a268c715180113366638be3032a33b2262d0931a0d10965b18bda8817))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab615685948143238405088668b330f7405a869d0e4e11c22cac0730afa2af215fc48f057d15266148bc902d22b4a285c62d0a1618ba2a0c13d11c914463cf88e0894f03a43fc82730da911760628f0c8863096413580dd18c50eae56b81dd0b6606bc291813d05060eac0b48c39158d0eae5db819307550f860b38171157d0eae723816f02c62b6a141cbc5184a05a456742758cae3142111c07d0356199c6d4895e82132d7c5a981931675022e0938109011603a43378469094224d4111902b04ea29743b98435036e11741d58661091909d633781250446224413b4223821203a4337846905060f842b8827514ba088c1ffc12504ed088e11180e90fdd088e33783e1023e042449a857707820494074865304b2152444986610e7a024c0758b8b03ca088c4298d9d0ffd088e1f0866f15c6047c49a857705060f0404585ef07fe10c47cd88a51162124c11144318ea636744be43ff912a36744d143e1850619bc092808b07c218fc2fb8a5d0c0247b433442838cde24d4234810901d218045a183ff0cd223b414181b71efa11721ffc08b01d21f32141c66f024a09dc2cc914c84eb1c2c2a440e181c22e120a2c673028a285c10d8a2c828b08141018a0e821319bc074808b0506051425387cd012a01f409381c50cca1dcc79e895f024a188c046810903822b5c3778276821319bc1ff8283028a02542538469096e14440e28f3d038e180413a80c708622aac08c890310da23ec409810911ad14462538283028a025403e8f31161a024a13ac4690c0219bc31a8259011617bc48488fb04ea204a253c1450cde1804499914d011625e43378b6688bb0f8424580e90ca619bc300846914ba18d43ec88ed0a222fca0a2c08b028a0f8431f8a54828b1674045866f09fe0ffc074814509421654330861a86870d0c40243ff8116234433783630506025424481c50cc90a0e329866f08d20a0a174c2e910710e9e149896e85d30a4c41642d78a9a150404a408b824a022c3c2879707fe022c3c287970ca619bc23484890c8612dc16b8e0905d20a6c32183a70f0a0b3c22e428385063c7222ec82d12ce25bc3d2893a874f022c3c2879707fe04941d343ff8ca619bc33283e10c6e1a540e28094874f19bc32987970f0a022c13c848908d212dc16b91ed1c110b5e41e86370d2a02544e9859d01260ffa045c7851c120964329866f08d23a3c16b8549024a117425b82f31126022c44a8bdd107226a404983a712420ffa22ece0905ae190c179896685af382433784690c021e1412c865305ae15244498643096e022c092845d01260ffc2ce88910cd20a6c253882c8687414c1a144a792de22248ce875e88bb1e1433784690ca60b5c449808b096e0f0422e809307fe1ffc44884a714362102253c0b5233a46b434b408b8cde11a425b80e90ca60b4c253883d07fe06ec6cc808a88bb19bc23486531c120b5c25b83c10f0a224c12c809307fe224453d845d1cfe1acc35a86a70d3a02d46e48a3288bb19bc23486011c121e5c3c2865305ae152425b88930916024c1ff889114f6167433481b7077e0c9c1e082590a4222746e4845d00c61c0a53dc0cb019221e2519c06111e5286e03288128f0b1e5c074866f0f0a152432987970a6a14c4074866f0fae23b40e284691b4e3c7457e80948ce729ec51982091435194e0748653024a18048f6867295fb1b1c735879694eb103c2464a6f8b8e2bf250ac2fd005a1f0c8e286f68b53299c2d48a6e886f10dc3efc4091ebe46940494789810e0092148c489081a103c1478291058607d221bc441086e1f7c3c481a123460daa3efc6c7142a298410f8a748dc30be4001427184e2030c0ef81e284e3307c2a387df201a030c370857309ee083406182711359311e1ee890a983f403406187df05ee31ca3efd00d0fbe1c02307c60f23fe147a57ec43708862a443fa8635031e170c8068a288fbf13dc06185730a86078c37085f7086a0bbc23190111e923ebc2249178846f18ac22982370fbd1b4e3698afc82b7056c28f42bb82e20aea5f3c679183e311406181e30732296427b86548b4f169c63a8ccb031e2f9a622c2f70e0130f61438e18983f0be404a4bd387820ac46e2804091f323e44fc83df11ed2f362a3856e96630e5c0f146e78e8601b2372c4450882103c5e646c59a2e34ac0ca8bf88ca32f4437341fb96621b140ca81fa8a731cdc3728539187219440b2819317891a1e3438c1f032606545e94c1f9942063c60f4c399582064c56741fb83f62cc2615ccab1aae063c61546c983561ac2291c5230d91006e00d800d0f29309e6ec8981001a386a60ac193176d2f465e88193031e30525e8cbd1032a326a5fec4f7073228e25f7c7591dae009216cc2d919a12a3615282e30dd21bc472f8e811fe6396a457c5f521cd1e4e1538ea90dd2485a3b4c085202e0252329c66d0c0211a478c87930c69193e1318eaa886706b408c442b925640345f743e18cde3d8a073cf3705c5019e071805d04da0b8c37486ed0de2397c3538e8101ce019c21584330196193c23984ab0ca603144f888b312ae118c30284a307c1194e13682e30dda1a9c02e80e70ed2194c06288ae8ca709b417186e91cbe1bb402e86a701ce019c219865301c63f2c0628a8c8ed3038c039406780ba09b407180ed00ce10a422b864f0c7a1da45fe8073115f) (ReplayFast.packedGroup 6 0x4f42e983c10aa61acc14c81a3905226d20c3c3030d6206a429340478212011c0008155098612fc0ee81df030e1944304820d025203dc29985030a461a144d68395002a0c44343815d0cce1b0438c80a10682165446141878212011c0008155098e07740ef81ad035201f40c380390a8227647b483111376083437288eb13ea280c18180a1151218dc54541878a66140a084c70103ba04242e886b10ba206a40d6815509e207740ef85a10346195c18191cf030d068e35684b1181d04260aa84fd09e2011c00084c1097e07740ef85a10346401c16d81af035a06a439785d31ed2187c308817d073604a424188cf0672042432b83291a7231245a69041180504260aa84dd03ba1b1433381088653195c35680a11f1a1654178886285b7194414786088347006c0bece2101c104260d48d170d5a14e2023c677126a011c0ef83fe808f173c2e483f9000205540ee81df0ca613fc02381a90f7a2b0c0ef81dd06060fe40aa84c3024a26b413582db19822302023c4ff0e6e04941354001853606ac31d844903be0b5413c81b9036e055426e81dd0b420ca42e885cd09b246940008109008e346468e8c811a2e19cc5a34109991234cc6978b4b0ce634aa023c193190e28d459b8c8b1906141c29d839f0702068a000c1df03ba05540d581b7037218ec224832909b246942e685d105aa09e40d884dd0b42195c27d80011866324c59c804702ce4382000c4fb0a7a00046a381091aa6050429f839f0f35000629e817d16662d445ab8b4f02ce0e048b3800109c505f68c38079189a314c3a4817c89f731445aa91871aa113660ef81dd035618ec22487370cae0a6c0d5863b089207740aa81b703720ca42e886870b9a148c0fd81b109ba168434a84d90cb90ca619485cf0c5e13fc358432986521ac2224c15503ba171c27d8449191918ee0ef827702aa130c0ee863b0b8e13dc27d85650036448a31dc1dd028606dc0d881ab0536055426e81dd0b4207ec31d85230d62174434386670d2a04f432ed18b04e918ee2e686b082d305a45db45b78a22149c0ca8b2916c2319c6c2863b1aed15061ca87868a4f356c6aa8d4518aa126c58b45119852306c5e48ad3093630b2270c29923d112c65ac8d550cfe3152256c4ad186a058457544ad82de058c56a43c38786315c0b08b18878705bc56e413b832a04ec0d483c302de058c570413b832a063c09d852302de2bb216dc08b1e320fec08f810f10de23d446582db102910ce2a985110b422fdc2a98c07181e18842dd85c7181a302c60484e10a0e14ec45e85270e661b0c38d857f073e2cbc0d981b7177a300c1528de287571ac40ee4283835a06cc291828302d23052157c1b50b6e0eaa12ec66f182506260d5843282ab12c40ef818904ee07744c0825d055e0a642a9813d024a046c43681dd05320b9437486f11d0223247548dcf03ba0a6471d82a31eb211d490384ad11fe24340aa88d2855f077c0ee854103be12c40ee89810aa60c0c0ee89810962077c0c482770aa6046c32e85c90b9e17448f48943112a3bcc4da82af0d921ace5e88c13035203dc337cbbf02d22b2232ec4b103be062413b81dd130207742a9811b03be47a44a188951de626d41578c1103622e5c32e8537163d154e60285d1181d12c60ef818904ee07744c085a10cde154c08d81250d6a144409e8c0f0d2a16ec2e385cd18163024603853b09be12c428383d107c61b3c2bf451183be23841e883e30a22237c86188da8aa707744c081890cde03a40ef827708de046c35a86ef0aa6303c54a80f7162e2e845b380ab04422d646af81ad036e01ec18986b10c8e1b7c3be8ae88aa7077c0ee8981031209dc33783c104ba1acc08d80e90d6a1bbc17286f11d02364c1e883dd0b76171c31090e713ae154c3818955114e0dd43bf470383ba1a5409e89088ddf182416a8d3d0b8e18841068a090ca11ad607486b48d6707744c0866f031203a40ef82770236049435986b58b220e843e0866d12f22d9a359c1dd0d6622d44868959054604f434a46b383ba3e3c59a869583ba077c6078c030b76171c2e681ab036e0b546058c07179e07ec13c8673a096245429f466f83be062413b866783ba0a640ef8125135e0f741f183d11336265486189a2831307744c0825d03be062409f8299060604f460086770b8e26bc39b83dd07a206b44cd8f69134504fe0ee8bf7027a04fc29c87370b8e348229cc5a1035e06b40d48d1d168e3104023902522ce14ec68c85c31a3506260ee898103be19942e88d2103be07744c086650ca610d42e885cf0a7206a4074829923d20c0c0c48a490b0a1fe458946659a2e2fe409e83028a731cdc2e48d1717f2063c642425d83ba077c12c8449130219940d581b1036e06e412e86870ba21ac212ec9810cae19a40fd826b01d209641e0839f04ba199c7df8ebd21721c0418980e084bb0964133853904ba00c45f1893e8cd31cac615466791be096c462466583be0774135846f130219941358259011e1c0407083131c423c7c00a80bb1e851996074825903be09ac3e781dd1302112433286510036046c34286088ccb09640ee8981221e00e43808a3901c1195e14c88370605194e2e785d10c5d112607485c30b8e077c13587af08de413432989c10892150c2a287ca8ca709ac3fc904c8c6f24b42ca83d1118d165615282a310dd)) (q (ReplayFast.packedGroup 6 0xc4e2f9920c85f71c2c74b42f5893e3e2a176c441081a2c0216dc47110950ace566816d07c10abe7b583fc855b275c1ee810c85232c1c8248ac483cf116c0f3427584e60bd2137d07110c9043674c8475021907f625084a320f60b540fe425d89e6370a127c23320c5089e71f8559159615d2050c299136500460498bfd22de1fac55a809504ae0a244fa90ad002212fc189401181262ff48b78ab50c22187c3f58621012a095c044808f01be02ec22981e9002a18741448f6b031e093c142902f066e00443ba83f90bae48740e381c11b320d1403ac63701410046049916f17fa187426686210fd62ad404a825705123dac03a808b04ba004203acbfd012645bc047861d0c4202241138095156a004426680750ce223ac12e87eb1ed5097615b85a9049e36fa03ad16f156a0254308861d0c4219ec03a818d01be07a4321922b0fce103c7b581c1031e37041a2850f16c60f3c7c6422781260be41014075894219041bb87cb095d01be101807500de0224047800101d2047409382b30c8e048c07087010bce037c00a840f017646f477d8003044e136c3a384030e8e1c040708bfd0626118c45c8a1104222462113c4bf09ee13c40ae8ac310da0c6448540df81d20094710860501bd01d610182710036038438085e71c421814358910f21ae00e452d865480df080c1ba870101c20bb4823828917fa1ac2008c0e10e02179c04a8ab50fd6095c144848d00de0dd403a861d0c3e27d43de8a85135a07b48218011044e049c020cb8f1ea201040c7422790be04a48b185fa80eb333c03a8bea80df2ad43f580e1012a095c144848d050a01f43b48f6b031e01bc49a82fb13f2333c14c896480df2ad43f580e1012a095c144848d00fa1da41c790d306fe1c0430e84cd00de07b41af82bb174901be380861f0c22187407082570512123403e8769071e3dac04782850e86089c0918be500dd089e380861f0c22187407080e90e86009405d91bd12b6097411383450532238a12ec6110c3e1d0c89e425780fa261c4af848c84a708d46134223800232ea103c75904ad080e00088928403080460b820717e1080610e82031a1907ee54b8a9b0b462a620efc9d908560ae20c8c1910426080465841dd826604dc04a41ab878609720c8ccaf040e32d20c7cbbb198905de48d83330049011e846806c8003011c000415592360dea09dc2c9224d042601b8a8e800305542e6810908de19b4000860504e618cc0ee85c702761cdc46a80d50a46174434385bb03be168433386690a0e05dc0d981b102b2055c0fd865112020e7c08d818f04f20a3c398848b123e13741dd83370672149439986cd0e3614fc2bf853b1929063e4c98ebd0af61ca4133886882ef07740aa85bb0b8e04ec08485d10d0e199c33485cd08de19b4000860504e618cc06a825304aa1ab40db82c103f6264c1cf8ebd120505560aa8177167a04220aac1770b6604240aa8001098e13dc3e04189846608d40ec4177875604ee0848e8303ba06bc000866d0445042609d81df025204240ee80dd0312063c35884a301ba0b340ef813b031204640c881dd12da06ec0d98daf031e170c2e481ab0c0a095c13a8df104de18b4190846b050617ac26d880309ba0ab414c8d5d1a9e31546aa8177162d0a0e6f88e191f0909be312826e84eb0a44509426f89ee128c6f8874d12f605ec51c41ab8b861c04307824d09ee29bc6f8874c8323063c8aa81dd09a6135c4f691ab235e110c35886491c31063e09d81dd03be171c14180390356064409484a305b63c1416689f50366063c04f84d309ae09bc8d58648831f04ec0ef812903560b6c16680dd044a07742dd85d10b8e17340c786870a460d0402e91bd086213840ee8523027616843608669097210cc0a0873320d209d20d5c2830072077c09d81aa850704ec0ef8283055e06ae09b81ab035a01f42ac8128855f0a0c0c781df00ba17442e683690afa077409d85c702520b6c78282cd03662a3c3289007051e46241a1829505421b043e94283831e01742e885cd06d2077409d85c70012023c15781ad03661a1c2918341065205bc14186c0865323bc1ee88e885b719b400042af8276077c09481dd0b763c140aa8001097e0b4c0ae82af03b1063e0ee85c7031e077c09d866d00023c14094418f835a063a157c07d02523b6c7bb895e831f25b40c7413b8cee022c0ee83f9024a2a1477d811f03be3a9c78c85c907e6416c09d81fb031e15f4087907f113d063e38c8c39032a063c576413b9e32173c2e483f903ba3a9c8988f71011604945428efb03be06a428882af0afa043c3e9813b0d810abe58b81951651061e21e843b1df904fe47e83d911e90426722800081b718142348634800300040ee81df008e042409f81870b9a0abc0d4818901b609dc13583031df61612157c5c703ba077c13b826b0e6d061e084815503be061c13b87ae830f061c0848047000207740ef827704d6062439b41878212011c0008187088a128c0aa84bf087e114468380db098e07742d086b11df601f40d680d7007214cc2db418788a210fc81c8154827f042402381dd03be09dc1358d210ba204fc332410982360006000804782860772000c00102aa130c25f81dd008e16cc27b8565150a057438f89d9151e0762023c155008e13f4278810903be09dc310800103ba077c07b8187055e) (ReplayFast.packedGroup 6 0x88a0c3c12512e63c62019c0e910320bdc2e080330c6a118c186403385ee16c42e0856701d220642b480330fd2061c31287c70ca9061e0088ec3030e1b52019c01105ee16c42e085670ac203a400085ff006603d4253819f0062021c17f908d161d00ce2e085ff0ace00cc074881900e611ac1b1862c85ef159c074881905ee0be42d68a4d1db200cc1c087390c590e062ff836385fe2d9a186c62f05fe1e2c07042f981d200042ed852f092a1fa417c81f71d9d0be629b807285ef000417b85db0a6e42240cf90c503a50bde008856701d220642d68a4d0daa17fc17f878b01c203dc13b42f381260ff2142c21d04362ed2079cc31181e087c5b8406f80220bdc0378f9104ed01be17b800105e619b430080e900de1f0431687b10b1e14cc2d682850fad01be7eb82f7000203a4179866d0c0212843118591074239441b185d50bb625e431f9039244601bc8578f7d165a03cc12142f781d20bcc7b285910f410a1637a8285012a050c52b42f39c8a11bc04582e7802204a214bc011135d09c6008899484d700444d44219881a132c2628ad683d7004413541df854e1ed41714193802209da072c0e516f503060608b7a817f025401b82ed18d601e40978af3007e01a45bd90cb017e1b444f29084824f45bc0e08253199a31ac6588b7b01720c32091c29304ce345208ec4a106c6198c6f887148187120410f841680df180425081eb11d9007600e831a80232a040918011150201ba008c127002101be06182f318e629dc53c831b04e20d7c5b3401180de2a04008406f823a3eac08e80c305f22a0403741718ede13ec4918171032506461768d550b46357208ec0c3023a05240c88a810246333a0c8c11d01861b840a4c2971311048e17b80118022038208ec149023a030c091896310590476091811d0ffe20b428186791d6e217a0a4c0c30292064417c821907d219e4338827112ea2634173851107b600dc4c08ce514e244cc0ef421981860a5c1f482710286145a0c8c00301860a5c0a480c91342030c14b849107ba1aaa0a4c3810a1e04740618889052e000c17c82f7006e06440a489e5147a0e7c65a82190785143e1c080c30a1e0a5c28bc0c30a220be454a8a9104ae1ac2288c0950fd62ad412b43818702143e08e88888703030c14b800305ee0e0480680e087870f0c5bd45038ce2218227fc3e71f01064e57d819315cd0f0e1e18b8089f731a40c98cbc832300dc0a484c113ca06340c8839e89c709b4130881a84df20cc46c826e878f0e5c04a43ad875a26645cc43ad875a2dac1028bf0875b086c5c4423b84760914070430387a620ba144c709078e408a0f5c33508a6015c28f417982f22fe41088c0482f3086c400413f8a121afc34185291c8500766398df7010200747da8a7909f609c43f283b702f213dc1068285051204fc2d881d7075a29dc246413f98e6276401c8ceb06d223740ff810f027d05e6639854709f615ca040cc730a8e13ec040401d98e637dc2a3813714f205e42778513055e136c27181eb0bce00743804179999e31cc0e085db17d605e41078cbe82f329e427d82710aaa172c53b8beb02f22bfc0b7830289f715a46398a7914ee0d7c271c9b916cd1196498890a87db11948354329a066331a176ccc90652356c10181a107da1884176447b891a0a2412b442580722a3a1f6cd1b181208545ce43338c0a114a194c2f91ab50c362098a1485db35641998b9c85d313c43a642af881a24ac09b854709b50a3622182ec83ff1c7419483e311ed062e27880050e9a0a3209ec6790cda20fc33b866d0d4a19e43368609027a22ec4c786e312b904f609e888908f621e209ec6790cda07fc0c5813c83ff11542478e49204224ea0c5c2d50c12062c3d4825b1276181c0ff8b9883170b5430482931276096c529877905d208148738621172104f64a98ef7130501d609e8001061a177433c813d00020254380830d0bae164c2ee86770cda16340c7820d11d602540e2902f00fa2c340e081c70fd62ad40ee861b13ea023c28185590f4604a407b8ad700e904f6000830d012a2ad43f5842b0a0604f4234846b031617543148700831701f42c68593000a0aba09ec20d061a0fb400d91250cf2025455a842b0a060774380807d0316160c475902f0f7a07b43ca87eb084a04f47c183fe884b09d408d88bf15ae21b452782a3054e232a1f6c20d012a1fac55a81dd07da1efc47583fe861b0004186418b84660a140fc84cf03150c368df84dd0c4e2e0a09ec30d027a1092186c30d102513768df870089b3119480887a689af00540f842b38566135a148cba50521135e56684d715b22b1226bc16f0a5912c62588cf08973111c28b8756896333dc2d18cf888932ec45d985a3175d10f626384d30ada0772219c67512720b8a218c43d1ee910ae1ca803913b10ffe03e848d1ed615420fbc5e703ed0fce27b8bcc87c33f6445d43d985aa458215cc07d057216e419b867a879f31bc0c98cc48787064c5b943bb80f601421d5ca2719890e7e6668cf5032631da1c0d00d002101062df85af2286200a008cc4500222ff41384011988a0be4008804086f7143c82c83d313f1010606182f90fd62ad45f38257051227d40938c450f7a0be4061861d0cf2187c020435f9bee0a2470c4321864233d219bc64312bd0cce10f822118110c865f481951999))) (q (q (ReplayFast.packedGroup 6 0x80604589c883ff09c411581238246251a0e7c111139d048e08889cf0116048c13889c9039e227406483e71b1a1c846e780ef0e2607fa091c841024a08040e7860d04e2227404d89bf059e1f9c479896f04e60a7c09142019082073c44e82711392168427f82011b261c846e780ef039a07fe4b7864303fd08063ea82eb1385073e44b809704e2168408d81cf1392101c4df86db08061cec1008223052609c2100c2e5198a09640d98a1883ff455c8c18577239a26fa088c11103fe210410c820b04e208044df857910e90806100827104320a9c08881ff046e42c44a882e30aee1ba43768dcf0d4e481404b83eb2262160440642198432080211ec06112a107fe138812503fd082e1388201021e272a100c11104e227241058200846f09a41384223904627246d78f05137e025c1a183d1016640b478941cf93920f446d789be822309c4088811b039e25bc31e82a1108239ec47941cf874e09c2088c271022204944e4889d074e0b82088c223039e21fc3fd82710222226423184a8839f073c4b740c5818a09a407341cf839e09c2111c96f04e224bc44e4219823e22720ffc9c90432364c3908e5f1b9e046c0ff820b128d086608d89c9138642e4178889c8403251c100889d023621040488299123a18e4415420184b6041c75487a904021c8414c8d93012642e44e1420b9392082c08d889d03be099c479420b93922104105826903be2272105c9c9041609a44e18a33057d082e0748f0701ba128c30286bd00aa48348de807b215a009404789e284032274529884083ff364444e41f799d208745f041f1811a1e220f7c677001504a62df85c10251069e6628af3067a330a0c3c329187505ce106862101c1056e2f585e5041903f60c6809481bf069c07040458022024c0058677000203a40bf8095011a021c2e285bf0b5e206402286210c521dec13b90e702360c9406f80fd004a069c20780bb02b614747188365144201c484981fe82b703f40e9851f0662416a07ec33502b5037e008800b02fe000404a80450c4216bc3bd827721ce0c94314856101d220642b385bf0b8a021c04680930cee1bf43f4836f243207bc01281550f1e423410c81ff14423e12022c00102fe02542b080e91032002c2b385bf0b8a021c04680930cee1c0404a80e90c3e10d402284cb2446038406f80bb1e2221747fb822d142211940bc40458e9a1bf2019c033174100ee14280f2806708846af4019846a383c0ae400d822e0742005c00b0286002c000801c80170044074800d103215842b38019008a11ac1ea862d001609dc0f88b670bce1d3411a80fc801703a4006881900320114235862d00663f8c2b083d50ace000403785a11db2046c0c38df51bfa2b7c01d836b0012002c0b9805919a9061e235862d086a2d9c3a68f090a0a21745598a4309ca28320b9c0110e9a03a46fe8adf0012002c37e811b0a320f62022c045030e05ca0f8c6c70089061e2f386c716cd05ce0068567008a17dc0bd90ac8253351458b833d1a9d014600888e4803300643118045801a00048068b828033000429b800d0b8215a449a80331d4239ac6dc81fe801b000400c8a3f030605fc022852f0c460ba4006800101d2006451f8045030614bc29981f709b500360a3800d02e501160088001003228fc0bf804501d201bc2ea81c50252088c028811b04a218244bc819b075904a607484fd072a11dc2ff910c80a300440008033008a006451f818302fe06042ea8593038e07140e0805105e6401408c812880a301bc88e8a3f01d2127404686e507fd006600c8051024a11a417c4051803200042ea8593008a00cc037801100a2335c0c3817f038a024c1fe846b06d60be46fa8ecf170d061e04a8df524421a4a028c11b01262da417c4019808a03a400085370a6614bc2da8a57030605fc0c087f909b610340c380510032029c17940198022000452b818101d214cc0c187f90a5e136c206806f008a16d40bf818700a206fc0e1853705e6127c05283b11cd6023400c87010c1208dc1054051893a11a408f8f3300a1061e008840d0a6e000403781f1093a0494234811f1e6618c413b818708f2075c11e858b0012051c10641f18022000403781f103fa0934767860905aa34f40eb87910816135c100424d802204a40fec01102363c1413b41f19cd61c020c3c011049e46a2022c03301d2000403785dd16f2176429b85330b0e164c3fc80450022295c0e281c7030205fc0e0893501d2061c3158e6b011a024c7a484230ab20b9c12886091a7a08040f88ba3119e291c23241878eda3b1408c82e6808b004400085d90bba295c0e281c7030205fc07481c10b0e2de4037862305d209346928609011a1562019c01101d2000401980450bba176429b853314ae12542c38a4d02fe07143fc840d0062024c7a4834f00e6262c857825103e207f42ad8623145d01160c3803305ee11bc17f8ec3008a03dc317404588de000407485370a66295c24a81830e021fe426d8093008a03d420683fd009e482217fc2f7030e00cc0008a3f02fe00c404982ff0a6e14cc30983fd086a127c1a742ff802200043c5806f0baa3b640e28979023618241d642f7830e00cc00080730a6e11ac2ea8e6905f228fc0e38efb0062005417b42f98022142a17bc01101d21e2c51f817f038a37742ac90a701c1088e2ff84230bea) (ReplayFast.packedGroup 6 0x6fc29d85e1187600ac1e4855d19860884212831113ea0c8432285f684bf120c36941a7834e044211ac18f044f469411341a7846a177c66281a715e60f8c2128063000a2b9211ac3e51989089e8df84048247048c24640e581ca32d2008c0030022395416e417b8cb20b720bac50b199505060ba85c50ba205ec04a814101260e2c55a87eb08f505060ba85d102f6171404a8141156a13340f687eb085614a44a08519022105060ba85d10b7217140bd84b505da16840a08adb16222b1c58a85090a7604fc2de874b04bd0506663822718a62ef40a084e4844f1d04176417b82ea12d40ba85d102f60e541fb8111030f2bcc28c8cc682f705d42e282ed0b7217442d0817b06722bcc61d8cc71996137c822417b822237941fe84ff0a060e7429d802b15e505d600084050bbe00e403d8175201a04cc28085d702f637947af846106da40fc22780bd1bc2179c526417b880a403417685a106fe00140cd8af3198e30ec662874518d505d600085df001a175c0e38094813b01bc4c740739d2e0b72023c50902c6400a020ce6b0c4e1874380400d801a16fc27783e90082061427785bf08e5010628b8a60801b145c53180470a2e00340208073013a024c0448a6118d63864091c33705b9027628b87e518d501ce020800d008e145c29181230a5a145c2ef840500f60e6401c879511f2067c6484041801a145c08f84b3096a010409185df0862392c0c383ba8083049477d8073065e061c15c915b073237ca006c0410b5e17140238517201a048c28785df073200e436b8a8f063a10ec227832b065e067c82d8bcf044e0032020c517201a00c4074809d137601c487790c501c21c042f3914b0fca1844020409d8b8a02740c3900d02ea03dc07880e102f61c020c3c44108120c941b2417b89ee37c442e874c82eb02742e28efb065e012c1b2915b07320c74365861110f502762e283ed01f20c943e84047813a011c07c8738808f027428b823502ea011c862914b013a011c039812502f6044428b83c50251011e04e8517008e171425a834d1476298401885330c020b72023c517201a08d40c380470a720dec195915b06ca0e6429f437b8a2e403411a8187008e14e404e803102ea14f41cc809306ca24ac5c6844d06f60494373453d8a2e403411a8187008e14e404e853d024a3bec19782b922b614fe18e8df28a7b145c1588cc48a73127424f837b1515011e28b8a63013a00c4806804706ca1d942268441065a0a0c3738df102b603dc074896b0e01011e2d7809d0062145c0ba8399063a216427c834b1be2011a299c5890dcd011e02380f101d22c2204ec1230a2e403411a8a6314c2331c5ed8c3b08d637c409183390a66177c202807b073200e43ca809d0b4216f2299c3970b8a12d47a8852f9f820c9211ac1750a2e40345318a6117b637c42978123046a089c227900506da0e6427c8870846b11ac0914227824637c409a8227065e0dac22984f90ff1089e71881230a2e37c409a913d046a14cc08f8f05059a36bc03d8227072e17142004227880a10c41cc8039064a13e4113874d220914ce1738e4b096a416c2ef4235826a03fc11a88cd048514be806851717b62dec3ae8215196914b61cb85c5147614b419283511f8114b61cb85c5096a2e52091c11102f6048c20283970f9114a6042847b88f605ca293c43f0eb239da292ccc50b4a332a291d00d0eb6189c65a8af302d62f6a28cc33f1985145e10181a48a1f048c1154129998a331c19d8cc2824704a4091450b8b46331a281cb151a860cfc6a944ff95b6312c19f8c4e89f70b746b4440586d210140884495892a03fa198c5f90662008c245923289c30b7400144d781ba1cc2262ceab1e2512a68ba81c10275129e195811088f308846a644779fee0442239c0931be5119e23381108847372c088422f8532203a102c0cb0e421c9436c86a7045e081440b41e784c6079a029c1350012004c029855882bf34a40af8c5a8573119c1b2401180220ae2127c011049d068e00881a281430044050441780221382205c011149d101e00890a68807004449343ff80221dda137c01104dd065e008819687d7004485e43e9802241e21ecc01120f50f5600888e08407004410143b18022250a1d3c011132d0e86008899c873f00444d2438f802220d21c0c01111bd0d8e008888c869f004449f43438022267a19ac011134d0ca600889a2861b00444d942ff8022266a17bc01110cd0bce00888e685cb004441c42dd802219ea16ac01113690a16008888e84ef004444a427180220b5212cc01112cd09461cc81dc849b469404a408188d6365203ac5bf010100168d2824d07320e5403a84fd000201d42f281dd012a01f40028a4d0a5e175a126c011073209343ef82030fd509361cc838f091a46940008ab484570da40884219817605ca105c6110c321fe4280870084033c7c08841ff86ea073e7b98110824715ac2e284048223044409189ca8223044403789ce8247073c0918389039e080410c822b104607fc43f820b024604446d88237810e023441d80970ab108ae0ff8219023621fa105c219039e076c3dc41238246046c105412384e2048c12d884104e2073c04589c905322c9c13842198416086408f89c88447193c789421984e2048c14e821905263a7210cc271024611d423982dc841722740ffc1cf03fe)) (q (ReplayFast.packedGroup 6 0x22dc18b898d02c2256c06681651af905860c388b713f20c5c4c6829f0fc227ac0c2859d23060584245885f0f760f041f181ce862f0614321818713f222dc18b895b22ea15dc1d4918313d50c5e0c28601030e27e445b82a30fc22c8a0b0c187030a058479f431585923bbc443844312c103ce0798b1e8623111c745420b826e1562010c02104150c3e1f082d482fb05f4380413f82c604fa08ec039023901c619c807086130ce419142f786720c7a088c36d02210bc61b2811085d70d9c08842d1862e044215dc3f102210ae61a98110855f0d5408842a7861e0442148c3570221095e1a5811084ab0d240884253868e0442122c537022108f618a8110846b0c4408842298a620442113c535022108561ae8110841f0d6c088420986c204420f6c3510221077e1ac811080d701ac08841db88c204420e5c32f0221069e1968110832f11ac08841878116061618688b713fe0614092885f04d208f4487418585ba27e445b89ff030a217c0c38411091e115483a9021131a3e844ad4187830a27e418687b5054e1eb44ad825b021a45143c9809311f1061618689f904d2077a091c123164105e62a4868102de21f20bbc0d9237905d6220913e82e30fec088416b87ea04420b0c93702c20596133890e82c3253c16e816b02ca27e4178816082d7235416e89f9129e05ac14f82931cce0bac4f9416b81aa09cc300898d058a12a412a4165929e256c0668d7d131905864ee89f9092211c40aa872d0de6437c1c4898c82ab0a4c35741538482064a0a2c3ab05d904ee250860b08a504c60bc813116da083c5cd413182f22e4a097c9cd086e04442448a6514ce0cec536401b86d20444097813100362bda098c33b06822bd2097c3690222338c57c833d19b904ae5c69035067604a46368bde824f0e4c8dc41239af60cfc6ba411d872a3752084c445023103ce0798bc1184605943138bf881e705ac0b08c5f0c4e310a072c3cf19c900f61f781108077060c01e403381e600ec01940c19e2e2b4405740b983b608a205bc46d0221015627e8434807b134c16b803d012a150c05f908d03e2103c2a280b70172132426787e90ac61234251849d094228ec1ec904f17a609c427d403d812a02e405b85430a8a00f424e848d23c2051201ec0bf09a6132426780950ac61fa405c80b70a86151416b803d03aa3c2c5e9805505ce128c7bc848d05ba2ab202ac11b04e21284533848c807b02542a28543087202fc046808709a6132426785630fd202e405b82d70982030408d87a701fe03940f88177110a00f402a82b1080207441688abd04e2009c32f811d1496189c0238aa281cb0054207905b093e37ca060c19705ce128c06b8a750fed02e605c813b012a133c26984c90aaa02fc3f480c1093a127c16e82b11449030626484d3012a15142a184c10dfa02dc90c848c817f02542a185450992130405f40b9812a1324260809307320f1c1578a2b1c1902de04a84c90982150c2a280b7017e024a05bc09501820b5c26981e3010e023407580b709a602542a1854501721fc4827848c81730304260809503c602e426784c909a623c411285430a8a0b5c0728015081e1234251849f20b5039621c808d03e20554442805501ca26dc15890c9093a3f02072c555157a0b44072849d05ba2892072c439091a3f045258aa7064a054c2768a9e818302542a18545099213042b080bf855e28ac24640b9812a02e42b085c518e502e604a80b9147637c205cc4d3012a2cc411285430a8a0b5c207840903e20c940ab908d148a28a45398a65140e13b40a940b783a607540ab8079848a2c3a03bc29105762ffc57c4069876e418461f4043892e0442020c29d05520bda014c17505d9006e66d833f19c50046101801100520c94204839903c6010400d86d70b7e46fc00e401b80360042020c447165900ae1b58110805300a4202801109de00ac0088a6314c20612015c0110b7e333a014c01100362cc4008401b8b8a333a008c02b003600dc5318a61008246fc0218187022201a4014917b04ae0fdc1fa81bd002101a600d8041237e010c0c38cc305da331c26f8af30212072c1bf8ccb02ea1f8c2839050805331ac0978af30086330c01482fd003646fc0c38111198e00dc0ee8b41007e01e4034837f0fc61bdc33e80b70112384c24b406998d62d0403c8af3007e04bc0218cc3003601048df8cc7150a0f0c03b806902e2260409384bf16ba0572034caf3007e31ac0218cc300520bf400d8041237e061c66380bf00d2285407280b904a632c203bcaf3198600a417e8cc70d161a3433e86f901821f0a021d1a50035010600d8041234a331c61d82ed15e6126c6614041a37e006e5bd801b17b60884113401b85da025402081c1199614ec015842b19860bf45ed84e903da009c0958187099a1d6c283878d0e661cd425e86f90f860c242f8837f0642006c5bd8209042a32c403b8cb4808300ac04a842b008604440c38041199d010e0f68c3b008617841768bdb09d200ac04a842b198601f419c81230f2a3f745bd868f0262155c4248cc7034e13ac113c32117b608543118cb4834f2f6c01386ff0d22088403483210c460392098c0270612275c37f869114f9048e015809500fa2ad43f583f707160fd40918cce8057177c11a81a705da04c411387eb156a07b404a8511038e2dec5ed85251996) (ReplayFast.packedGroup 6 0xa3c24591ab15260e5407d838704a6000420083bf014e02940f881e9035723240b7c595081500ce13e8007063e0a6c6fa839502a602540dd828f0c8a0004200833109fa0b74019415389f2249207dc38705720abc6fa815315ae05e42e880fb072a10040b4c59d05b903ee1c382af02a60ae46fa8ad702f2174407d81b703561b040d68169063e0b720b4c4ad158205a45ea40fb86c20e1c15c82af1bea054c56b81790ba22804159825305ce05bc0ba861901f50d866fa838705720abc0a98ad702f217441ca836108010ea605383950801054e09a8153036606c41d48d9900a607c21d4c3a902a60e1c0f682af04a606c40d481b50366000409a80930802127c1df848b051e001c01c82e70f4e03fc07d85e90c320d521d4c153036a06cc000817502df024c20041539bea0e1c15782b9212601dc09a825303da0e740b78beb02a61864067845282df37d41c382af05721d6c0b7821b156d05be6fa8387055e0ae40b7875b04362dfa0a9d09302a601da1ceca6b145205bc50243939b3239e21c3c383241a13f4081c03902050e0e049803905ed0dfe0d3874c857b0af4050437b99d60f7c1f389da86cf128c1b3437585760282165c2cb000d0db6319825508a50b16162800686d30db457881a106d10db61018af086d32c0c1b48ac486d71bf4003436984362ae21b3c49d05cd0d962b780930ad90d861d182dc86bb001c1aacb6f003f0d5400f435b87a60f9c4a6435987a60f9c4274357848a0aec0664123824608aa1aac81d04fa09ec63f43539a6a34c42d18d36867b0cf400343518082001a184c46708be0c221a6c3d3066d0d2e7b0802a86931494176434788ce129c11743418712001a19ec2c715250cee0bf80068673129c19b41a7834e0442091c3e502450cde14c8328865f10e4246844b093a03fc173432d89621754050432b887e113c1784323832e0bc218fc29b04fa449c003431787320252186c27d000d0ade003825985260142087cc4711f5027601880d500d9006626184bf003100d615b85d70141007e1458006801b09140504007801a001c03088d6800f235c12c800d006a09b404e89511312001c15f86051112260c251801f015e037435e83d1094e25f204ec989021e0274050410f801a116c12c826d07ce09fc34480af01923e6a01ac259001a09b401a82e3021e24d41e0869e821f003412c826d006a0b8c37686a70796047c234808b0cee0284087830b1d1e188425a813107be0f94100897712a2220201ac00d04b209b408f84690116038c14d84030c0a0c5c1868cb70dda1a9c1e5810f083e3a3c1898621222a2c0c0ab803500d90c5e045800d04b209b408f893507820c3434f8cb6861b00347cd8951131d043e006898512a2220a057c45b04da3c4c26287250e5a0a6c35386a11e2e02bc06387c4803f09b41f192390f56131439680c705361a8400f811880df00c442384a7223201b41dc84870e85001e49d8259000e00340378263021e022c33b811f1e660c34445870d12fd001e003888904b2047c0374007800e01bc12c4007814200340038258861b05c4211430b9bea107a180c16b08450bf630684a117dd05861ba8160846f00d481e820f1e563a3430b887282cb0134038400d905a0034092898881a70fe4050400d81a60174006820302c9003602e800d02cb024c2cc8974801b050c20b800d0a2104f63a1845300e2095a069c82d027a12940b28258819f033c06981f0844b0284122802c82cb01bc49d413d88de2092096c5930141032e19f802a815715a40504091882e0042037c06f02360242037c06f1f3608944c4825b0e2e028409e800a8123262441680cb040a0272037c0ab023620b44c480cb00de2624048898e8207024c01740ab815626240738888820301bc05040e78546039c03780a11d3a11d43b840e7844a09c469e88a304b63452055c25b131202ac4c184551fbe2222055c98313121154733827f054a0284722898e81330004050405f88660b8c2148762801b0034667402d8576129c17840078546098c17186e91b9e481404c80970db204b437686a70dd61c14404919b0206040423e84750f4a3b9c0b2802d1d9a039c22b805f0156001c0498236800f0e1c1c184e705fa001a016c093046e0f7c1c3838309ce0bf4016867d0dee1f741854237811625da0c3c4a7077905968a7897d131e25d401e8f1a8197116c13180a107ce40046c6827f151a088c391872d05360a7438286a1131e032c05c8889074625f40b28975011e022473e855882cb12448bf40cb81960284131868907ce088c14e900110ca02841f38223053a0a6c06582630d121e6411b40cd832e129c08840a182ca0284180895b019a0c344c68f07058603a40518a9303d207c20b2c18702ca1382186c30d062e217c0c389ff052618f41508e7b121d0c5e08d80cc8603061c186816513f203344ff82050236217a102c2a50bfa096c22d8091123a08147f94187819a0b4c0b289f9030e0f444f583a30199061e066811b10be061c44b809702ca27e4789872d0d4202bc4874187830e263418680cd0236217c4ad816503ce27e2123c2630196018433a422f8222431c175418782ca27e4066811b10be116c1868bed1c6a05fc72a8eb9038e256c065822f05320c040c98c271a3d061612390f482cb047c066c0cd0619058625383b8819b)))) (q (q (q (ReplayFast.packedGroup 6 0x44c20d8b64805301cc0ac88c9008200a40034073853604d400f80331bea00ec023829b04de016e1b78022808f1c545e3403389f213cc01a401f801612d400f4029871205ba00fc0fb070e002c0b880a10572094c15781ed1bea016c014803300e605e40d981b1035205e40c8849d09a208e400f82410116011c7c3811901b7068c403830e80e700cc0da817880670284258809503822b5a014c05b01f60e1c0058171014200f40b5849d057237d4014803b096202547c2817f011620446df4029870e07b4005811f00b603ec0148171014200f40b5849d0572094c01981b1035206d406d8315051601cc11c8453049606aa06dc08b01d500ce1c3800b02e2028407d82b90066064406d82b681d7001c436810504de0c0c48140db805203ec1c3800b02e2028415c803303da03a4043805b02d6094c06d84fd05f1036e01c849d10f6036c0c980470c2a0b0410340db81b607ac1a94033870e002c08f803d078215dc0dc81af00661e0c6ce879c80670e1c12981ed001612740b5803d00b6186c0b88515123e03ac0458515123e36fc265811d0d0a00cc003411d81760a2c1ae405b824e0e1c005840f088a03ec0b880a10572094c1578df5023e04740ee84b1012a07c40e381c100b5047624484090886111407d8387001605c405082b904a60abc0f681370072021c08e8199098e1b940db81bb03f60a3c4b8826e826f122422190d9036206a40da81fb051e09ba093c0fb09120e1c005817101420ae41578df5073a049c0d881a9036a07ec14787f5061a0642093c3871bea0abc15c817881f70e1c005816b02e212740f6852e813f1024192407380ae092470040479e1242ea019c1f906a900a6092800a8043033c81b40198aea011a005c00b033e054c1c382af0572002c00c81bf0386071c0bf800701f60cb4010814100e500860198df502a60e548868039070e0ae40058019038e0cb40e1817f0302060c09b80fb04a607b424480290aea008404f4029890a122401480eb066500a62428489065a001c464804119a6028415d8701015218647134019872a00cc005817f030204dc07d8387055e00e46ea80290802021400c81c1038a16e42c886e50ab209bc8998a9d091900660058153072a00a42008033070e03ec0bf8039024e001c15c82af065a0b7c6fa815300660e5401c8dd509fa075c10680190e0100a60a98033070e03ec005817f0072049c00382b9057602840ad82590051056e1c3849f00660e54005817f007237540c08137055e07041be859d0dca44cc24641538332002a019c00b03320e1c15c8df5054e054c20080a103da03ec005818102fe08f41688033000e04dc129819f02b6070c05380a519a609bc02082fd1191056e1c382b91bea07b407d800b030205fc11e82d1054e00cc0cf832d026e1024129842102b60b9c308857482b737d41c382af057207b407d800b030205fc11e82d1054e00cc09b81530802094c1df848b0842067c19684d90c4203fa0a9c387054e0b4411e800b01f60ae412982af03da37d415d818102fe00cc0c1813702a606fc159816882a7054c000819f065a060c09b831309b6056c3fc851e82b702142048181026e06f42ac88a3065d054e000819f065a05fc003815b02a60b7e0de814184b205020adc183026e06fc0ad84db0567180c28f4153890a00042048181030604dc2ac81d702b6136c7188047819e0b9a019c137038a071c1be8559006616e42c88a4d04de2a740ad87ca8067001c200859d04b21382005c00b1bea0e5416f8033070e011c11e815303720aca16fc00105bd054e20080e90b2e166c2ce84db05ba34f400f85e710f5011e6fa839500160bd4019838705720abc1988001036a06e4200859d02a60b74023435181d61814555404798b2011c6b68b5b163610b460c4153872a054a198c32501290bd61d987b705bf16c404a400b80660e5407d83c1060a002c0008331012e0ea417a80b10d321a74382872705be23dc43589071ba2124c79a42f5872a002c000840106620ea41c382af03da102407482e70842033c17a861501fd0cc6074838704a60e54005800108020efc2458175137a430424f81ed06620474168835109b22c221a8c2e70ff215d2198c38704a60e54005800108020efc1b880fb07820c1411e890b11f61c1c16f42399ad635bc2d18d6c82d30c4c26d400b9bea025427c803b072a21c40058364806737d41ca803302d200ec04a84f910e2000a0b4c0fb053605a40198395070e094c0f680010802000c03984e109120e241d180070082232450e82e682d300cc6fa8395047200042008169000508e61ca82b2806737d41ca823900660ace0a98094806708e40198df5072a0e1c15c82af000206ec0da84010b3a0b74023cbd715de32a459f8c37004e00fc023423980660acc07483950002100414d87f500720d8407d838704a6430401c849f072a0abc0f683c105ce033c22980ff066208f41a88097014a02c4587869d04721c9c46482df07aa0a8c4354351893e0a6c0ec83bf0482122c464802306a10cc61c38253055e07b408e833110f50d8600083a9122d0cc624f82e7019e114c30a9036856737d41ca803b012a13e44388bd704362dd2019c033053609f400391ab138a2a4c6fa8395070e07b418f828f09121914159809503aa07448948039110a02ec5b242b38536) (ReplayFast.packedGroup 6 0xbdc01784fd0841015e08f80330042015c0cc81d880af01646fa801f007200cc02b849d08d203cc55e84b700b60494036805f00e2057c551806480e305b40b18a4b1886019630c874280bf307451b8bc102ce1d0c30c8bf880b7083c81e861710e601c202cc90300420a6c02b8001014221b4404809b22b9015e01980210002028400f83e507be0f4c0c381250076076414d811f00ae001c16482c100b2016c434880b120a3b9c464405b89c60b8c374805b0ffa2154754881a80b7024c4a488a11dce275202cc36307020e9c1c7839f069e0a9c4d884570741015e05083d306520f4c481885300c209b417186e91b9e39fc04588ad009b18f402f403b83320082019c033004206cc00f8001014200ec1f28187024a015a019c04d0066001c01081b3003e0004050803b07ca061c0d8803900b2016c02b815701420f9409a849d00ca095404380250eb2103c582406587ca0f4c1ef90ab08ce007c088844f02320ca404988771089016e0198007004206cc00f8001014200ec1f2818707a60f7c27c84f3046a352c14983a680b342ac05083e5003e016402b805b08ce13cc088405b803e015c05083e50612044400f89350c3a024c8b5405781260ac2026c033000e00840d9801f0002028401d83e5030e06c401c8159009a42ac02b404d809a034408c404d81420f9c1e98125068622a41ad8f8d1ecd00ce010801f0002028401d83e5035206c409a8039009a144c28e851b006642ac0ef828f019e247a026c021036206a4145801f0002028401d83e5026a00e40268065006613cc02d406587ca04d40e5805903d21e22026c28b2156077c12b908701aa092c48f828e807700840d481b100720004050801f034a00ec7de804d02ca02dc107825700f2001c4e2828b051e12240329087013a388a032cfbd026a033c718403b804206940d481b10002028400f803b000e01e42798513076a007c0108001014206c40d481a50076001c03c8291026a015c17d806480f3352c6b0827d1942327c2d18ca280cb024c00f8021000200e40d881a90076001c0328dd5003e12dc6fa842100e71884098406585ba25a40014057832e01ca01dc0930042007c55e803b036204d401c80571baa076c039805a80af007c55e803b09e600cc09a81cb00b205dc0f8403b80ca018c081838309fa439c4094033832e0442010c039003e01e401080331bea020401d822d0052188404984211ba900ee00f8079006a00cc6fa803b00ae021418e82510519021600f8df5007601e40108057068a021401987f90c3209442ed843c810b021400f80bb0066020409e40859bea01e40108057068a02ec04280f50325015e00f8079006a02ec01980811bea00ec09a804d00ae132c0ac80a9227a067c18b856d0bb608640f84057803e00cc04080bb1bea00ec09a87f901b2013426d815d081a114c02b80eb0eb103662278441027902ee00f803300f200d40108df500762b5c09a83250dae14740b440a99bea103c204852b066102166fa807900420d1456b907d003e00d40198399064a067c01781d103b6095c11f4057803e00cc6ea802f03b637d401d813509b6103403c844b089e114402b8d07013a044203cc0930072007c0198081004237d401d8bc31baa00bc2048229048a01e409a87f909b617cc04286270f6629e412e4085826a37d452f836d010e149a03cc039003e00cc6ea8bc3004237d41db861d2419014e30e8e8e8053176c15e4021803e00a401081d100a6067c01a40539bea00ec00f803300422e7c0498e9f020608a40b440419bea037a010c029003e00cc6fa803b0042128c16982c700a6102408d80930206045c0e981870082153c7c240218042014e00f80330072024c6ea40218052007c0198df50076021c01080530126040c5e181db006a2d240cf81d3211a02a479982e680a70084014801f006637d401d809302062f0c12b8035033e074c07880e9209e2c22010c4090052007c0198df50076024c08181db10f6014c03c803503ba025412a80cf0042070c1de90d1010a090c32f824e80f3007c07480211692228c7dc40538126007c019810310f6076c2048df50076014c17383671e5601e404a856d0b7e0dfc0704079812605fc0e181871f0a196c88e4053803e024c43d82e70c423caa020c36710f617947c24029803e00cc0208039005206f4029908d1bea00ec0de8317012a15b401c802f04ae0cc40ed8409026a07c443d823b0eba03843a680bb0276011413840539bea007c01c8029037a0cc40198317005e076c01d808710f6014c039c513034d014e204813509b6014c3a685e302ae271c6834053826a07c40ae80d900f100a6049801f006621ec6ea84090206076c0148df50076014c3a683ac80a7147428d8513034e00d4855819f212e1622020c135003e00cc6fa803b00e6046c02080530126136c2898039020601b46ea81db034d01ce6fa80870946007c019803b039206f404a8317013e040c0c380731f0903ae0c08316808304d40438093007221ec2ac85e7050100a601484a3053604d400f80331bea00ec043805301260104003807301d6136c0ae840d1b5e3e12075c29b0a36056433588c9053a0aac17940738126128c09a848910f600e4081910d0bca035c0ed8e3109b501066fa80930946007c019803b02fe008c04a833103aa21ec2b684890c8a)) (q (ReplayFast.packedGroup 6 0x1c9c003829502923c4c1724007822e023c0448006809f0094069805b05ce001400e801b198a03dc025cb7d042232e2018c05b004a0014044801d0236023c00d9119041615640998b8c804b016c012803107ca050c0c7403180b60094018804b234a063a025c05b003a009401a804b038e05841a6814480970094126803180b600740128145006203941e9833900e900c6012805b003a006c01a8145038e058419b83d32346063a012c01d00b60e6400d8025009e0c8c02d801d0732012c0d1813d07ca07dc094402580b600741cc801b0062012c03e8169004a103c05283e51d1a29a41af90d4814b0e6400e805b06460e6400e805b0656103c025844706be02f2025c05b003a0e640ae804b18e604ac515892b171a40d42d38075094e014c32c8e1880eb007402d83228097016c00e8399003600c41c8817904be04bc706401d8126012c00e91bf0406189c18d404b817e024c03a84ef02ba05a40ac804b0136080c53c80fb14ee06a2025c01d00b6012a03ac01d0c4e01d427780a502d6024a052c07509de3d8c32081b480eb13bc07080ab01520294078807514fe004405c80bb02fd0166136806106d10076049820300b2036400e809300b603ec0a5830081f7016c6678ceb07ce052202cc0d900b2024c0cc80fb237e24aa07dc05901b203ec09c809281f71274250809a80b3024c06c801d00b6022407d817100b20d2206cc01d00b6026405d80a5012600141cd8377237e03f205dc09900b602fc05d80d9012605bc49e40bf8132403403a401d8126050405f801d0c3a137200ed1bf0039050605f809880eb01d405540bf812606ec1f283d300b602fc0cc807d040605040088349196a273428681c50a9a2f6c0c582170641050602d8141038e058419b414180b607fc19b40bf817e080c07dd1bf012902fe10184ef02d2057407d814107220e641f2805b011e0dac0b980bf0872097c0d289cd08820baa0ddc05b0126080c5348a6703762e34072813309ea05640ae81a88377024c0dd819989de06620ddc09300b6080c8df818e80b7016c04940538b422642003c053000d05ee2d0817a836f16841d941b58b420d92073c27901cd06ce2d084ba814307bc05041b186ae02820d7c5a1080100b601680a0835b135c00341ab8952001a0a4c279029106a6428800681fb09e407e4005800a028200ec01d0141011600380450141069661e80068317062c003407580ea02820d1c5a107e5067674d8006833316845e6418d8b4210f20c4c6530141061e2d0831083031e8c003417f9796001a0bcc5a1161505de415800682e70a3c003417184f22c320b7c279031905b62d081e282d7168455d41698b4210ba0b3c731000d05963f3800682c72a4c003415f8c8e001a0aec5a1150d056e13c83fe82b3168452c415784f21ada0a9c5a107d50536050814d000d020e0418006829f37fc00341418b4227ea09fc279142504f62d0819c8277391405041398b42244a09bc5a11f9904d60508781000d049e2d0911e823b16841c640238046001a08acda50141044e783800681ff3a1c00340fb86de001a079c643000d03c62af80a081d716bc05040e18b5a028206cc587014103462d0859e8177176405040a98b860282052c5bf014102760f480068137168416e40918582001a042c2c7000d0206161800680f309e4138407189423bb2032c45300bf089c3fc405b80b60e5c10185112346024402dd22104060e5c1c583c7156a1fac79281730635016613c841680af338457f833f19e1014e1638fad0ab1012e3158627096d011e5dc8cf0807709e47cd82768067024c00bc0010072005c010c02f05ee13f474740178002127400b8039003e119c0108125023e12dc88c8033022208bc204905b0c2e389a019c1cb20b5008600b801f094e000423384b7014a00e4092806d02220d1c029800180420004050803307be0f9c04989da8067008400b81b7006600ec0258e970c8203a402381030451012e00f8021002e06b40db80330712001c00080a1034a01e201dc0330042005c0d681b70002028400f84f909e601e41a040338042000416e8021002e06b40db8033003e37d46118d4f18be36046b48ca51b121b44341813f029e35ec6968623043a360a00bc01f00ae005c02d803b1bea0b9c07b8130802f00ec02b803900420004050801f020e012c00b83e507a60f9c0c3834311fe046c08c835905360b4c03389e8802f00e401d8017023601b200bc01f004200e402b803b0002012c0098015002e1fcc003855905a6016416e82591a9d01660108df5003e000401980570072004c00b855905a607f416e8a308097012c068806c8077015c01980390042000402c805b0076076402f82c705a6001c251801f022a01942798081010e024c08186e504aa45ac309845280cb04e416e8d1080bf0b9c0748093218e033c81b862321cd016e02b80210002028400f83e507be0f4c1f381870126274202cc021034a015c01980210002028400f8df50512016402d83d30931016e0108033003e0004050803900b60e1c02b81210332024c0ec8dd503b6044422782dd05a60b9c45180fe80b70e1c0108033003e016401c84c10986131c27e82350332021c0ec86e5032e0444227844d088e072c121836d1f0a062414381f280b300e400f805880af00e400f805700b30ef40c391e50876) (ReplayFast.packedGroup 6 0x96c05580a8802f001c0078013021a0a9400a8223023600e2003c007002e047c00a4017824a022c00780170116003c7738030802f0a8c794803a801f003c00b8039024a0354020827300a603ac0128ed91d9e13c40b340eb84e6181416281ab2275014e09280070526014c054c11b0029014e082829f01510006029800081cf05ec00040e582420002002c00506f60002070c005036e0002017c005005d037e00281b3000103760008005035d036600282b50001034e091800081a3400400040cd83220002065c4490001031600080050319030e0c38000818300143b440bf84fe000205ec00502da000205dc231000102e642180008167001430d40af800200140a94083800a020a056ceb7000102ae38b800081531dc400040a588320002051c3a5000102860028137000101fe002807e813b00040028126813700148864099823a0002049c001000a4172047cfe10001022620e8000810315e4000407b8aae000203bc5a3000101d60028e0b0001013e1eb800080930f6c000404787be0002022c0d10001010600287da807700144264039800a212a016c5ab0001009604d8000802f00144a54015800a2292007c005001e004c452811f13b602bc47d400f800a038c08382e70116003c4ef4013800200141ef83e7002604944ed40138002001400980150116004a00ac2b507460b9a009c001000a0f9c1ef89db000a00041ef82ff000200141ef89df0002001409283df10960004002811f07be2294000800507be003e41888fa800f00144ed4001800e001400082fe800f001c0078013000212441ee827701921054028400f800a001c0098001004a0bfc02883dd00c21d841d880050026000417f83dd001e0b347828017012e2fec13540138002028414b400b90420142000c001000e038c05080e905ce00b406f800b032608cc00b400b800a02840008013000e0a4c14c802d01be42b4005920d09fa0c4c07182e7011a03a40d6813103ea043c00a806d00b1004e000800704d2026466788a31969000600380e301420b9c00280070076116c2a584ab0e4a1a9c00089d708ba23ea000c00700760f740578909000a001c01d83dd015e0004080845b0a9612ac39686f301d22444134892921be02040898163014602740f84001807600e400980008077040400380a113e2115c01c895713fa001405089db000e242c0308831116636bc78289e7012e0f2405980c117ea1a5a01cc007014200e44f88457020227f41528247121500e6002800708b6152c25587250d4e04046e682052451004e00280071192252c1ee80ae801b11045058aa101962ac2004c40f03e1001e01c803b1df603a401c80010012004c0248559059a03a40098009000200e40248559002a00ec423800d032e064c0be8df50f16001c3198189030a2dda01cc001023600e402083e324721cb43508ed310250106002884b05ca00e40d8804f0e5a1bcc39187050e4203bc00681970082000424888531026011401583271d26025c76f8f05103d01161828db6808300ec000813b10c100e601d80a110b5005e00286050946037435e8119215a483403d803909721e5400b403b82360002018c00513bd00060238089000a00c40008075114a11c439686f3246a21b2018c0050202000403a803b05322294238872d0de601dc06d8879242e21b2000c075020200c414982990082000402290ae8083001437887b51d0211c44ef400180ea00c4080809301b61f8400086fb12a500060028299008227dc4ef89ef01860002020c0051f860ab2018c10100ea00c402089f71b261cb43799235122101061708074806300148578031060a040403a80e905c2277c23887210e46373c38280411b1e257423e8d96808322bc06a827302cd00c603a829f0fc2023c85780e70062181c0f280408063001408089ef13be2574018849108b23cea047c00500ea04042a586dd02aa099c4884089808e022403a808f01270a4c14c8076811f09cc05080750132294448540898202028403a88b313fa02844ab80a10f26242a03ac0a100ea0a5a022cdf5008900c62378375006101d603a827680ef0534363804480eb01d408082d480eb026402d83dd08e2043439686a107620144769859904e6003402e801d00ed016e00282fe804b001424882fe80030004012404f800a0b6a023c0a105cd0006050812d000100c606a84a7093e003401280cd0c0a09cc6d186bd150500860028039004100b6231830a80230a640084025832e089200ec46f01aa09cc5ec8274800f211c03681cb05e100160498203004a001400e805b000e034c018802d008e279c1e6829710b6006c02e804f012e02b434d86a704020f2c4f8404f804a001400e805b000e034c018802d008e279c1e6832b00360174069829710b6080417389f102320a6c062404780b60094002801d00360454047804f008e3a340758ec8809f016c012804e8063016c012800707c600c4027c12d03fd00c600383e307a200b402d8025000a007400d805d0652214c13482bf04022782016c05b004a001400e801b000e046c07c8031005a013c1e883191155013e02d8025000a007400d8031000e034c07c802d08ca03dc4a2829680630094002800700b6007407480d302520f8c1e68149026a279a003c04f0236013c01280d30062016c002801d0036017466280b50d3a))) (q (q (ReplayFast.packedGroup 6 0x46015800d010e023400480c5000600f406b80a7074636bc00c811b02320a6c00880070002166442d895713fa098c026400d800e0004004802b007a02f403d800d19ed00261018008801b0bb40128295002d0026003800100560034001803d094e127c00e80b701d2033c005805d00d600e42cc80091216114c038860513fa1e4c4ab401d805600f400682e68023017401f400d800600ac01e8203007e001c000805d020e00ac01e83a31b5e046c00c859910b627f40ab80671215000e013801100060034101801d0031009e00380c5001a00ac10a8209007a129c05383a3004a29dc39f80a1004e33dc01b807b010e017c2ba4011801a00ac01e8030801b000401582090022021c046803b00560854290803d094e127c02188b30fda00b40ba89bd0019010e003802b042a1484253849f0922023c4d585990e4e1d44044848706f201140748042808b00ac01e82e68087033c032402d800e0004015803d078215dc016874f0eaa1ae474084710b3a27f2006c05f001900ee0008007005600f41e08097016226ac34b88b31b9e46cc0e68229044e06044ab4039800e1664459403380963312015c033005637b40038047198a33945be807b1bea023410f8ce9028e1e2c00d4033a01a00ae0038047005630145cd8221026200146a6402b800e011c098802b043a086c0028baa8057001c023813116da087c0028c20803b0a4c000401982ee029c2458113010a0e4c19e40018002046c00e4001800e000414b82e500320142000c0010085007601d808b052e00e413b802b076200cc173846f04e6035424a801c8067001c01d808b052e00e413b802b07620b3c024860105ce09cc48080d5027e00cc098404381160b5201cc0390076022c14b4039807202f41a0803b80020b5201cc0390002053c16a4039800e129401284710e461c140248039060a0e1405783408073129401290ad007209ac1a080af0406226a01cc007215a129401286010bde001430e861f007212041354039894a00e417382cb010603fc178807f01c2042201cc007069601742cc402f8cc202ca015c00705523e5c23840018002046c0928013008a000401581250026192c06a860504e6009476c8ecf005e00cc750402f844e10d2015c00100720354139802b215e0784457802e8057001c000803b060e049406f80130c9600ac1c18039024a037c69f82731a4e08445d340398c960004092801301be046c01c807902b600946b4403b824a00e419a80ad02360a12000c00105c900e60008039024a0b9201cc64b0026009401c803b0086011614b8277021a0ec2021c0d5012209cc0ce8ecf1db2057c2f682e880770b9c01cc00102360b92019c0df08ee0372015c0bd015e00946bf400180a2001c000801980c21662000c001052d002e088801f0055000600c80e3108e000401e800b000d0006003803b017a11a4023864b096e000402182270c2e02840498545039e014c1948081154d000604e80bd00720004019404388d200ec02280bd00860062022c441013e0bc201dc00708d20064023803b096a011402a8aa500ae014402086030c0a186484384d480af001c02382031ae5015602280190076192c00380af023e09dc25a8469008e127402880550082113430186050c320bc41d880db210e00cc6fa8265068a06e46914055800e017402380e308862a8c037807723b60ca2022c007007612d400c804701c6185c30e8237164a09ac02280af00a62aa454f8413143d014e23480410031011600380471751010e178844d008100ee08f8277000e006449a803d00ba011c1948081104e1a5c81d4019800e00640318047210211a400c8063096e010c00f803a808702f40578b288077001c58e8307215a09aa014c02b19ae00146b14019800e00a401e800b80320324023832906e6020405d88270e221c3c351847f0ed61934214800a8053001c0238abd00c2014200cc11f04ed001e003805a801f2cac569821d162d003600c8452800b188c31086250052001402a800c800b001405e84f7012601d401982ee800b18843118005005200ec2578625222e026c101800f01a60494045804500860332022c0e90ae201141a881928087032c10d8c29185e01dc616403b81d2188c3108625215a17d4101801f0206004c0d380e5155e1d5a014c621000a00a430a8625203a03dc101803a80531e2c5208a910436288a007c03f01a5001600280bd0c42188c27b80930052007c27b82ef00e9001631080430636003c00f8004801f18840078005926a0012007c6250c42188c021832d05ae003c0298057008a022c06e4057811a03a430a86250c42188c53b809500fa0cb424f83af15561d0c07a8e8d007a0062029d0ad0ae1003e00d800d065a015c015800f094e022c0614043a2de37d431086230f16189420f920301d2015c31186250056113c0e58242807f037c007402797d6010c04a818306762d1467b84e9199e2bfc013803f00da30fc1db8d870d761b0c034815119f214140e2805280db010c0c1833b199e144c0de805399b209ec65982e9043a33ea021cccf017a065467b4041824a127401dc743011a01b201cc4f90132024c0e740318746009200bc60102c9005665c82d91989003e06e801f094e010a003c007001e005c018803b0072079c13180d108b603cc05f8015053205da01dc007001e) (ReplayFast.packedGroup 4 0x2e4007869701de001c213800b01d9001600d8025000a00a2007c00d00061a8c3548dcf0d3a007405c834113dd0016000801300c22af425a8039000a005c00740298002000c481886d004e022c48840258002049400187ff10a6009c04588608037047c00040178002119c00b8df51cd600a200bcdf50002005c31384b50455005e6f680010026342c0008ded1bea004c68284b50036187410990dc802b022c000c00d0002068400a800301ba03640398017180a308410f8b6c802f005c23c8b9a802f087410d8baa802b000c06e80d9001a00040d090f717590006000800301b2003406e8ceb004a299c6628a69033e0a0c637865b063e3342000c00301b2003406e8a6919d6299c0128087002a030424680e70cb600d43138000802b299c6628a69033631bc18f8cd1005e00d43138032801b005c05e800d05d9000600a8000807301640004007a2e6001a01bc831000100c60338000805b029400040278146000200ece7f000100661838006802f01ec0034011809e001a006c2990001002e134800080130a840004003800600ac01e84a70782002400680110016009401f805d007202d434b8dcf0002065c01584a707820d042ce829f020a374404b810b02ea031c038400b800e000417380b7001601742038599197e242c1308ed912ad)) (q (ReplayFast.packedGroup 2 0x8400080630006049400890ad108e2af425a8b1d0032001400188b1011627dc01b8908800b047c001c00101be00aa000c001023e000404580071176001c0008003115600940168879000a119c006860510da00c414d8009004612240204007804a000c00a800713de00dc0144007804a0324002805d004e) (ReplayFast.packedGroup 1 0xd000a000c092802b003e000425a800710ae006442391371025001e001802b003e1d9a002c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27466 : (runProg 6 (evenMask 217) (s27466,get4 s27466 0) p27466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h62 h64 h70 h78 h80 h84 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4936,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1311 26),Z5972,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2099 u72 72),(R Z7452 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u65 Z232 65),Z5260,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1477,Z6540,Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R Z7588 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3321⟩,⟨⟨(R u45 Z631 45),(R Z5399 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6838 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7696 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩,⟨⟨(R u87 Z1071 87),Z5739,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1955,(R (R Z7234 u24 24) u74 74),Z1955,Z1955⟩,⟨(R Z2813 u23 23),(R Z7841 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5001,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1327 26),(R Z6212 u74 74),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R Z2204 u74 74) u110 110),Z7477,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u87 Z342 87),Z5285,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1576,(R Z6650 u64 64),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7619,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3399⟩,⟨⟨(R u80 Z809 80),Z5489,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1780,(R Z6873 u64 64),Z1780,Z1780⟩,⟨Z2628,(R (R Z7740 u64 64) u94 94),Z2628,Z2628⟩,Z3758⟩,⟨⟨(R u70 Z1133 70),Z5770,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2017,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2017,Z2017⟩,Z2840,(R (R (R Z4308 u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5027 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1394,(R Z6346 u64 64),Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R Z7522 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u26 Z469 26),(R Z5353 u84 84),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u87 Z1609 87),Z6780,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2507 113),(R (R Z7652 u24 24) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩,⟨⟨Z906,Z5667,Z906,Z906⟩,⟨Z1856,(R (R Z7109 u24 24) u94 94),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z7777 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3813⟩,⟨⟨(R u87 Z1187 87),Z5801,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,Z7405,Z2049,Z2049⟩,Z2878,(R (R Z4548 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5056 u62 62) u126 126),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1418,(R (R Z6458 u24 24) u94 94),Z1418,Z1418⟩,⟨(R u107 Z2270 107),Z7557,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3252⟩,⟨⟨Z559,(R Z5377 u84 84),Z559,Z559⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6802,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7672 u24 24) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨Z992,Z5711,Z992,Z992⟩,⟨Z1882,(R Z7169 u64 64),Z1882,Z1882⟩,⟨Z2764,Z7803,Z2764,Z2764⟩,Z3875⟩,⟨⟨Z1242,(R (R Z5841 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2066,(R Z7428 u24 24),Z2066,Z2066⟩,Z2916,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4944 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1315 26),Z6012,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7457 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5266 u62 62) u126 126),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1510,(R Z6572 u94 94),Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z7593,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5406 u62 62) u84 84) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,Z6844,Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R (R Z7704 u64 64) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩,⟨⟨(R u87 Z1083 87),(R (R Z5745 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1969 u6 6),(R Z7240 u74 74),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2818,Z4208⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5007,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1371,(R Z6302 u24 24),Z1371,Z1371⟩,⟨(R u43 Z2213 43),(R Z7482 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z348 u72 72),Z5293,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1584,Z6666,Z1584,Z1584⟩,⟨(R Z2457 u16 16),(R Z7626 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3436⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z5504 u62 62) u126 126),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u43 Z1789 43),(R Z6880 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,Z7754,Z2651,Z2651⟩,Z3762⟩,⟨⟨(R u87 Z1175 87),(R (R Z5777 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2022,(R Z7279 u74 74),Z2022,Z2022⟩,Z2852,Z4476⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1400,Z6364,Z1400,Z1400⟩,⟨(R u107 Z2236 107),(R Z7531 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1613 87),Z6785,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2511 113),(R (R Z7656 u24 24) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩,⟨⟨(R Z934 u90 90),Z5680,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1866,Z7129,Z1866,Z1866⟩,⟨(R u113 Z2718 113),(R Z7783 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3820⟩,⟨⟨(R u87 Z1191 87),(R (R Z5809 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2053 8),(R Z7410 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2882,Z4572⟩⟩,⟨⟨⟨Z165,(R Z5201 u84 84),Z165,Z165⟩,⟨(R u26 Z1425 26),(R Z6472 u24 24),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7568 u24 24),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3262⟩,⟨⟨(R Z587 u16 16),(R Z5382 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u80 Z1657 80),(R Z6809 u94 94),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2529 49),(R Z7676 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩,⟨⟨Z999,Z5716,Z999,Z999⟩,⟨Z1886,(R (R Z7193 u74 74) u94 94),Z1886,Z1886⟩,⟨Z2776,(R Z7807 u64 64),Z2776,Z2776⟩,Z3883⟩,⟨⟨Z1292,Z5846,Z1292,Z1292⟩,⟨Z2076,(R Z7432 u24 24),Z2076,Z2076⟩,(R u113 Z2934 113),(R (R Z4688 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4948 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1319 26),(R Z6176 u74 74),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2155,Z7462,Z2155,Z2155⟩,(R u124 Z3079 124)⟩,⟨⟨(R u70 Z292 70),Z5272,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R (R Z1517 u77 77) u94 94),(R (R Z6598 u64 64) u94 94),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2331 45),(R Z7599 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩,⟨⟨Z750,(R (R (R Z5417 u62 62) u84 84) u126 126),Z750,Z750⟩,⟨Z1769,(R Z6851 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2604 113),(R Z7722 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩,⟨⟨Z1102,Z5754,Z1102,Z1102⟩,⟨(R u70 Z1979 70),(R Z7249 u74 74),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u87 Z2822 87),Z4236⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5012,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1384,Z6312,Z1384,Z1384⟩,⟨(R u43 Z2223 43),(R Z7488 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3101 124)⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),(R (R Z5301 u62 62) u126 126),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24)⟩,⟨Z1599,(R Z6686 u64 64),Z1599,Z1599⟩,⟨(R u80 Z2479 80),(R (R Z7634 u24 24) u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5655,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),Z7078,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2662 124),(R Z7762 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3767⟩,⟨⟨(R u87 Z1179 87),Z5782,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2029,(R (R Z7289 u64 64) u74 74),Z2029,Z2029⟩,Z2869,(R (R Z4506 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5038,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,(R Z6402 u24 24),Z1409,Z1409⟩,⟨(R u107 Z2240 107),(R Z7535 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z545 107),(R Z5366 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1617,Z6790,Z1617,Z1617⟩,⟨(R u113 Z2516 113),(R Z7661 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3521⟩,⟨⟨(R Z959 u23 23),Z5692,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1874,(R Z7139 u94 94),Z1874,Z1874⟩,⟨(R u113 Z2726 113),(R Z7787 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3829⟩,⟨⟨(R u87 Z1196 87),Z5818,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u8 Z2058 8),Z7415,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2886,Z4588⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5220 u62 62) u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u124 Z1446 124),(R Z6480 u24 24),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),(R Z7573 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u80 Z596 80),(R Z5386 u84 84),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u80 Z1661 80),(R Z6819 u24 24),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2550 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩,⟨⟨Z1009,Z5724,Z1009,Z1009⟩,⟨Z1890,(R (R Z7201 u64 64) u74 74),Z1890,Z1890⟩,⟨(R Z2784 u126 126),(R Z7817 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4056⟩,⟨⟨(R Z1301 u90 90),(R (R Z5855 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2081,Z7436,Z2081,Z2081⟩,(R u26 Z2956 26),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4992,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1323 26),(R Z6196 u74 74),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2178,(R Z7467 u64 64),Z2178,Z2178⟩,(R u124 Z3085 124)⟩,⟨⟨(R u8 Z305 8),Z5279,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u26 Z1530 26),Z6614,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7604 u64 64) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3393⟩,⟨⟨(R Z776 u77 77),Z5474,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1774,Z6858,Z1774,Z1774⟩,⟨(R u113 Z2614 113),(R Z7736 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3718⟩,⟨⟨(R u70 Z1124 70),Z5763,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1988 70),(R (R Z7257 u74 74) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u87 Z2831 87),(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5019 u62 62) u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1390,Z6328,Z1390,Z1390⟩,⟨(R u107 Z2227 107),(R Z7502 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3105⟩,⟨⟨(R u1 Z414 1),Z5309,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1605,(R Z6754 u74 74),Z1605,Z1605⟩,⟨(R u49 Z2490 49),(R Z7646 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5659,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z7098 u94 94),Z1837,Z1837⟩,⟨(R Z2677 u84 84),(R Z7771 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3799⟩,⟨⟨(R u87 Z1183 87),Z5791,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2044,(R Z7399 u24 24),Z2044,Z2044⟩,Z2874,Z4518⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5047,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,Z6434,Z1413,Z1413⟩,⟨(R u43 Z2247 43),(R Z7545 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3239⟩,⟨⟨(R u107 Z554 107),(R Z5372 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1626,Z6796,Z1626,Z1626⟩,⟨(R u113 Z2520 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩,⟨⟨(R u87 Z980 87),Z5701,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1878,(R (R Z7144 u64 64) u94 94),Z1878,Z1878⟩,⟨(R Z2755 u62 62),(R Z7792 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3854⟩,⟨⟨(R u87 Z1200 87),Z5828,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2062 8),(R Z7424 u24 24),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2890,Z4620⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5256 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1466,(R (R Z6492 u24 24) u64 64),Z1466,Z1466⟩,⟨(R u45 Z2308 45),(R (R Z7577 u24 24) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u80 Z609 80),(R Z5393 u84 84),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u80 Z1671 80),(R Z6824 u24 24),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2554 113),(R (R Z7686 u24 24) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨(R Z1064 u23 23),Z5732,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1930 109),(R (R Z7228 u24 24) u74 74),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2795,Z7833,Z2795,Z2795⟩,Z4092⟩,⟨⟨Z1306,(R (R Z5864 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2089,Z7447,Z2089,Z2089⟩,Z2999,(R (R Z4732 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4940 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z1312 26),Z5976,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2100 u72 72),(R Z7453 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u65 Z233 65),Z5262,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1489,Z6548,Z1489,Z1489⟩,⟨(R u109 Z2319 109),Z7590,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3322⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6839 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,(R Z7697 u94 94),Z2574,Z2574⟩,Z3656⟩,⟨⟨(R u87 Z1072 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1965 u6 6),(R (R (R Z7237 u24 24) u64 64) u74 74),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2815,(R Z7842 u64 64),Z2815,Z2815⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5003,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1330 26),(R (R Z6230 u64 64) u74 74),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z7478 u64 64),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u87 Z343 87),Z5287,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1578,Z6654,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7620,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3432⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z5492 u62 62) u126 126),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1781,Z6874,Z1781,Z1781⟩,⟨Z2647,Z7742,Z2647,Z2647⟩,Z3759⟩,⟨⟨Z1134,(R (R Z5772 u62 62) u126 126),Z1134,Z1134⟩,⟨Z2018,(R Z7266 u74 74),Z2018,Z2018⟩,Z2841,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5028,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,(R Z6348 u64 64),Z1395,Z1395⟩,⟨(R u107 Z2233 107),Z7525,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z474,(R Z5354 u84 84),Z474,Z474⟩,⟨Z1610,(R Z6781 u24 24),Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R (R Z7653 u24 24) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z5670 u62 62) u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1859,(R Z7112 u24 24),Z1859,Z1859⟩,⟨(R u113 Z2712 113),(R Z7779 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3816⟩,⟨⟨(R u87 Z1188 87),(R (R Z5805 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,Z7406,Z2050,Z2050⟩,Z2879,Z4552⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5196 u84 84),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1419,(R (R Z6460 u24 24) u94 94),Z1419,Z1419⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7558,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3258⟩,⟨⟨Z565,(R Z5378 u84 84),Z565,Z565⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6803,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7673 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3591⟩,⟨⟨Z993,Z5712,Z993,Z993⟩,⟨Z1883,(R (R Z7190 u24 24) u74 74),Z1883,Z1883⟩,⟨Z2770,Z7804,Z2770,Z2770⟩,Z3880⟩,⟨⟨(R (R Z1253 u72 72) u84 84),Z5842,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2067 8),(R Z7429 u24 24),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u113 Z2921 113),(R (R Z4666 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4945 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1316 26),(R Z6026 u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7458 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u70 Z283 70),Z5267,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z6580 u94 94),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u109 Z2325 109),Z7594,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5410 u62 62) u84 84) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R Z6847 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z7708,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3682⟩,⟨⟨Z1093,Z5746,Z1093,Z1093⟩,⟨(R u70 Z1973 70),(R Z7246 u74 74),(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2819,Z4216⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5008,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1381,(R Z6304 u24 24),Z1381,Z1381⟩,⟨(R u43 Z2214 43),Z7483,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u8 Z360 8),(R (R Z5296 u62 62) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1585,Z6668,Z1585,Z1585⟩,⟨(R (R Z2458 u16 16) u64 64),Z7627,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5508 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6883 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u60 60),Z7755,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3763⟩,⟨⟨(R u87 Z1176 87),Z5778,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2025,(R Z7281 u74 74),Z2025,Z2025⟩,(R (R Z2865 u24 24) u64 64),Z4480⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5034 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1401,Z6378,Z1401,Z1401⟩,⟨(R u107 Z2237 107),(R Z7532 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3211⟩,⟨⟨(R u43 Z522 43),(R Z5362 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1614,Z6787,Z1614,Z1614⟩,⟨(R u113 Z2512 113),(R (R Z7657 u24 24) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3510⟩,⟨⟨Z936,(R (R Z5685 u62 62) u126 126),Z936,Z936⟩,⟨Z1867,Z7133,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R Z7784 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3821⟩,⟨⟨(R u87 Z1193 87),(R (R Z5812 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(R Z7411 u24 24),Z2054,Z2054⟩,Z2883,Z4576⟩⟩,⟨⟨⟨Z176,(R Z5203 u84 84),Z176,Z176⟩,⟨(R u26 Z1427 26),(R Z6474 u24 24),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7569 u24 24) u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3263⟩,⟨⟨(R Z588 u16 16),(R Z5383 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1658,Z6813,Z1658,Z1658⟩,⟨(R u49 Z2530 49),(R (R Z7677 u24 24) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩,⟨⟨Z1003,Z5718,Z1003,Z1003⟩,⟨Z1887,(R Z7194 u74 74),Z1887,Z1887⟩,⟨Z2779,(R Z7811 u64 64),Z2779,Z2779⟩,Z3884⟩,⟨⟨Z1293,(R (R Z5848 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2077,(R (R Z7433 u24 24) u64 64),Z2077,Z2077⟩,(R u113 Z2937 113),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1320 26),(R Z6182 u74 74),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2175,Z7463,Z2175,Z2175⟩,(R u124 Z3080 124)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z5273,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1520 26),(R (R Z6599 u64 64) u94 94),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2334 45),(R Z7600 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3384⟩,⟨⟨(R u80 Z755 80),(R (R Z5452 u62 62) u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1770,(R Z6852 u94 94),Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R Z7732 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨Z1104,Z5756,Z1104,Z1104⟩,⟨Z1981,(R Z7251 u74 74),Z1981,Z1981⟩,(R u87 Z2823 87),(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5013,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1387,(R Z6314 u94 94),Z1387,Z1387⟩,⟨(R u43 Z2224 43),(R Z7492 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z5305 u62 62) u126 126),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u87 Z1600 87),(R Z6688 u64 64),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u80 Z2480 80),(R (R Z7642 u24 24) u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z7086 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2665 124),Z7763,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3793⟩,⟨⟨(R u87 Z1180 87),(R (R Z5784 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2032,(R (R Z7291 u64 64) u74 74),Z2032,Z2032⟩,Z2870,(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5040 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,(R Z6404 u24 24),Z1410,Z1410⟩,⟨(R u107 Z2241 107),(R Z7536 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z547 107),(R Z5368 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1618 87),(R Z6792 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2517 113),(R Z7662 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3524⟩,⟨⟨Z960,(R (R Z5696 u62 62) u126 126),Z960,Z960⟩,⟨Z1875,(R Z7140 u94 94),Z1875,Z1875⟩,⟨Z2731,(R Z7788 u94 94),Z2731,Z2731⟩,Z3830⟩,⟨⟨(R u87 Z1197 87),Z5819,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2059 8),Z7417,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2887,Z4604⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z5247,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u124 Z1449 124),(R Z6482 u24 24),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2300 45),(R Z7574 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3298⟩,⟨⟨(R u80 Z597 80),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u80 Z1668 80),(R (R Z6820 u24 24) u94 94),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2551 113),(R Z7682 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩,⟨⟨(R Z1010 u24 24),Z5725,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u45 Z1892 45),(R (R Z7215 u24 24) u74 74),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2785 u126 126),Z7819,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4078⟩,⟨⟨(R Z1302 u90 90),(R (R Z5858 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2083,Z7442,Z2083,Z2083⟩,(R u124 Z2975 124),(R (R Z4716 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4995,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1324 26),(R (R Z6198 u74 74) u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2195,(R Z7473 u64 64),Z2195,Z2195⟩,(R u124 Z3087 124)⟩,⟨⟨(R u8 Z309 8),Z5280,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1572,Z6618,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7608,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3394⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5476,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1775,(R Z6862 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2616 113),(R Z7737 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3719⟩,⟨⟨(R u70 Z1127 70),(R (R Z5766 u62 62) u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1990 u110 110),(R (R Z7259 u74 74) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u87 Z2832 87),(R Z4272 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5022,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1391,Z6332,Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R (R Z7503 u24 24) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z446 65),(R (R Z5312 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1606 87),(R Z6756 u74 74),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2495 49),(R Z7647 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3488⟩,⟨⟨Z883,(R (R Z5661 u62 62) u126 126),Z883,Z883⟩,⟨Z1849,Z7102,Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R Z7772 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3800⟩,⟨⟨(R u87 Z1184 87),Z5792,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,Z7401,Z2046,Z2046⟩,Z2875,Z4538⟩⟩,⟨⟨⟨Z139,(R (R Z5049 u62 62) u126 126),Z139,Z139⟩,⟨(R u26 Z1414 26),Z6442,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2249 43),Z7552,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3241⟩,⟨⟨(R u107 Z556 107),(R Z5373 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6797 u94 94),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),(R Z7667 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩,⟨⟨(R u87 Z981 87),(R (R Z5703 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1879,(R Z7151 u64 64),Z1879,Z1879⟩,⟨Z2757,(R (R Z7793 u64 64) u94 94),Z2757,Z2757⟩,Z3861⟩,⟨⟨(R u87 Z1229 87),(R (R Z5830 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2063,(R (R Z7425 u24 24) u94 94),Z2063,Z2063⟩,Z2891,(R (R Z4642 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5257,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1467,(R Z6498 u94 94),Z1467,Z1467⟩,⟨(R u45 Z2309 45),(R Z7579 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u80 Z610 80),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R Z1673 u94 94),(R Z6825 u24 24),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2555 113),(R (R Z7687 u24 24) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩,⟨⟨(R Z1065 u23 23),Z5734,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1931 109),(R (R (R Z7229 u24 24) u74 74) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2808,(R Z7836 u64 64),Z2808,Z2808⟩,Z4104⟩,⟨⟨(R u26 Z1308 26),Z5865,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2092,Z7448,Z2092,Z2092⟩,(R u43 Z3011 43),Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4941 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1313 26),(R Z5982 u24 24),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2101 u72 72),(R Z7455 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u65 Z239 65),Z5263,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1503,Z6552,Z1503,Z1503⟩,⟨(R u109 Z2320 109),Z7591,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3327⟩,⟨⟨(R u45 Z634 45),(R Z5402 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,Z6842,Z1731,Z1731⟩,⟨Z2575,(R Z7701 u94 94),Z2575,Z2575⟩,Z3672⟩,⟨⟨Z1077,Z5742,Z1077,Z1077⟩,⟨(R Z1966 u6 6),(R Z7238 u74 74),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2816,(R Z7845 u64 64),Z2816,Z2816⟩,(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5005,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1360,Z6296,Z1360,Z1360⟩,⟨(R u43 Z2210 43),Z7479,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u87 Z345 87),(R (R Z5290 u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1579,Z6658,Z1579,Z1579⟩,⟨Z2435,(R Z7622 u64 64),Z2435,Z2435⟩,Z3433⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z5497 u62 62) u126 126),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1782,Z6875,Z1782,Z1782⟩,⟨(R Z2649 u60 60),(R Z7747 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3760⟩,⟨⟨(R u70 Z1137 70),Z5773,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2020,(R (R Z7271 u64 64) u74 74),Z2020,Z2020⟩,Z2843,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5029,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1397,(R Z6354 u24 24),Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z7526,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u26 Z475 26),(R Z5356 u84 84),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1611,Z6783,Z1611,Z1611⟩,⟨(R u113 Z2509 113),(R (R Z7654 u24 24) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z5671,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1862,(R (R Z7117 u24 24) u64 64),Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3817⟩,⟨⟨(R u87 Z1189 87),Z5806,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,Z7407,Z2051,Z2051⟩,Z2880,Z4560⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5197 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1421,(R Z6466 u24 24),Z1421,Z1421⟩,⟨(R u107 Z2272 107),(R Z7560 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3260⟩,⟨⟨Z579,(R (R (R Z5380 u62 62) u84 84) u126 126),Z579,Z579⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6805 u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7674 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩,⟨⟨Z997,Z5713,Z997,Z997⟩,⟨Z1884,(R Z7191 u74 74),Z1884,Z1884⟩,⟨Z2772,Z7805,Z2772,Z2772⟩,Z3881⟩,⟨⟨Z1254,Z5843,Z1254,Z1254⟩,⟨(R u8 Z2068 8),(R Z7430 u24 24),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u113 Z2924 113),(R (R Z4668 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4946 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1317 26),(R Z6028 u64 64),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7459 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z5270,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z6586 u94 94),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7596 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3352⟩,⟨⟨(R Z748 u16 16),(R Z5411 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R Z6849 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z7710,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3683⟩,⟨⟨Z1095,(R (R Z5748 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1975,(R (R Z7247 u64 64) u74 74),Z1975,Z1975⟩,(R u87 Z2820 87),Z4218⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5010 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1382,Z6306,Z1382,Z1382⟩,⟨(R u43 Z2221 43),(R Z7485 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z3099 124)⟩,⟨⟨(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),Z5297,(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24)⟩,⟨Z1588,(R Z6670 u64 64),Z1588,Z1588⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7629 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5653,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),Z7069,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2654 u60 60),(R Z7758 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3764⟩,⟨⟨(R u87 Z1177 87),Z5779,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2026,(R (R Z7282 u64 64) u74 74),Z2026,Z2026⟩,Z2867,Z4484⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5035,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,Z6384,Z1407,Z1407⟩,⟨(R u107 Z2238 107),(R Z7533 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u43 Z531 43),(R Z5363 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1615 87),Z6788,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2513 113),(R (R Z7658 u24 24) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3517⟩,⟨⟨(R Z957 u23 23),Z5688,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1870,(R Z7137 u94 94),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R Z7785 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3825⟩,⟨⟨(R u87 Z1194 87),Z5813,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2056 8),Z7413,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2884,(R (R Z4582 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z5206 u62 62) u84 84) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1430,(R Z6476 u24 24),Z1430,Z1430⟩,⟨(R u107 Z2277 107),(R Z7571 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z590 u16 16),(R Z5384 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u80 Z1659 80),Z6814,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2532 49),(R Z7678 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩,⟨⟨Z1004,Z5721,Z1004,Z1004⟩,⟨Z1888,(R Z7196 u74 74),Z1888,Z1888⟩,⟨(R Z2781 u126 126),(R Z7814 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3885⟩,⟨⟨Z1296,Z5849,Z1296,Z1296⟩,⟨Z2078,Z7434,Z2078,Z2078⟩,Z2942,(R (R Z4702 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4951 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1321 26),(R (R Z6186 u24 24) u74 74),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2176,Z7464,Z2176,Z2176⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z5275 u62 62) u126 126),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1521,(R (R Z6600 u64 64) u94 94),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7601 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3388⟩,⟨⟨(R u80 Z756 80),(R (R Z5462 u62 62) u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1771,(R Z6853 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2612 113),(R Z7733 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3713⟩,⟨⟨Z1113,(R (R Z5759 u62 62) u126 126),Z1113,Z1113⟩,⟨(R u70 Z1982 70),(R Z7255 u74 74),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u87 Z2828 87),(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5014,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1388,Z6320,Z1388,Z1388⟩,⟨(R u43 Z2225 43),Z7496,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3103 124)⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),Z5306,(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24)⟩,⟨Z1602,(R Z6700 u64 64),Z1602,Z1602⟩,⟨(R u80 Z2481 80),(R (R Z7643 u24 24) u94 94),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5657,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),Z7087,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2668 124),(R Z7765 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3794⟩,⟨⟨(R u87 Z1181 87),(R (R Z5788 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2038,(R (R Z7292 u64 64) u74 74),Z2038,Z2038⟩,Z2872,Z4512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5041,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1411,Z6410,Z1411,Z1411⟩,⟨(R u43 Z2243 43),(R (R Z7538 u64 64) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3237⟩,⟨⟨(R u107 Z548 107),(R Z5369 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1621,Z6793,Z1621,Z1621⟩,⟨(R u113 Z2518 113),(R Z7663 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3525⟩,⟨⟨(R Z962 u23 23),Z5697,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1876,(R Z7141 u94 94),Z1876,Z1876⟩,⟨Z2734,(R (R Z7790 u64 64) u94 94),Z2734,Z2734⟩,Z3831⟩,⟨⟨(R u87 Z1198 87),Z5822,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2060,Z7418,Z2060,Z2060⟩,Z2888,(R (R Z4614 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z5248,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u124 Z1458 124),(R Z6486 u24 24),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2301 45),(R Z7575 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3299⟩,⟨⟨Z599,(R Z5389 u84 84),Z599,Z599⟩,⟨Z1669,(R Z6822 u24 24),Z1669,Z1669⟩,⟨(R u113 Z2552 113),(R Z7683 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨Z1042,(R (R Z5730 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u109 Z1918 109),(R (R Z7226 u64 64) u74 74),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2786 u126 126),(R Z7822 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4080⟩,⟨⟨(R Z1304 u90 90),Z5859,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2086,(R Z7443 u64 64),Z2086,Z2086⟩,(R u124 Z2986 124),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4997,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1325 26),(R (R Z6200 u74 74) u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2202 u110 110),Z7474,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z326 u23 23),(R (R Z5283 u62 62) u126 126),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1573,(R Z6628 u64 64),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7611 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3395⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5479 u62 62) u126 126),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1778,(R Z6868 u64 64),Z1778,Z1778⟩,⟨(R u113 Z2617 113),(R Z7738 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3735⟩,⟨⟨Z1128,Z5768,Z1128,Z1128⟩,⟨Z1996,(R (R Z7261 u74 74) u94 94),Z1996,Z1996⟩,(R u87 Z2833 87),(R Z4286 u84 84)⟩⟩,⟨⟨⟨Z88,Z5023,Z88,Z88⟩,⟨Z1392,Z6334,Z1392,Z1392⟩,⟨(R u107 Z2229 107),(R Z7507 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R (R Z5325 u62 62) u84 84) u126 126),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u87 Z1607 87),(R Z6758 u74 74),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2505 49),(R Z7648 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨(R u26 Z894 26),Z5662,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1850,Z7103,Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R (R Z7775 u64 64) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3810⟩,⟨⟨(R u87 Z1185 87),Z5798,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,(R Z7402 u94 94),Z2047,Z2047⟩,Z2876,Z4540⟩⟩,⟨⟨⟨Z141,Z5050,Z141,Z141⟩,⟨(R u26 Z1415 26),(R Z6446 u64 64),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2251 43),Z7553,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3248⟩,⟨⟨(R u107 Z557 107),(R Z5374 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1647 u24 24) u64 64),Z6798,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2522,(R Z7668 u24 24),Z2522,Z2522⟩,Z3578⟩,⟨⟨(R Z986 u84 84),(R (R Z5707 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1880,Z7159,Z1880,Z1880⟩,⟨(R Z2759 u62 62),(R (R Z7795 u64 64) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3866⟩,⟨⟨(R u87 Z1231 87),(R (R Z5833 u62 62) u126 126),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u8 Z2064 8),(R Z7426 u24 24),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2892,(R (R Z4644 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5258,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1468,Z6504,Z1468,Z1468⟩,⟨(R u45 Z2310 45),Z7584,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3317⟩,⟨⟨Z611,(R Z5396 u84 84),Z611,Z611⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6827 u24 24),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7688 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨(R Z1068 u23 23),(R (R Z5736 u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1939,(R (R Z7232 u24 24) u74 74),Z1939,Z1939⟩,⟨(R Z2809 u23 23),Z7838,(R Z2809 u23 23),(R Z2809 u23 23)⟩,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R u26 Z1309 26),(R (R Z5868 u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2097 u72 72),Z7449,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u43 Z3018 43),Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4942 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1314 26),(R Z5984 u24 24),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7456 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5264,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1505,Z6556,Z1505,Z1505⟩,⟨(R u109 Z2322 109),Z7592,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩,⟨⟨Z724,(R Z5403 u84 84),Z724,Z724⟩,⟨Z1742,Z6843,Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z7703 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3675⟩,⟨⟨(R u87 Z1082 87),Z5743,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1967 u6 6),(R (R Z7239 u74 74) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u87 Z2817 87),Z4206⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5006,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1365,Z6298,Z1365,Z1365⟩,⟨(R u43 Z2212 43),Z7480,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u87 Z346 87),Z5292,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1582,Z6662,Z1582,Z1582⟩,⟨(R Z2456 u64 64),Z7623,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3434⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5501 u62 62) u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1784,(R Z6877 u64 64),Z1784,Z1784⟩,⟨(R Z2650 u60 60),Z7748,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3761⟩,⟨⟨(R Z1143 u94 94),Z5774,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2021,(R Z7272 u74 74),Z2021,Z2021⟩,Z2846,Z4470⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5031,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1399,(R Z6356 u24 24),Z1399,Z1399⟩,⟨(R u107 Z2235 107),Z7527,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z512,(R Z5358 u84 84),Z512,Z512⟩,⟨(R u87 Z1612 87),(R Z6784 u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2510 113),(R (R Z7655 u24 24) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3501⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z5678 u62 62) u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1864,(R Z7128 u94 94),Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R Z7782 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3818⟩,⟨⟨(R u87 Z1190 87),Z5807,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2052,Z7408,Z2052,Z2052⟩,Z2881,Z4568⟩⟩,⟨⟨⟨Z161,(R Z5198 u84 84),Z161,Z161⟩,⟨(R u26 Z1424 26),(R Z6470 u24 24),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2273 107),(R Z7563 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3261⟩,⟨⟨(R Z586 u16 16),(R Z5381 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1656,(R Z6806 u24 24),Z1656,Z1656⟩,⟨(R u49 Z2528 49),(R Z7675 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩,⟨⟨Z998,(R (R Z5715 u62 62) u126 126),Z998,Z998⟩,⟨Z1885,(R Z7192 u74 74),Z1885,Z1885⟩,⟨Z2773,Z7806,Z2773,Z2773⟩,Z3882⟩,⟨⟨(R u26 Z1255 26),(R (R Z5845 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u8 Z2069 8),(R Z7431 u24 24),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u113 Z2928 113),(R (R Z4686 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4947 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1318 26),(R Z6174 u74 74),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7460 u64 64) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z5271,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R Z6597 u64 64) u94 94),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2330 45),(R Z7597 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5413 u62 62) u84 84) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1768,(R Z6850 u94 94),Z1768,Z1768⟩,⟨(R u113 Z2603 113),(R Z7711 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3684⟩,⟨⟨Z1100,(R (R Z5752 u62 62) u126 126),Z1100,Z1100⟩,⟨(R u70 Z1976 70),(R (R Z7248 u74 74) u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2821,Z4220⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5011,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1383,Z6308,Z1383,Z1383⟩,⟨(R u43 Z2222 43),(R Z7487 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3100 124)⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z5299,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1591,(R Z6672 u64 64),Z1591,Z1591⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7633 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5654,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R Z7073 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2659 124),Z7759,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3765⟩,⟨⟨(R u87 Z1178 87),(R (R Z5781 u62 62) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2028,(R (R Z7286 u64 64) u74 74),Z2028,Z2028⟩,Z2868,Z4496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5037,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,(R Z6400 u64 64),Z1408,Z1408⟩,⟨(R u107 Z2239 107),(R Z7534 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z5364 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1616 87),Z6789,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2515 113),(R (R (R Z7659 u24 24) u64 64) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3519⟩,⟨⟨(R Z958 u23 23),(R (R Z5691 u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1873,(R Z7138 u94 94),Z1873,Z1873⟩,⟨(R u113 Z2725 113),(R (R Z7786 u64 64) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3826⟩,⟨⟨(R u87 Z1195 87),(R (R Z5816 u62 62) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2057,(R Z7414 u94 94),Z2057,Z2057⟩,Z2885,(R (R Z4584 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5207 u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1445,(R Z6478 u24 24),Z1445,Z1445⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7572 u24 24),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z591 u16 16),(R Z5385 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1660,(R Z6817 u64 64),Z1660,Z1660⟩,⟨(R u113 Z2549 113),(R Z7679 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3617⟩,⟨⟨Z1005,(R (R Z5723 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1889,(R Z7200 u74 74),Z1889,Z1889⟩,⟨(R Z2782 u126 126),(R Z7816 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3886⟩,⟨⟨Z1299,(R (R Z5852 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2080,(R Z7435 u94 94),Z2080,Z2080⟩,Z2946,(R (R Z4704 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4964 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1322 26),(R Z6190 u74 74),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2177,Z7466,Z2177,Z2177⟩,(R u124 Z3083 124)⟩,⟨⟨Z300,Z5276,Z300,Z300⟩,⟨(R u26 Z1524 26),Z6610,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7602 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3392⟩,⟨⟨(R u80 Z758 80),(R (R Z5471 u62 62) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1772,(R (R Z6855 u64 64) u94 94),Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R Z7735 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩,⟨⟨Z1122,Z5761,Z1122,Z1122⟩,⟨(R u70 Z1985 70),(R (R Z7256 u64 64) u74 74),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u87 Z2829 87),(R Z4268 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5016,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1389,Z6326,Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z7500 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3104 124)⟩,⟨⟨Z406,(R (R Z5308 u62 62) u126 126),Z406,Z406⟩,⟨(R u87 Z1603 87),(R (R Z6752 u24 24) u74 74),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2482 u110 110),(R Z7644 u24 24),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5658,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z7097,Z1833,Z1833⟩,⟨(R u124 Z2671 124),(R Z7767 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3795⟩,⟨⟨(R u87 Z1182 87),Z5789,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2043,Z7398,Z2043,Z2043⟩,Z2873,Z4516⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5045 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1412,(R Z6414 u94 94),Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z7541,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3238⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1625,(R Z6794 u24 24),Z1625,Z1625⟩,⟨(R u113 Z2519 113),(R Z7664 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3569⟩,⟨⟨(R u87 Z979 87),(R (R Z5700 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1877,(R Z7142 u94 94),Z1877,Z1877⟩,⟨Z2750,(R Z7791 u94 94),Z2750,Z2750⟩,Z3835⟩,⟨⟨(R u87 Z1199 87),(R (R Z5826 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2061,(R Z7422 u64 64),Z2061,Z2061⟩,Z2889,(R (R Z4616 u62 62) u126 126)⟩⟩,⟨⟨⟨Z194,Z5253,Z194,Z194⟩,⟨(R (R Z1460 u84 84) u90 90),(R (R Z6490 u24 24) u64 64),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u45 Z2307 45),(R Z7576 u24 24),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u80 Z608 80),(R Z5392 u84 84),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u80 Z1670 80),(R Z6823 u24 24),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2553 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨(R Z1063 u23 23),Z5731,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1924 109),(R (R Z7227 u24 24) u74 74),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,(R Z7829 u64 64),Z2787,Z2787⟩,Z4088⟩,⟨⟨(R Z1305 u90 90),(R (R Z5862 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2087,(R Z7444 u94 94),Z2087,Z2087⟩,(R (R Z2997 u90 90) u126 126),(R (R Z4730 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5000 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1326 26),(R Z6210 u74 74),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R (R Z2203 u74 74) u110 110),Z7475,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u87 Z340 87),Z5284,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1575,Z6630,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7618,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3397⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z5486 u62 62) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1779,Z6869,Z1779,Z1779⟩,⟨Z2626,(R Z7739 u94 94),Z2626,Z2626⟩,Z3756⟩,⟨⟨(R u70 Z1131 70),Z5769,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2006,(R (R Z7263 u74 74) u94 94),Z2006,Z2006⟩,Z2834,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5024,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1393,Z6344,Z1393,Z1393⟩,⟨(R u107 Z2230 107),(R (R Z7511 u24 24) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z463,(R Z5352 u84 84),Z463,Z463⟩,⟨Z1608,Z6779,Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨(R u26 Z901 26),Z5665,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1853,(R Z7106 u64 64),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z7776 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3811⟩,⟨⟨(R u87 Z1186 87),(R (R Z5800 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,Z7403,Z2048,Z2048⟩,Z2877,(R (R Z4546 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z5052 u62 62) u126 126),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u26 Z1416 26),(R Z6456 u24 24),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2269 107),(R Z7556 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3250⟩,⟨⟨(R u107 Z558 107),(R Z5375 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6801,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7669 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3579⟩,⟨⟨Z991,Z5710,Z991,Z991⟩,⟨Z1881,Z7163,Z1881,Z1881⟩,⟨Z2763,(R (R Z7796 u64 64) u94 94),Z2763,Z2763⟩,Z3868⟩,⟨⟨(R u87 Z1236 87),(R (R Z5837 u62 62) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2065 8),(R Z7427 u24 24),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2893,Z4658⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5259,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1471,Z6528,Z1471,Z1471⟩,⟨(R u45 Z2311 45),(R Z7587 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3318⟩,⟨⟨(R Z615 u74 74),(R Z5398 u84 84),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6828 u24 24) u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z7695,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩,⟨⟨(R u87 Z1070 87),Z5737,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1943,(R (R Z7233 u24 24) u74 74),Z1943,Z1943⟩,⟨(R Z2810 u23 23),(R Z7839 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R u26 Z1310 26),(R (R Z5871 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2098 u72 72),Z7451,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u124 (R u107 Z3028 107) 124),(R (R Z4935 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27466 ok27466)
