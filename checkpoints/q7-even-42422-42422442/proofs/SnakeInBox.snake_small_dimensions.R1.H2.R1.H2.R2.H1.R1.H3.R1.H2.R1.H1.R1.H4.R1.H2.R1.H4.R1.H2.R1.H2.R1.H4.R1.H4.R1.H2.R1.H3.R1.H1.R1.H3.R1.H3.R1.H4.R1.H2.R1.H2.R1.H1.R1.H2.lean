import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s30642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 127555698196616) (lf 8265096218100487585864) (lf 127555698196616) (lf 127555698196616)) (node (lf 131405666967695) (lf 8781587004781436207116) (lf 131405666967695) (lf 131405666967695)) (lf 132507057823949)) (node (node (lf 9731907719) (lf 13087752250) (lf 9731907719) (lf 9731907719)) (node (lf 7852171285) (lf 122606956314666) (lf 7852171285) (lf 7852171285)) (node (lf 64327135043605) (lf 1098968479770247204) (lf 64327135043605) (lf 64327135043605)) (lf 7852679219)) (node (node (lf 44531361898505) (lf 6862999522521609830416) (lf 44531361898505) (lf 44531361898505)) (node (lf 17114341567) (lf 122609506648144) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 1153025969217847332) (lf 6510321741) (lf 6510321741)) (lf 141304358953199)) (node (node (lf 1288081174635470862) (lf 131955086458956) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12101532530700077023300) (lf 936823494652854280) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7852564517) (lf 1062963873617641552) (lf 7852564517) (lf 7852564517)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 95119165653132) (lf 1004393985495842824) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412305) (lf 882783596853985294) (lf 53331750412305) (lf 53331750412305)) (lf 13503521126143666995278)) (node (node (lf 13624254603) (lf 15033172003) (lf 13624254603) (lf 13624254603)) (node (lf 4228276263) (lf 17181179999) (lf 4228276263) (lf 4228276263)) (node (lf 680007) (lf 114359947362352) (lf 680007) (lf 680007)) (lf 16443662517)) (node (node (lf 720655664502898824) (lf 113260301500446) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 140750441922720) (lf 1099005867393450088) (lf 140750441922720) (lf 140750441922720)) (node (lf 1826975) (lf 1153025969620500522) (lf 1826975) (lf 1826975)) (lf 17248952513)) (node (node (lf 123708011454609) (lf 1080958479173025822) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262142083443769540) (lf 9002947931467330224136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 1153049060707205182) (lf 7047274535) (lf 7047274535)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 130854635782310) (lf 1004393985764278284) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573321) (lf 936836693356052500) (lf 123709085573321) (lf 123709085573321)) (lf 9372026984762366017742)) (node (node (lf 112711552868493) (lf 98967590559796) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015911276715) (lf 1004410480183771174) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 1071961175657136190) (lf 15101272277) (lf 15101272277)) (lf 8523833459)) (node (node (lf 5704425491) (lf 105565196386356) (lf 5704425491) (lf 5704425491)) (node (lf 125907840344261) (lf 6051171642093026263048) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 1044942872669356080) (lf 876645) (lf 876645)) (lf 3211529)) (node (node (lf 1315079680977813508) (lf 1008908582655885370) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1679437) (lf 101165808320524) (lf 1679437) (lf 1679437)) (node (lf 7584161865) (lf 9003083079038570184784) (lf 7584161865) (lf 7584161865)) (lf 3342663))) (node (node (node (lf 4764852231) (lf 878300893047848976) (lf 4764852231) (lf 4764852231)) (node (lf 102816485367955) (lf 1004417075643023374) (lf 102816485367955) (lf 102816485367955)) (node (lf 8855446076609906966728) (lf 1044936278552674324) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192107241)) (node (node (lf 10671497359) (lf 1144046259834699888) (lf 10671497359) (lf 10671497359)) (node (lf 21206925364) (lf 122608297689136) (lf 21206925364) (lf 21206925364)) (node (lf 1810643) (lf 140753327358060) (lf 1810643) (lf 1810643)) (lf 17248919773)) (node (node (lf 18790645768) (lf 109964048269376) (lf 18790645768) (lf 18790645768)) (node (lf 13893181639) (lf 882793497022201864) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 140753326932016) (lf 1990891) (lf 1990891)) (lf 3522841)) (node (node (lf 15503515783) (lf 9371900851529957670964) (lf 15503515783) (lf 15503515783)) (node (lf 121510062301325) (lf 828755799320117260) (lf 121510062301325) (lf 121510062301325)) (lf 16040943819) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 12550774955) (lf 8855365009061525962828) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297806) (lf 738678309348737038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057627309)) (node (node (lf 13490004101) (lf 13087801408) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025331) (lf 14966784160) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308434414017740820) (lf 882796797167697958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16846348531)) (node (node (lf 44533509398541) (lf 7600977371862391160848) (lf 44533509398541) (lf 44533509398541)) (node (lf 140200551866527) (lf 1004417078864248894) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843421) (lf 8707800041680603316260) (lf 1843421) (lf 1843421)) (lf 9445881521099734106334)) (node (node (lf 105014166282395) (lf 131955220676686) (lf 105014166282395) (lf 105014166282395)) (node (lf 114912455614661) (lf 7674647250169005228040) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 1071984267011932264) (lf 15638241477) (lf 15638241477)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 129753983254668) (lf 936823494854443016) (lf 129753983254668) (lf 129753983254668)) (node (lf 44535388905489) (lf 936849887092932622) (lf 44535388905489) (lf 44535388905489)) (lf 140203907735787)) (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (node (lf 20804255782) (lf 122606552743972) (lf 20804255782) (lf 20804255782)) (node (lf 1777863) (lf 134151156957232) (lf 1777863) (lf 1777863)) (lf 16443416757)) (node (node (lf 936836693155217544) (lf 139648580960286) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 581699) (lf 1099008066416705644) (lf 581699) (lf 581699)) (node (lf 193520556818524) (lf 140749434142768) (lf 193520556818524) (lf 193520556818524)) (lf 3187075)) (node (node (lf 1008911880453079184) (lf 7379535385880762466334) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262142083443769480) (lf 6051171644292049518604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 8707800059272789360708) (lf 16040927463) (lf 16040927463)) (lf 3277117))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446929) (lf 1004410478438940684) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573265) (lf 6567779561946705330196) (lf 123709085573265) (lf 123709085573265)) (lf 62129856946225)) (node (node (lf 918828891648401546) (lf 837768497676632116) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 855786745484361882) (lf 1071979318001647654) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761939) (lf 1071964474192019524) (lf 761939) (lf 761939)) (lf 2056435)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747289221) (lf 7674485120582419595272) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 140750642249776) (lf 942187) (lf 942187)) (lf 3195149)) (node (node (lf 10773348927598900822020) (lf 1144046258291196016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551661581) (lf 1062937482385784844) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 1153052362060709992) (lf 16175145189) (lf 16175145189)) (lf 3457353))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (node (lf 837768498751226002) (lf 140752454795278) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855446076609906933904) (lf 8781587009179482718228) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192074449)) (node (node (lf 113810124955787) (lf 102264245534736) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823350956091) (lf 127557509644336) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 936838887815643172) (lf 1827019) (lf 1827019)) (lf 140754267570396)) (node (node (lf 2080595979) (lf 123158187999296) (lf 2080595979) (lf 2080595979)) (node (lf 13893165191) (lf 1071944681372106760) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 1098979476094484530) (lf 1990819) (lf 1990819)) (lf 3473695)) (node (node (lf 15637733541) (lf 9371810782835944980538) (lf 15637733541) (lf 15637733541)) (node (lf 130305886822541) (lf 936825693676109836) (lf 130305886822541) (lf 130305886822541)) (lf 1941613) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 8855446074954330406990) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523156041) (lf 140748226936846) (lf 44535523156041) (lf 44535523156041)) (lf 8855504637150434525356)) (node (node (lf 1006739467) (lf 13423370312) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 114359947386960) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 93469226172458) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 114908697059469) (lf 8855364976076177129488) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592305) (lf 1062972120760156228) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 1153055656032239652) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 8191075032088930599054) (lf 139652204838996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 119311039013061) (lf 7231979435594699227144) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 140753461772398) (lf 15906676901) (lf 15906676901)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 12819193999) (lf 1044957718224109576) (lf 12819193999) (lf 12819193999)) (node (lf 62128917192777) (lf 8560226076996030562318) (lf 62128917192777) (lf 62128917192777)) (lf 16175194343)) (node (node (lf 9887797105876965343236) (lf 17046683683) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1531963) (lf 1004417077119418404) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 936846589766008882) (lf 1728663) (lf 1728663)) (lf 17114783975)) (node (node (lf 10134659219) (lf 13423181896) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 720652915320127496) (lf 1663171) (lf 1663171)) (node (lf 141302345441441) (lf 130854232637488) (lf 141302345441441) (lf 141302345441441)) (lf 3252619)) (node (node (lf 319523) (lf 8855274911780210950174) (lf 319523) (lf 319523)) (node (lf 7181279307) (lf 7010402336126691033100) (lf 7181279307) (lf 7181279307)) (node (lf 16577847527) (lf 1153049061109858372) (lf 16577847527) (lf 16577847527)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 1369155863667154960) (lf 1099000914021089292) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 114912724066449) (lf 9002749779680795328532) (lf 114912724066449) (lf 114912724066449)) (lf 62129722695761)) (node (node (lf 43432789811215) (lf 1080962874132160564) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126002723126591642) (lf 1004407181917274154) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 1071971071261786192) (lf 680011) (lf 680011)) (lf 17114816747)) (node (node (lf 116560313360530) (lf 105565599039546) (lf 116560313360530) (lf 116560313360530)) (node (lf 8412634141899923931268) (lf 1153002877594271752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1098992666072973360) (lf 1925349) (lf 1925349)) (lf 3358995)) (node (node (lf 12148056197) (lf 8855274923874838855732) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 6125057699778824273932) (lf 114912724082885) (lf 114912724082885)) (lf 7449976939) (lf 3359055))) (node (node (node (lf 11208417415) (lf 1409091) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376418857106) (lf 116010825973780) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679955) (lf 90170691289124) (lf 679955) (lf 679955)) (lf 141303419347153)) (node (node (lf 13892706439) (lf 113259361976336) (lf 13892706439) (lf 13892706439)) (node (lf 4228341791) (lf 130856044576816) (lf 4228341791) (lf 4228341791)) (node (lf 2056403) (lf 7010564478907416199204) (lf 2056403) (lf 2056403)) (lf 2089087)) (node (node (lf 10671579275) (lf 113263120072776) (lf 10671579275) (lf 10671579275)) (node (lf 40136939708425) (lf 738665108900970504) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1153055656971763762) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 12416491657) (lf 9371873833230728282170) (lf 12416491657) (lf 12416491657)) (node (lf 8707854107422429315212) (lf 882806691430170636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13429734148749317144652) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 1004379691844468744) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 7674584203072756809742) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574799)) (node (node (lf 5033517067) (lf 14227767331) (lf 5033517067) (lf 5033517067)) (node (lf 1098979476296319140) (lf 127558315409512) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8117540287063797563540) (lf 140748898172970) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852564533)) (node (node (lf 88520417976457) (lf 102265185058846) (lf 88520417976457) (lf 88520417976457)) (node (lf 141300197744801) (lf 1062977069569114216) (lf 141300197744801) (lf 141300197744801)) (node (lf 778271) (lf 140748897255466) (lf 778271) (lf 778271)) (lf 141304358904033)) (node (node (lf 8191210140077751713934) (lf 810742501530304542) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595131529) (lf 7674728314962298044424) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 8560226103384309628990) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 16040583335) (lf 1004380791624548364) (lf 16040583335) (lf 16040583335)) (node (lf 114912858317001) (lf 747685509006147604) (lf 114912858317001) (lf 114912858317001)) (lf 17114718443)) (node (node (lf 112709673787531) (lf 918841536971112478) (lf 112709673787531) (lf 112709673787531)) (node (lf 3959840795) (lf 1071979317867429924) (lf 3959840795) (lf 3959840795)) (node (lf 2023623) (lf 114361558630480) (lf 2023623) (lf 2023623)) (lf 3080308)) (node (node (lf 12013723795) (lf 15033794656) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 7231754255613330292744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191840) (lf 1044939574134423600) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3449251)) (node (node (lf 1368227) (lf 8855392005370522796062) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 738678309214519308) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1153049061915164752) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (node (lf 7717953587) (lf 1004396184921784334) (lf 7717953587) (lf 7717953587)) (node (lf 132506252353737) (lf 7010564470111323176980) (lf 132506252353737) (lf 132506252353737)) (lf 13577312605488510992464)) (node (node (lf 9731956875) (lf 1144024269602144328) (lf 9731956875) (lf 9731956875)) (node (lf 173727132631092) (lf 1071979318270083114) (lf 173727132631092) (lf 173727132631092)) (node (lf 614427) (lf 1071984265401319528) (lf 614427) (lf 614427)) (lf 17249034485)) (node (node (lf 10671546515) (lf 116560715481146) (lf 10671546515) (lf 10671546515)) (node (lf 5302198343) (lf 87970057420808) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 1099005860212703280) (lf 1925351) (lf 1925351)) (lf 3408153)) (node (node (lf 1368103) (lf 9371864822732938641460) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 8560027917512914272268) (lf 112713566560397) (lf 112713566560397)) (lf 16040960235) (lf 3375445))) (node (node (node (lf 4899020807) (lf 13087703092) (lf 4899020807) (lf 4899020807)) (node (lf 7852171315) (lf 1062972117538930708) (lf 7852171315) (lf 7852171315)) (node (lf 1728659) (lf 936838893184614436) (lf 1728659) (lf 1728659)) (lf 1153054011731837136)) (node (node (lf 9346855575561) (lf 139647641436176) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953575611) (lf 17181696048) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 855785095276511268) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 837756402512576650) (lf 139651399532616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729796874309) (lf 7674593206973476683784) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 936856486981271620) (lf 7852630117) (lf 7852630117)) (lf 3326245)) (node (node (lf 101166211170440) (lf 9371954898024021098554) (lf 101166211170440) (lf 101166211170440)) (node (lf 100949364644900102929465414) (lf 1153025967607234572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175177963) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 1342104577679573002) (lf 8855392028460266979400) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 131405532717199) (lf 1153035863212032012) (lf 131405532717199) (lf 131405532717199)) (lf 132507057823917)) (node (node (lf 110510650499207) (lf 12885426211) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987297813) (lf 10738098224) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 140748495519780) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16577896691)) (node (node (lf 44533509398543) (lf 8855247882485865283600) (lf 44533509398543) (lf 44533509398543)) (node (lf 140200686117023) (lf 130856850489454) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 7674728330355460833316) (lf 6241820749) (lf 6241820749)) (lf 141304358953151)) (node (node (lf 10551960982613777399822) (lf 139651667968076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101424440460528091144) (lf 1044909887320358920) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6778560549) (lf 1071971072872398928) (lf 6778560549) (lf 6778560549)) (lf 3326247))) (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 129753983303844) (lf 1004396184519131144) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843434513) (lf 936826793187737614) (lf 62127843434513) (lf 62127843434513)) (lf 13503584177088541573198)) (node (node (lf 10403045515) (lf 15033720928) (lf 10403045515) (lf 10403045515)) (node (lf 170428463464486) (lf 17181696160) (lf 170428463464486) (lf 170428463464486)) (node (lf 188022797254726) (lf 127554087092272) (lf 188022797254726) (lf 188022797254726)) (lf 134706483601589)) (node (node (lf 936828446616682632) (lf 116558836432926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1153027620231119008) (lf 140753058463827) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 1153035865225297962) (lf 1843297) (lf 1843297)) (lf 17248821441)) (node (node (lf 105563922088080) (lf 1144008873956327454) (lf 105563922088080) (lf 105563922088080)) (node (lf 7969930299079227113608) (lf 1153035862943596552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 8781713133058793504830) (lf 7449927751) (lf 7449927751)) (lf 3178813))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 130853293572238) (lf 1004396184787566604) (lf 130853293572238) (lf 130853293572238)) (node (lf 132505178595529) (lf 1044923084413141012) (lf 132505178595529) (lf 132505178595529)) (lf 1974385)) (node (node (lf 112711552835717) (lf 112161730093132) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911276699) (lf 1004417077253636134) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 140750240350270) (lf 14564368585) (lf 14564368585)) (lf 8523833451)) (node (node (lf 5704425477) (lf 109963242962996) (lf 5704425477) (lf 5704425477)) (node (lf 112713432342661) (lf 6124958618387998687240) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1062957271447273520) (lf 942181) (lf 942181)) (lf 3227913)) (node (node (lf 1315106070263537698) (lf 1080976072298594380) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 59928820162629) (lf 855771899526365196) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040712) (lf 1153052360450097232) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375433))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 4765048839) (lf 4765048839)) (node (lf 133603213615283) (lf 1044957718626762766) (lf 133603213615283) (lf 133603213615283)) (node (lf 8265082710607389065360) (lf 1098979474081218580) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419363565)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564735) (lf 116011630624816) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 140753461575790) (lf 1810635) (lf 1810635)) (lf 16443613405)) (node (node (lf 2293768) (lf 112163071557696) (lf 2293768) (lf 2293768)) (node (lf 15503794375) (lf 936836692550746120) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 140753461166128) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 15503515783) (lf 9372026952319524274228) (lf 15503515783) (lf 15503515783)) (node (lf 130306155323533) (lf 101164465389580) (lf 130306155323533) (lf 130306155323533)) (lf 16040943787) (lf 3473751)))) (node (node (node (node (lf 548871) (lf 3342697) (lf 548871) (lf 548871)) (node (lf 11611234443) (lf 8855446073854818779212) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 87970460073998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 15906676941)) (node (node (lf 13490069641) (lf 13422362659) (lf 13490069641) (lf 13490069641)) (node (lf 99517816152213) (lf 116011228725310) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 936839992696242214) (lf 134704738771141) (lf 134704738771141)) (lf 16577880243)) (node (node (lf 44533509398537) (lf 8265060158517142978576) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114325151) (lf 1044957721847988286) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 8781587017975575740452) (lf 14832804045) (lf 14832804045)) (lf 9445881521099733975230)) (node (node (lf 88521357582479) (lf 139651802185806) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595147973) (lf 1153019370268934152) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 140753059119208) (lf 15638241445) (lf 15638241445)) (lf 3326251))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819194023) (lf 950373879711924232) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192781) (lf 140749837549582) (lf 62128917192781) (lf 62128917192781)) (lf 16175194347)) (node (node (lf 13624500363) (lf 16107462768) (lf 13624500363) (lf 13624500363)) (node (lf 170428463464486) (lf 101166076289060) (lf 170428463464486) (lf 170428463464486)) (node (lf 2023641) (lf 17181179952) (lf 2023641) (lf 2023641)) (lf 134705544077493)) (node (node (lf 1204243) (lf 12081004596) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 140753327874156) (lf 614467) (lf 614467)) (node (lf 193520556818512) (lf 114361557975088) (lf 193520556818512) (lf 193520556818512)) (lf 3195139)) (node (node (lf 1008911880453079184) (lf 7527109338470707314718) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262142083443753096) (lf 6124958620587021942796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 8781587035567761784900) (lf 16577798375) (lf 16577798375)) (lf 3309885))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 167130062790672) (lf 1004417075508805644) (lf 167130062790672) (lf 167130062790672)) (node (lf 132505178595473) (lf 828752501322055700) (lf 132505178595473) (lf 132505178595473)) (lf 62129856913489)) (node (node (lf 918828891447050372) (lf 918833290969448500) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126004372998078634) (lf 140752454991910) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007709) (lf 140750643003460) (lf 1007709) (lf 1007709)) (lf 2056427)) (node (node (lf 117110136283269) (lf 123157382692916) (lf 117110136283269) (lf 117110136283269)) (node (lf 125907840311429) (lf 8781289765007005958152) (lf 125907840311429) (lf 125907840311429)) (node (lf 876611) (lf 1044949469739221040) (lf 876611) (lf 876611)) (lf 3244301)) (node (node (lf 12148121765) (lf 7379535397975390371892) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114947140) (lf 1071944681640542220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 1153052362329145452) (lf 15638241481) (lf 15638241481)) (lf 3539273))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (node (lf 1089973376486105250) (lf 122606285127700) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 8855446076609772716176) (lf 1153049057888632852) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419363537)) (node (node (lf 13892706443) (lf 105562780467216) (lf 13892706443) (lf 13892706443)) (node (lf 4362592287) (lf 127558314950704) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 1071946878650023972) (lf 2056415) (lf 2056415)) (lf 140754267504860)) (node (node (lf 3959676955) (lf 131954281152576) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 1098966279136378888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1597603) (lf 9002866889763781591090) (lf 1597603) (lf 1597603)) (lf 3490079)) (node (node (lf 12416508041) (lf 7822320309438543102010) (lf 12416508041) (lf 12416508041)) (node (lf 8707854109071898132676) (lf 1071933684510490636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129722712141) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 8855446078252865290324) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 6125057700878335901710) (lf 53331750412365) (lf 53331750412365)) (lf 1957999)) (node (node (lf 2885787659) (lf 13691543628) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025317) (lf 116012436684880) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 801734202898137130) (lf 121510330671253) (lf 121510330671253)) (lf 7852679253)) (node (node (lf 88520417992841) (lf 8855446040869469945872) (lf 88520417992841) (lf 88520417992841)) (node (lf 175926223028272) (lf 1099000917779185732) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 936839987327270950) (lf 794719) (lf 794719)) (lf 17249067249)) (node (node (lf 8191210140627843104918) (lf 131956428636256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035269) (lf 7674701293364533772296) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 7674728344649111994430) (lf 16443547845) (lf 16443547845)) (lf 3162419))) (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 16040583339) (lf 1062972116733624328) (lf 16040583339) (lf 16040583339)) (node (lf 53331750363153) (lf 1153035863346249742) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735759)) (node (node (lf 9887797105876965343236) (lf 17046986878) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228341811) (lf 1044951123033391140) (lf 4228341811) (lf 4228341811)) (node (lf 1827015) (lf 1098976176351641650) (lf 1827015) (lf 1827015)) (lf 139654554599654)) (node (node (lf 10403094675) (lf 13691617356) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 6051162634893771505672) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 134152767569968) (lf 141302345375905) (lf 141302345375905)) (lf 3293443)) (node (node (lf 352291) (lf 9371783745845017919518) (lf 352291) (lf 352291)) (node (lf 5302214667) (lf 7674485122781442850828) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 8707908152260916215888) (lf 16040911047) (lf 16040911047)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 1369155863667154960) (lf 140752454778892) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 132506252353741) (lf 1153011674492731412) (lf 132506252353741) (lf 132506252353741)) (lf 62129722695729)) (node (node (lf 9961593097067841052682) (lf 1080971125033140276) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9224227823600260169882) (lf 1004410480452206634) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007699) (lf 1098992669026058320) (lf 1007699) (lf 1007699)) (lf 17114816699)) (node (node (lf 954862087049461892) (lf 109963645616186) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670170696942895236) (lf 738678308946083848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 140751447654448) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 99517413499013) (lf 7822320306140008218676) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323595) (lf 738667307924226060) (lf 130306155323595) (lf 130306155323595)) (lf 7315742763) (lf 3440975))) (node (node (node (lf 13356032135) (lf 1597612) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1004410478975811604) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 801730904363253796) (lf 1745107) (lf 1745107)) (lf 141303419314385)) (node (node (lf 13892837519) (lf 116557896908816) (lf 13892837519) (lf 13892837519)) (node (lf 8523341883) (lf 130856849883184) (lf 8523341883) (lf 8523341883)) (node (lf 1728667) (lf 7674647265562168016932) (lf 1728667) (lf 1728667)) (lf 1720444884832075870)) (node (node (lf 12550660251) (lf 116561655005256) (lf 12550660251) (lf 12550660251)) (node (lf 57729796874311) (lf 7231862342004387381256) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1071961177267748926) (lf 7852597349) (lf 7852597349)) (lf 3227941)) (node (node (lf 15637880997) (lf 8265096210403906191418) (lf 15637880997) (lf 15637880997)) (node (lf 8707854109071898083468) (lf 936849886958714892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1639371844329750604) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3244399) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 1004380791356112904) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 8781388847497343172622) (lf 62127843434569) (lf 62127843434569)) (lf 69826438324303)) (node (node (lf 9597722763) (lf 14228414548) (lf 9597722763) (lf 9597722763)) (node (lf 1098979476296319124) (lf 129757338665068) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406036) (lf 12349341744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852433461)) (node (node (lf 114908697043081) (lf 105563719991326) (lf 114908697043081) (lf 114908697043081)) (node (lf 141300197695649) (lf 1062977070374420584) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843423) (lf 1153019372550635562) (lf 1843423) (lf 1843423)) (lf 141304358904001)) (node (node (lf 106113677910161) (lf 900814494077878302) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107668971721) (lf 8560226073697495678984) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 1153035866567475262) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 16040386703) (lf 1004384090159480844) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573325) (lf 87970862727188) (lf 123709085573325) (lf 123709085573325)) (lf 17114718439)) (node (node (lf 112711552835723) (lf 954870333990141982) (lf 112711552835723) (lf 112711552835723)) (node (lf 8254873651) (lf 140752454975524) (lf 8254873651) (lf 8254873651)) (node (lf 1630359) (lf 17181376672) (lf 1630359) (lf 1630359)) (lf 25233883240)) (node (node (lf 12013756563) (lf 16107536496) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115941660810297348) (lf 7674476113383164837896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005126304) (lf 1062953972912341040) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3514795)) (node (node (lf 1400995) (lf 9371900839435329765406) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 747685508469276684) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 8781713142954398154832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 3959840787) (lf 122605076348942) (lf 3959840787) (lf 3959840787)) (node (lf 123709085524113) (lf 7674647256766074994708) (lf 123709085524113) (lf 123709085524113)) (lf 13577312605488510795824)) (node (node (lf 87420906365063) (lf 1144030866671910996) (lf 87420906365063) (lf 87420906365063)) (node (lf 173727132631092) (lf 1099000916034355242) (lf 173727132631092) (lf 173727132631092)) (node (lf 1007643) (lf 1099005863165591656) (lf 1007643) (lf 1007643)) (lf 17249034477)) (node (node (lf 10671546503) (lf 123157785346106) (lf 10671546503) (lf 10671546503)) (node (lf 6912860231) (lf 801728703729385480) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 140753058463792) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 1324114368157466630) (lf 8855364995867386429492) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323589) (lf 8781388846397831544844) (lf 130306155323589) (lf 130306155323589)) (lf 15906726091) (lf 3391829))) (node (node (node (lf 4899020805) (lf 12482723875) (lf 4899020805) (lf 4899020805)) (node (lf 64324987412501) (lf 140747421147156) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1044925284241702948) (lf 1744981) (lf 1744981)) (lf 1153054011731804368)) (node (node (lf 26939175854093) (lf 810742500590780432) (lf 26939175854093) (lf 26939175854093)) (node (lf 106115691405471) (lf 1004410480989077554) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 1098979475154960420) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358985975)) (node (node (lf 1302559) (lf 113263388508236) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 7674611221371986198536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 1062957276547874884) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 127555698213028) (lf 8855355999663247949896) (lf 127555698213028) (lf 127555698213028)) (node (lf 100948774286038799349235726) (lf 8781532961585907662860) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906726093) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 1342130966965346338) (lf 9371900862525073948744) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8781650092566125297862) (lf 1153052355886694412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175177933)) (node (node (lf 13490004103) (lf 12886237248) (lf 13490004103) (lf 13490004103)) (node (lf 101716973740197) (lf 14161281072) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200348022960848916) (lf 91270202916902) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16846332147)) (node (node (lf 26939175837705) (lf 9371756716550672252944) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819325087) (lf 134154580066420) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 8781532974780047196196) (lf 15101305045) (lf 15101305045)) (lf 141304358887615)) (node (node (lf 88521357615255) (lf 116562057658446) (lf 88521357615255) (lf 88521357615255)) (node (lf 12101532530700077023240) (lf 1071931485487235080) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906709733) (lf 140751448506448) (lf 15906709733) (lf 15906709733)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 129753983303820) (lf 122604673695752) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750395977) (lf 1044913185855242254) (lf 53331750395977) (lf 53331750395977)) (lf 13503584177088541540430)) (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (node (lf 20804255794) (lf 1004393987374891044) (lf 20804255794) (lf 20804255794)) (node (lf 1777875) (lf 129753110380592) (lf 1777875) (lf 1777875)) (lf 16443547861)) (node (node (lf 936836693155233932) (lf 123155906297886) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 140750441873568) (lf 1071986467847127148) (lf 140750441873568) (lf 140750441873568)) (node (lf 1585320401457348688) (lf 101167015542832) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303419248833)) (node (node (lf 123156108132496) (lf 7822230222052832739358) (lf 123156108132496) (lf 123156108132496)) (node (lf 8560226109437932765320) (lf 1153049057083326472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 1153051259730493502) (lf 7449927719) (lf 7449927719)) (lf 3195197))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 130854635782286) (lf 76971384373260) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858284177) (lf 1098966279941685268) (lf 114912858284177) (lf 114912858284177)) (lf 62129856946281)) (node (node (lf 774698310208405636) (lf 123158389948512) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816351084699) (lf 1044957720237375526) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 936856485370658884) (lf 15101272265) (lf 15101272265)) (lf 8523833403)) (node (node (lf 5704687637) (lf 112162266251316) (lf 5704687637) (lf 5704687637)) (node (lf 117111478853765) (lf 639585917098639368) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1071964470836232240) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 1315106069256880132) (lf 1008922876307046484) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388872717) (lf 936836692819181580) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 8781713156148537688168) (lf 16175145191) (lf 16175145191)) (lf 3408201))) (node (node (node (lf 9597689991) (lf 1144021517400522768) (lf 9597689991) (lf 9597689991)) (node (lf 133602810945683) (lf 1062972117136277518) (lf 133602810945683) (lf 133602810945683)) (node (lf 8855378520966094717072) (lf 140749837598740) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507192107217)) (node (node (lf 13892722831) (lf 11543904272) (lf 13892722831) (lf 13892722831)) (node (lf 4362592315) (lf 122608700391472) (lf 4362592315) (lf 4362592315)) (node (lf 2056413) (lf 7674593222366639472676) (lf 2056413) (lf 2056413)) (lf 1153058959936815324)) (node (node (lf 1269787) (lf 113262583201856) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 1044923083607834632) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 936849889508851762) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 12416508069) (lf 7600923351756606799930) (lf 12416508069) (lf 12416508069)) (node (lf 130306960629957) (lf 855760899175481356) (lf 130306960629957) (lf 130306960629957)) (lf 15772246187) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3178861) (lf 155659) (lf 155659)) (node (lf 15772000427) (lf 8855392031758801862734) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 855771899660582926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 15906676909)) (node (node (lf 900799099506311300) (lf 13423108168) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322573477) (lf 122608298491966) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 1062940782262845478) (lf 119311307415701) (lf 119311307415701)) (lf 16846315699)) (node (node (lf 79724190736521) (lf 8855355968876922372112) (lf 79724190736521) (lf 79724190736521)) (node (lf 1144019871287689374) (lf 1071979319612260414) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810645) (lf 9002947946860493013028) (lf 1810645) (lf 1810645)) (lf 9445881521099197104318)) (node (node (lf 105014166282383) (lf 123159530176596) (lf 105014166282383) (lf 105014166282383)) (node (lf 110514274869385) (lf 936849886690279432) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 1071986466035187820) (lf 16443613413) (lf 16443613413)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3178869) (lf 1089541) (lf 1089541)) (node (lf 11476983951) (lf 936823495659749384) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395921) (lf 1153025967741452302) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735783)) (node (node (lf 1155085) (lf 16107044931) (lf 1155085) (lf 1155085)) (node (lf 12953526453) (lf 122607895871524) (lf 12953526453) (lf 12953526453)) (node (lf 1777815) (lf 101167016443954) (lf 1777815) (lf 1777815)) (lf 1103514964915290292)) (node (node (lf 3422724115) (lf 12483657786) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 140753462091886) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 127555697705008) (lf 141302345441489) (lf 141302345441489)) (lf 3219847)) (node (node (lf 123158188531856) (lf 7600896314765679738910) (lf 123158188531856) (lf 123158188531856)) (node (lf 1663051) (lf 639588116121894924) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1153035866970128452) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 167133284139057) (lf 1044957718492545036) (lf 167133284139057) (lf 167133284139057)) (node (lf 123709085556937) (lf 7010501419716539875348) (lf 123709085556937) (lf 123709085556937)) (lf 62129856913457)) (node (node (lf 918828891648401540) (lf 918841538447507508) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1126004372998078618) (lf 122606955397162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761883) (lf 1044949473497514064) (lf 761883) (lf 761883)) (lf 2056379)) (node (node (lf 98966046916740) (lf 131953475846196) (lf 98966046916740) (lf 98966046916740)) (node (lf 8412670172896167502018) (lf 720657313366704136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 1062963868517138480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 11611185285) (lf 7527109350565335220276) (lf 11611185285) (lf 11611185285)) (node (lf 100344237589254090412032012) (lf 1098966279404814348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175145161) (lf 3375437))) (node (node (node (lf 11208351879) (lf 1409059) (lf 11208351879) (lf 11208351879)) (node (lf 1089970077883973778) (lf 1004396185324437524) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 1153055654958497812) (lf 696403) (lf 696403)) (lf 141303419347177)) (node (node (lf 10671480967) (lf 109960827043856) (lf 10671480967) (lf 10671480967)) (node (lf 8523358271) (lf 129756532932656) (lf 8523358271) (lf 8523358271)) (node (lf 1826971) (lf 140748494602276) (lf 1826971) (lf 1826971)) (lf 137455329968348)) (node (node (lf 3959644179) (lf 139650862661696) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 140748226887688) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1153025970157371442) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522847)) (node (node (lf 15637880999) (lf 7822347331036307374138) (lf 15637880999) (lf 15637880999)) (node (lf 8117504253868195217548) (lf 140746883989516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129722662989) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 9371954912317672259668) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434573) (lf 738668407435853838) (lf 62127843434573) (lf 62127843434573)) (lf 62129856929871)) (node (node (lf 2885804043) (lf 13691805772) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025301) (lf 114359947485264) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 855777398426681386) (lf 134704470204565) (lf 134704470204565)) (lf 7852679221)) (node (node (lf 114908697059465) (lf 11544018974) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115691389089) (lf 1062972121565462608) (lf 106115691389089) (lf 106115691389089)) (node (lf 778319) (lf 936849888703545382) (lf 778319) (lf 778319)) (lf 17249067233)) (node (node (lf 8191210140627843104910) (lf 139653010145376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455598217) (lf 8560145008904202862600) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 8560172060188781084734) (lf 16443547813) (lf 16443547813)) (lf 3195187))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 16040419471) (lf 1071979315988381704) (lf 16040419471) (lf 16040419471)) (node (lf 62127843385361) (lf 8781695092272004923406) (lf 62127843385361) (lf 62127843385361)) (lf 17114734831)) (node (node (lf 1207006482449645572) (lf 17046683715) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4228341803) (lf 1044957720103157796) (lf 4228341803) (lf 4228341803)) (node (lf 2023647) (lf 104465953980478) (lf 2023647) (lf 2023647)) (lf 25233883240)) (node (node (lf 12013707411) (lf 13825835086) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 630578717843881992) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 17181376560) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3318163)) (node (node (lf 417827) (lf 9371810767442782191646) (lf 417827) (lf 417827)) (node (lf 13893214411) (lf 8781289767206029213708) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 8781695128555888640080) (lf 16040911015) (lf 16040911015)) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466419) (lf 122606285078542) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 101165002260500) (lf 123709085556881) (lf 123709085556881)) (lf 62129722499121)) (node (node (lf 9961593097067841052678) (lf 918844288233209928) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 4362559541) (lf 1004417077522071594) (lf 4362559541) (lf 4362559541)) (node (lf 679963) (lf 140751448309840) (lf 679963) (lf 679963)) (lf 16846315707)) (node (node (lf 954862087049461892) (lf 112162668904506) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670172895966150788) (lf 747685508200841224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1062977062656868400) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 125906229502117) (lf 9371846808334429126708) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 7231862344203410636812) (lf 114912724082829) (lf 114912724082829)) (lf 7449960491) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 12080021539) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557187621) (lf 1044951121959649300) (lf 3557187621) (lf 3557187621)) (node (lf 1728707) (lf 855774099891798052) (lf 1728707) (lf 1728707)) (lf 1153054011731837160)) (node (node (lf 7600770206283894702214) (lf 123154966773776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 69823216705567) (lf 134155384815664) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 9002812838871671652388) (lf 2056395) (lf 2056395)) (lf 1720444884831944766)) (node (node (lf 12550627475) (lf 123158724870216) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453641) (lf 7674584199774221926408) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 1098982775032021054) (lf 7047258181) (lf 7047258181)) (lf 3260709)) (node (node (lf 15637717129) (lf 8855392020763685584954) (lf 15637717129) (lf 15637717129)) (node (lf 1695823) (lf 1062950676525318156) (lf 1695823) (lf 1695823)) (lf 1639370194860933196) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 1004384089891045384) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 101164599607310) (lf 44535523123217) (lf 44535523123217)) (lf 69826438291535)) (node (node (lf 10403029131) (lf 14227767363) (lf 10403029131) (lf 10403029131)) (node (lf 1098977826827436180) (lf 130856850292846) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 104464342564912) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724904574675183108148)) (node (node (lf 114909770817677) (lf 109961766567966) (lf 114909770817677) (lf 114909770817677)) (node (lf 106115624272032) (lf 1071984268823871592) (lf 106115624272032) (lf 106115624272032)) (node (lf 1827023) (lf 936849888971980842) (lf 1827023) (lf 1827023)) (lf 141304358772929)) (node (node (lf 123705863954577) (lf 918828892587393054) (lf 123705863954577) (lf 123705863954577)) (node (lf 119311039013001) (lf 8707800026287440527368) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 8707908142365311565886) (lf 7449944167) (lf 7449944167)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 16040583311) (lf 122606285062156) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595533) (lf 801728704534691860) (lf 132505178595533) (lf 132505178595533)) (lf 16040911055)) (node (node (lf 95117487743109) (lf 1144001175226966046) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959775259) (lf 1004396186532397094) (lf 3959775259) (lf 3959775259)) (node (lf 2023575) (lf 936853186835775550) (lf 2023575) (lf 2023575)) (lf 3080296)) (node (node (lf 7748434236364146507923) (lf 17047060606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115943859833552900) (lf 8781280757807751200776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397715736690848) (lf 1071961172301299760) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3547567)) (node (node (lf 1466531) (lf 9372026940224896368670) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 765699906978791436) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 9003074071839315427408) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 94567664214032) (lf 4764803079) (lf 4764803079)) (node (lf 7718002739) (lf 1004407180038225934) (lf 7718002739) (lf 7718002739)) (node (lf 132505178546321) (lf 9002812830075578630164) (lf 132505178546321) (lf 132505178546321)) (lf 13577312605488242360368)) (node (node (lf 9731956871) (lf 1080987068958376032) (lf 9731956871) (lf 9731956871)) (node (lf 21206925370) (lf 122607492284464) (lf 21206925370) (lf 21206925370)) (node (lf 104576584825608356753915930) (lf 140753058922600) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16846332141)) (node (node (lf 86871553228934) (lf 131953878499386) (lf 86871553228934) (lf 86871553228934)) (node (lf 5302181895) (lf 101165808287752) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 1071986461069115440) (lf 1892547) (lf 1892547)) (lf 3473689)) (node (node (lf 1368199) (lf 9371873829932193398836) (lf 1368199) (lf 1368199)) (node (lf 114912724033677) (lf 7010510422517748121612) (lf 114912724033677) (lf 114912724033677)) (lf 15906726059) (lf 3539285))) (node (node (node (lf 4899086345) (lf 12483584058) (lf 4899086345) (lf 4899086345)) (node (lf 3557072917) (lf 122606553661476) (lf 3557072917) (lf 3557072917)) (node (lf 51132995510293) (lf 1062939682751217700) (lf 51132995510293) (lf 51132995510293)) (lf 1153054011597586640)) (node (node (lf 44531361898509) (lf 918828891647868944) (lf 44531361898509) (lf 44531361898509)) (node (lf 140200686117051) (lf 1071979318806954034) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 140749837729828) (lf 1810525) (lf 1810525)) (lf 141304358985967)) (node (node (lf 1288081172555055118) (lf 116561923440716) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 57729259970569) (lf 855758700152225800) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 140750643200068) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 127554490237064) (lf 8265069196502723313736) (lf 127554490237064) (lf 127554490237064)) (node (lf 100949364644900102929465358) (lf 1153029266142167052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15906726061) (lf 3195235))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 1342130965958639626) (lf 8265069198701746569292) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8191291231262545068174) (lf 720657313769357326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175177901)) (node (node (lf 9731907717) (lf 12885450816) (lf 9731907717) (lf 9731907717)) (node (lf 101716973740181) (lf 14966587440) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879316) (lf 855775199403425830) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443662515)) (node (node (lf 44531361882121) (lf 9371783738148436525072) (lf 44531361882121) (lf 44531361882121)) (node (lf 17114325179) (lf 1004410481794383934) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 8560226089090658467876) (lf 15101305037) (lf 15101305037)) (lf 140204310388927)) (node (node (lf 88521357615247) (lf 123159127523406) (lf 88521357615247) (lf 88521357615247)) (node (lf 12101532530700077006856) (lf 828760197098258440) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443580645) (lf 1062977067757174888) (lf 16443580645) (lf 16443580645)) (lf 3195179))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 1004407179635572744) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 140747018207246) (lf 62127843418185) (lf 62127843418185)) (lf 13503584176538450182222)) (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (node (lf 20804157478) (lf 1004396186398179364) (lf 20804157478) (lf 20804157478)) (node (lf 1827033) (lf 130852622024752) (lf 1827033) (lf 1827033)) (lf 16443547829)) (node (node (lf 936836693155233928) (lf 131951999451166) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 565315) (lf 1071986468652433516) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 1044932977064558640) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1157564758318907584)) (node (node (lf 123158188531870) (lf 7084387480700872769566) (lf 123158188531870) (lf 123158188531870)) (node (lf 8560262138234951729288) (lf 720654015100207116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 1153052359242137662) (lf 6912794663) (lf 6912794663)) (lf 3244349))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 130854635749518) (lf 122604942131212) (lf 130854635749518) (lf 130854635749518)) (node (lf 132506252353743) (lf 140748226986004) (lf 132506252353743) (lf 132506252353743)) (lf 62129856946257)) (node (node (lf 918813498284261508) (lf 131952938975299) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001260109995) (lf 1062972118746890278) (lf 138001260109995) (lf 138001260109995)) (node (lf 778333) (lf 1062957274937262148) (lf 778333) (lf 778333)) (lf 2089211)) (node (node (lf 10182981059645083369476) (lf 113261777895476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 125908377247941) (lf 7010402333927667777544) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 1098986069003108400) (lf 942183) (lf 942183)) (lf 3178765)) (node (node (lf 10773348927598900822020) (lf 1080987067414872160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162573) (lf 1044923083876270092) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 1153051262549065832) (lf 15638257865) (lf 15638257865)) (lf 3424585))) (node (node (node (lf 10134560903) (lf 10603487262) (lf 10134560903) (lf 10134560903)) (node (lf 133603213598867) (lf 1071979316391034894) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609906966672) (lf 9002866873271107174420) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419363561)) (node (node (lf 10671480971) (lf 98965710602256) (lf 10671480971) (lf 10671480971)) (node (lf 35738356244511) (lf 122609505796144) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 882795691481890852) (lf 1810587) (lf 1810587)) (lf 140754267570412)) (node (node (lf 2080595987) (lf 116561118134336) (lf 2080595987) (lf 2080595987)) (node (lf 15503843527) (lf 1062937482117349384) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 1044936280565940274) (lf 1990851) (lf 1990851)) (lf 3440927)) (node (node (lf 11208532105) (lf 8855301948771138011194) (lf 11208532105) (lf 11208532105)) (node (lf 121509793800333) (lf 882782497342357516) (lf 121509793800333) (lf 121509793800333)) (lf 9224444023324234301610) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 9371900865823608832078) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 936836692953399310) (lf 1712209) (lf 1712209)) (lf 15906480301)) (node (node (lf 1138699) (lf 13422362691) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 122608701145156) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 140748629737510) (lf 134704738771093) (lf 134704738771093)) (lf 9224480056519836713138)) (node (node (lf 88520417992845) (lf 8265069165716397735952) (lf 88520417992845) (lf 88520417992845)) (node (lf 1581121) (lf 140752455188542) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 1153035864822644772) (lf 1810637) (lf 1810637)) (lf 9445881518900173848766)) (node (node (lf 105014032031895) (lf 131955623329876) (lf 105014032031895) (lf 105014032031895)) (node (lf 114912455614601) (lf 140749837500424) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 140753327554668) (lf 15906676933) (lf 15906676933)) (lf 3211569))) (node (node (node (lf 872488965) (lf 3195253) (lf 872488965) (lf 872488965)) (node (lf 16040419495) (lf 1004417075240370184) (lf 16040419495) (lf 16040419495)) (node (lf 62127843418129) (lf 8781532962685419290638) (lf 62127843418129) (lf 62127843418129)) (lf 132507192058063)) (node (node (lf 1206973497100812292) (lf 16107724912) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12886417588) (lf 1004407181514620964) (lf 12886417588) (lf 12886417588)) (node (lf 1728711) (lf 855781796473192498) (lf 1728711) (lf 1728711)) (lf 17114783987)) (node (node (lf 10109185075051814354963) (lf 12886310976) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 1630403) (lf 5239505895649074839560) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 129754720993328) (lf 123709622460577) (lf 123709622460577)) (lf 3227907)) (node (node (lf 303139) (lf 7822257243650597011486) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 828740406157099020) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 9003056050843736145988) (lf 15638257831) (lf 15638257831)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 167133284016144) (lf 1071979316256817164) (lf 167133284016144) (lf 167133284016144)) (node (lf 132505178579145) (lf 7674584206371291693076) (lf 132505178579145) (lf 132505178579145)) (lf 62129856716849)) (node (node (lf 1171471) (lf 1080962877555081268) (lf 1171471) (lf 1171471)) (node (lf 1126004372998013082) (lf 122607895920682) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778315) (lf 1062963872007028816) (lf 778315) (lf 778315)) (lf 17114816755)) (node (node (lf 116558232961156) (lf 139650057355316) (lf 116558232961156) (lf 116558232961156)) (node (lf 7822338331541218279556) (lf 7674512142180183867400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 1071971067906097200) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 15369347237) (lf 7600896326860307644468) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947084) (lf 140748226920460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1080992019110461640) (lf 3391821))) (node (node (node (lf 13355835527) (lf 1409187) (lf 13355835527) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 122605479002132) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 942163) (lf 747687708834709540) (lf 942163) (lf 942163)) (lf 132507057856721)) (node (node (lf 113810124955783) (lf 112159850332176) (lf 113810124955783) (lf 113810124955783)) (node (lf 69823350956063) (lf 129757338239024) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 828760198977306660) (lf 1728715) (lf 1728715)) (lf 140753864851676)) (node (node (lf 10671579283) (lf 112163608428616) (lf 10671579283) (lf 10671579283)) (node (lf 57729259987013) (lf 6125057697579801018376) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1153035865762168882) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 15637733513) (lf 8265069188806141919290) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898132620) (lf 9002812825677532119052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1639371844329750628) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 9372026969911710318676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523155985) (lf 7231862345302922264590) (lf 44535523155985) (lf 44535523155985)) (lf 62129856897103)) (node (node (lf 2885902347) (lf 13826023502) (lf 2885902347) (lf 2885902347)) (node (lf 828761849185206420) (lf 122609506451536) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002018649834406084) (lf 936842191719497770) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852564565)) (node (node (lf 114909770817679) (lf 98966650126366) (lf 114909770817679) (lf 114909770817679)) (node (lf 141300197744825) (lf 1071979320820219984) (lf 141300197744825) (lf 141300197744825)) (node (lf 1040479) (lf 140749837746214) (lf 1040479) (lf 1040479)) (lf 17249067201)) (node (node (lf 8191210140627843072142) (lf 139654083887216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107668906181) (lf 1153025967338799112) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1153029269497610302) (lf 15369543845) (lf 15369543845)) (lf 3227955))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 12819161231) (lf 1099000913752653832) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192721) (lf 738678309751390228) (lf 62128917192721) (lf 62128917192721)) (lf 16175194319)) (node (node (lf 95117487743115) (lf 17047249022) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959840811) (lf 1062972118612672548) (lf 3959840811) (lf 3959840811)) (node (lf 1826967) (lf 107764488863812) (lf 1826967) (lf 1826967)) (lf 25233883240)) (node (node (lf 10403111059) (lf 14228488276) (lf 10403111059) (lf 10403111059)) (node (lf 55530505183301) (lf 7010393326728413020168) (lf 55530505183301) (lf 55530505183301)) (node (lf 8302034753247350751392) (lf 936853181466918960) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3350935)) (node (node (lf 1351843) (lf 9371873817837565493278) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 9002677717688710758412) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 9003056057440805912656) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 3959857203) (lf 1004392886386851854) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 828760197903564820) (lf 132505178579089) (lf 132505178579089)) (lf 62129454063665)) (node (node (lf 87420906365067) (lf 1080973874818842696) (lf 87420906365067) (lf 87420906365067)) (node (lf 173727132631092) (lf 1044957720505810986) (lf 173727132631092) (lf 173727132631092)) (node (lf 1007691) (lf 1062977066146562152) (lf 1007691) (lf 1007691)) (lf 16846250171)) (node (node (lf 116560313360516) (lf 113262180548666) (lf 116560313360516) (lf 116560313360516)) (node (lf 1630279) (lf 765699906710355976) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1071984262045827120) (lf 1876131) (lf 1876131)) (lf 3375385)) (node (node (lf 8412526040113556504708) (lf 8855355988668131672116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 7674584201973245181964) (lf 130305886871749) (lf 130305886871749)) (lf 7181262891) (lf 3490127))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (node (lf 3557187605) (lf 1044957719029415956) (lf 3557187605) (lf 3557187605)) (node (lf 1990867) (lf 882795697656070180) (lf 1990867) (lf 1990867)) (lf 1085498367919587536)) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 17180549168) (lf 8523341855) (lf 8523341855)) (node (lf 1663131) (lf 1153019372147982372) (lf 1663131) (lf 1663131)) (lf 1720444884026638398)) (node (node (lf 12550627467) (lf 131954818023496) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 8781388844198808289288) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 140750240546878) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 15637880969) (lf 9371900854828492554298) (lf 15637880969) (lf 15637880969)) (node (lf 61028331806735) (lf 140749837533196) (lf 61028331806735) (lf 61028331806735)) (lf 1639371844329701452) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 1004392885984198664) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 855761998687109134) (lf 62128917192783) (lf 62128917192783)) (lf 13503584177088541573222)) (node (node (lf 11476770955) (lf 14228676692) (lf 11476770955) (lf 11476770955)) (node (lf 1098979476296204436) (lf 17181179987) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 107762877497392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662549)) (node (node (lf 114909770817673) (lf 112160789856286) (lf 114909770817673) (lf 114909770817673)) (node (lf 140750441922744) (lf 1071984269629177960) (lf 140750441922744) (lf 140750441922744)) (node (lf 2089183) (lf 140749837778986) (lf 2089183) (lf 2089183)) (lf 17248952545)) (node (node (lf 123708011454623) (lf 927836091842150430) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 8781587002582412951560) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 8781695118660283990078) (lf 7047274567) (lf 7047274567)) (lf 3506487))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 104465014505614) (lf 1004392886252634124) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858316945) (lf 101165808386068) (lf 114912858316945) (lf 114912858316945)) (lf 17114718415)) (node (node (lf 112709673787525) (lf 1144021518340046878) (lf 112709673787525) (lf 112709673787525)) (node (lf 8254873643) (lf 122606686961702) (lf 8254873643) (lf 8254873643)) (node (lf 9076798002143725928598) (lf 1044939577892864062) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056315)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (node (lf 117111747322053) (lf 720654014831771656) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 936856480001851440) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 1351717) (lf 1080962878159061044) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 87970325856268) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161893) (lf 1153051260938453072) (lf 7584161893) (lf 7584161893)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 810737552788455440) (lf 2617368583) (lf 2617368583)) (node (lf 92487031319405306755432466) (lf 1004410478573158414) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353681) (lf 1153019371074240532) (lf 132506252353681) (lf 132506252353681)) (lf 13577312604388730732592)) (node (node (lf 113809185431687) (lf 1144037463741677664) (lf 113809185431687) (lf 113809185431687)) (node (lf 21206876212) (lf 14966784048) (lf 21206876212) (lf 21206876212)) (node (lf 1827037) (lf 1071986464424575084) (lf 1827037) (lf 1827037)) (lf 17248985325)) (node (node (lf 2293780) (lf 139650460008506) (lf 2293780) (lf 2293780)) (node (lf 98531217785703672605851654) (lf 855771899257929736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1099008059235991600) (lf 1892515) (lf 1892515)) (lf 3490073)) (node (node (lf 1892519) (lf 8265096207105371308084) (lf 1892519) (lf 1892519)) (node (lf 130306960662733) (lf 1153012773467504652) (lf 130306960662733) (lf 130306960662733)) (lf 16846282987) (lf 3359063))) (node (node (node (lf 9740205138888510980100) (lf 12482797626) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7852171301) (lf 122606687879206) (lf 7852171301) (lf 7852171301)) (node (lf 64327672045589) (lf 1071946882005975076) (lf 64327672045589) (lf 64327672045589)) (lf 1990771)) (node (node (lf 26939175854089) (lf 1144008873016803344) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953575583) (lf 140752455090226) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 9002866882067200196644) (lf 6510321749) (lf 6510321749)) (lf 141304358985919)) (node (node (lf 1288081174635470874) (lf 123158993305676) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 57729796874249) (lf 882780298319101960) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1044949475108126800) (lf 7852564549) (lf 7852564549)) (lf 3227943)) (node (node (lf 127555698213000) (lf 8855365006862502707272) (lf 127555698213000) (lf 127555698213000)) (node (lf 100949364644900102929432590) (lf 8560226075896518934540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175177957) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p30642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de4739c5a1173607cc5c648fb8baa2e7a3cac7951719234607d824a918f096415882d891872cec12c8b811692048c07d88fa90bb05d41664795970207940f98b79173606c42d088c70f2a086459d8233046a2e4c5a4831100be03ec0ed877b108a1e341254795918e178c42e8795056207cc5cd81b7042e004c04f88c2918f07945bc81b103e62e6c5c08b9f0c9a23440e58293050a2e845c485730d0221742ee8b9d0cee231c739485d8f2a0a145c482b317260a445a7812d03960ac40f98b9b03ca2de42d081b1170206dc10b8e7d0462023c04f877d1692048c59d872d00be03ec42e8037137f1cac00748d183e62e6c5c08b9f0c9a1e541588259036e23444df86770b2217740eb8013042d23460f98b9b17022e7c326879504b2086c10c8b9d0cee2cec4688b8905662e4c1188b49024603ec48148d184b207cc5cd8b810c9a23442b882b103ca2de40d881b71ce619fc13547958f2a2e241428e8703e62e6c5c08b9f0c9a096473f821b041219dc4e84e7f8f2a2e241428e7e9d0f07cc5cd81e516f216840d88259170208d45a4805f03b61dec39487a304663a165c9831105b11e560f28b7903e62e6c2d087950e521dec73e4e83906a1e9a72cc18d16c51e563ca8e811cb239fa740c1e516f206c412c829305222e845a78681025a097a73fc259125539660f98b9b1702086c0e58b9d0ca639623cac1e516f207cc5cd85a10f2a1cb43be8e7d8362076c150805f172608c45a44e7b906a2042417c82f108e201a73cc47b09022e6473bc32d1ceb0fa41aa43e58986126a1ebc3e507ae13ea419c8450f251d860b1873d8e7a1d8239ac69d028e1cd44194e718d3a0f047384e738ba216742f7854d101a21143fd46e78dce13943774e7188f612041aa8b989cdf01bc25f4e6d865a0d52735c81d1061399e11c8b929c7f211c3c749c3836e38fa40ac23d169109664e182591cce095c5c447378e6e2052733c9c304b20ac413981b71cce04d45a7828117421a1c1354e67938609641588e669ccb21143bd49c383622de447ec1e5171909665c689c3171209cc47e825904363992734c77b0e5220342f74e65970207cc5cd8b9d0ca607945bc85a105422e4c72c87290ef608c40ed805f169139663c68e6a84b323f40f98b9b03ca2de42d089c317122dec73082590f0e1cb43be81db001639645ce85711cc939664e18b8904f2396247ec9c3171223f40278277169d23f64e18b8904e606dc0eb859504f22e823bfc7310efd230e0db81d70b2e2e642c88b9d17022cec1f983c9118623f2732ce690ba61e2c401c54d0e6e200a4e1c273036e270c5a7804f1cca075c2a98dcc9cd3174c1024e6593862d3c09a804f04e606dc7328b7b1cd22e340f281f316f22e6c73085a11b9a1e1c3c485670cfe1a1c36a872d0e622e843be87ff0ae6076c71d800b00ae2d242a6802b0baa05dc5cf823d059d39ae126830f055d39a64e18b4f026a399e13981b704d139964e18b4f026a09cc0db820904d1398e1268de98ef621143c649c384e62e046f48b7b1386086c5ce8281171a2e840f98b9b0ca6398c1608b93062209343c7872d0f4a0b72731c687036e09aa4e1c2731cba270a6f4cb81171a07cc5cd8e63173a174c2b88653040a1e14394880d1bd1398e1408e589cc3397c1028b3b0ba6087c5ce4e5f8126080a72ec1b70b2a1a1c0eb801504d9396e3be88470f0d0b5e04982d7040639443d14e5997421b7c5d14e578f0e1cb43be8e3a9cab0cb4029859706a1394e38287268eab0cb4029859706a51cd639a87549ca321143c24e4f8efa211c3ca43f38a1e0fca726c5f5016b02d4409874d8fd61d32725c74b1c9320d43dc4e478d0e09ba722c8111c8720d43b941c98afa00f40e449c385022e82461c5bd1186075c2c88b9d046a194c33b89c29c831cc43ff854c9c7f09a413580150aa6075a47ecb3b1692048c07d88fc9c7b141426085369c7706cc02f81da9c7321343b14e378b12173a71ac58f0dc938ce2518767107a1f82718c687051a1ab2717c289055d38b65ba827d169d38ae02d85a103b538a605584fa9c4f15b431786109c4b1af4189883b107a1ec2711c51b0a6214bc38484f508091cee420873b0ebe0582710c83f0f9320a43e44e1f8a36131422d85369c3b146c21d83b5080d386e1cb838b097d2b8e5728ae3097d386670c86570caa361a70ccd2d0ca234ba70bc5e10c811a2625f84fb0d1215b436886b29c2b0b44709c6d70daa15b2708cde703320eae0b8802a874b0eac25483a49c1f0cb424a859306a9383638187268bc317842ef84fa9c171fbc704c8490fb50f361d783cc9c0f0ef42064e058a3e12fc37d84fa8faf1cec3eb4e038a3a0d841da8439080d380610482449bff1b346fec209059d37ee1b0851b0882101a6fcc6d30e1937de28d844d0a0e14d26fac6cd0dd937ce1da83ea9be308d41674def8a3206046f6c1631bd71d8c426875685971bd43b587f710a90b2616584f9059137a62e985ee9bcf05640b781989bcb161c2e74de38bf6182c2b64de18bfa18342b64ddf82e6064a6eec2570549376e175817e898f11b426384869bb3144c27f85289baf2e7c5ce86491701375628984370a55374e2808513085a14926e8c09d014213ea6e7c1b3056a08126e6c13504d92f560d781c496732f5401c803316712f565ea802f16e5) (ReplayFast.packedGroup 6 0x4d4024814c88ff0f9c27d42bd8c8a1e8a005c00b057a2e04005822f04562e7c5c9847f0c9a07b45cd4355812a1ffa15ecb7b057a1dbc422878506aa02545a4823b046e2e7c5c9872d8baa373a23fc2bd06221dc471f824c86ab00245ba81af040e1ffc2ea82b51cce2e7a005c00b108a1dbc15ec00916ea06bc0958ba105120af45ce857d03860714716802d007e04d43968b98857b06f4343828900122dd40d782830382373471642838b1a00245ba802d007e00f401c8b99169e2cec19684951ce904ae0d7858104fe070a005cb7904aa06f40048b75035e1dec3c2812b04e60a1c1448b4f174200f40e08773106a2044141879516f60d5415f82b5057a2e4c23f800a8baf2e7c2d285d51ce511fe0048b75035e00f40e08775103a20c42c08a2d1452205410385490bae1a7423f82a509ba1e6c42487e8902b00245ba8581035e001c04981db1676151c2d0869d173612042c28b99009a39e2005c00916ea16040d78b9d0ba6002c40a479580122dd40d7803d03821dcc41a88110b021e542f185dd10291e560048b75035e2e0401e81c10ee620d43d3874b10322cec1608795169120660048b75035e2e0401e81c10eea20744188773106a20443b888470f1e160404f8217043a2e7440a8233046a2e4c5a4831100be092c0ed80f70a8a151c2fa869d07821204063804d173120565ce8b9f1bae1e8e2e885ee8583024407d80ae850700245ba81af17022d3c01e81c10ee620d43d38b7905620d541418b7a82572de45c081bd025609a41368687174200245ba8581056206bc1aa8b7b05822e4c188827f102a070a1aac7850ef608141018545000e076a141c2b105823a12095c785170206f40048b75035e0054014812b027604d45a7803d0f46206413585530cfe1a343438ba10b020a0c0e387730eea20d440e88110ea620c40048b75050616041aa8b9d1ce217d21aac00916ea0a0c01e8a2b145e051c23d848117320f5c1aa4819856200245ba8b4f007a06bc1028b7b05822e4c7168311102a07023d1c00916ea04d45a7803d0f0a1dec5bc8b81035e15042a281db000e017c5a487a305621ffc5bd82c1172638b418881c7102b1dcc41a87a705b11ffe0d782028f4704d45a78b81037a09ac3438ba100122dd4141800916ea00f40d78541038e1dcc41a87a70f2a2dec2ea8b9f102a080a3cac23117260c441704739898612fa398c0510e5b12540aa472b835e0702394c00904ea2dd2310c57717a9152e0288e0e801323f400442d782ee05d4015425985f20b22004c79516f606cc12c8b81145a2de45c681f31736168447d8255050a0b5c2a58311172600244e182b1060a08144cc87870e5a0a943be879d1c761ce43b3818080131e545bd8b79171a07cc5cd85a105ae39cc394880d1702002410f8b9d0ca615c42f740099702152c5b1831117261e545bd8b79171a07cc5cd85a105ae39cc394878d001206cc59d8093040e1e1c396877d1032076c71d8057169206343958b9f0c9a093c31080f707ea03d2395cb79171a07cc5cd85a10f2a2dec0d982d71676024c10387870e5a1df471d8b491702152c18887fe8a971e545bd8b79171a07cc5cd85a105ae39cc394878d1702092c126864d0ca62e7c5ce854b043e2cec07d8e590e61152e5c681f317361e545bd8b790b420b5c73987290f4623ec14288c713850b5e5c688fb050a1e545bd8259170206dc2e98b9d0b22152c0eb804b11862cec5c981b305ad152e3ca8b7b0baa2e7c2e98b9d0a9623ec5bc8b8d03e62e6c2d081b3043e2cec0498e59172608f45a4805f1c761df4743872d025604d43958e609cb31e545bd81b304b22e0416bc2b506220b5a47dcb79171a07cc5cd85a10f2a2dec5c48e7f0f0e1cb43be8e3b05422d245c988fb17122de43ca8b7b03662e340f98b9b0b4239fc3c3872d0efa0a845c98e3b1692076c02b88190f0a1ca43c68009170208f45cf864d049e188407b83f51cb203d273fcb79171a07cc5cd85a10f2a2dec12c82b71cfd230e3ca8b7b036e174c2ea8b9d173e164446148fb847a23ea73fc1b3040a080c2a48007001a076c727825e9187075c11e804b118539ce0d9877b0f0a076c00382068e93211c3a44e61801e00dc5a74815856a1ffe11e8b928e6320545c9400b840e025440a4009971a00245c4800b0042004c0db828503ae154c1364009811e1e545bd81b300121df43968787056e080a004c08f1cfe002c009879516f22dec0d98259170206dc0ed8e3b054200245a48b8d1726039c0f9823d17362e7c32685d5040e1e143c387890e521cb4398878d10321e5c126861f061e1bc418682b104be3a0434081d70b2a2e82005cb791ce61e540058b890ffe1e2439887970f0e1cb440c877d0f0a1ca43c68b7916f606cc12c8b81145a28a40ed8e3b054200240318b49171a2e4c07381f3047a2e6c5cf864d0baa187c12686f1061e0c34158825f0d02128c35c87df1caf213441b47ff8f2a2dec0d982b71cc1002e047879516f22dec0d98e7f00162e7411285d30136081c72b8b48801739fc0e581cf011e009401080130f2a2de45bd81b3036e28ac5178e8703b638ec0058b4904d209b405380a305621b54167867f0d0e13ec101823d17421e245cf87310baa1ffc2a6857f17320f5c28683549d0f072c3ca8b7b036606dc3be872d0f0e398415882689cff)) (q (ReplayFast.packedGroup 6 0x37320cbc521032d064629081909bbf14846ef41938a42064a0cac52103291c2e28f870a8e1f147c3874e7b898a39ea742c6af1d0928ae0dd8a2a9bef13146fb4de78a42379a0ccc52103313d2e19a83829e930ebc1e545258a26058c74b85249e8b3d146ec4f47876a0fba7a2c7610ff13d0e76b86b89e8301dc0b047ff8d621ffa79fc6a50d3e18b279ec5f91da51bbe2ff86a70ddd3cee2de83a09cf7146c283844d0a6d1ee673d87b89d53146c7544edf86b20f341c187c58f8a1f3a06dcedf0d75035e06b80db005514a628985289e73058c59dcb3b0d7905fe28c817e8ee71dcc1894f37827e126a79ac6cb0d9215b23e3c83d0f8d3cc62ff8f309e671c4c3638b9c9e0b14247824ebf8a123afa798c5f90ad93c263638f089e5f1c4c3638e589e5b1b1c18588289e571af441b8e23909a145c7114eb58a363ad272cc51f1cb11e5e41a87969e5318143734f278d8a145c17986f49d7f146c0ce8ebe9e4b147c3198709097203947554f238d8a0bd471f4e7f8a420d842228e7e9def3bdc35d4f21815a0f3a78fc7d10f85121623684849e3b146c29c85351e37117c0d1477b8a321dea78cc5d91da53c5e19a8db09e2b0d641c2465f8cbe209641d883d10491d8e3b1884d106e1af2789c1b705311cce00787eb0e653c3e3668f0e9d3f146474f4f118b0a15b2787c30710513c3628c82f702fd3c2e3668ef69e130b8c41447d1909a1f42783c5a90c813c1638f8eca9053147c4144f038eb61ec224bc473092d175e23985d69e03013406248298e2618d438648279052209a1f2c4730a1a1aa41f24eff8f5e0c4a77ec50f0dd53bee302850f0dd93be617a82cb8a2e0b2a77bc6910dd11aae77a829b0d461aac2b64ef5829605240154ef38b820e12778c50d0dd93bbe390831e9ddb0ed427d4eeb8d720a040af4ee99bb23b9e34d87929dcb057c771cb3b0d710b2e165817e9d8f147c38b8ec68ef705fc3bd83129dc3146c3928ebe9dbf382441c4edd8e420c9276dce5705491e6642687989db318e47694e579cae1e6276bcdcf106d3b561ac87df909a1f7c2514ed38d5e1ac42b64ed18dd21bac2ec858d0c213b3e26d8b889d9b1a4435c4ecb8a36116426285348f6f0c1c16647b58f6e1ed2764c8530fab20a43ea4ec78d8e1c2a762c07d02c53b0e354850d0dd13b0617e83209c5b144c36282f31c593afe22f853a9be337c47404ebd8a4205cc17d80e103293aee3918eb49d7314841848dde9d6f1c5475ac5090a713ace2e086bc9d63038c7014eaf88ee13ea756c6c90dd13aae225840a9d53141c22985349d4f17e436586e49d4b148417d8dde909721344258b9a9d4703840d64ea189ce13e437648c788e6231a74fc5290ff205fc3b6c7b70ed93a7628384550a6d3a6e13f8cf68f3b20f43ce4e9982be3a5e3f8875b907a1d6a74ac5091d271b343744e9184aa0b323fac7af0f6621343fb87630fea05fc26685288ee71dcc4254e8f8a3e0c0c0c984f90e153a361788e8a9c7b38f43b14e8b8a2605ac6f5817e9d131b44367856c9d0f01240a6802101953a1623b86cf0d1d3a0e28984250a4d3a0628f86d306121c4273fc0e3080d126e239849a892f0cfc24b4e7d88e6125a73cc7f70fe939d609a82689bd737ac0af4e738a3e0c2c31a870e9ce3147c185870a9ccf14243744e618c7218ec2b64e598c6a1c22316c6290c5a15b271fc5171c5938f642687ec9c5b14a43f6884d1c47212c37a4a2d88da28b23d0c7b70f41383e3fa87f70f651f6e236814502be1d5c3ac884d10921d8c3ed817f099a121a6ebc7ed1b9f21344254ba18d9a2e7628786050dd52e6e28b82ed0de92e663f68dd89713145c17b86f496f71464173816b02fd2de63ed87c590921f125a7ce0b1bb128b6243815f0fb621243ac47ff8b521c223b5c7f70ed51e4e35c87858fea1fdc420477b8ec61dce42687ae8e53146c71e41c5807e07122ebc50b067e12622dcc3bd1bf5152603f877b108a1cfa2a3c5b90b6e12fa0e0c5610aca04ec137400b945a2e042eb8b9300162e240048b75035e1ca43b98b79169e2e6c0e0876f0ee2211442387850f261e3c2a3825f001a1ffc5bd822f173e1934188824c8a8f1ca45c0800916ea2d3c5cd81c10ee2211c3c7876f108a205c3c2877316f228b42eb8b93035e15242a3820516f608bc5cf864d0c3e0bb41264b8d8afa17c25a7c77316f207b45c64b49841a15b259dc8410ebf1fdc3af472980161ca45c44a2d8bae2e4c00582b317111dce0058b890bae0a845c945d780162e240048b75035e175c5bc822b047208dc5bd8b9f169214fc3c488350ee628b22ebc00b171200245ba827516762dec0048b7503820a0c3b78b49108a08f42eb4b3b80162e241198b9f0b4a39f43bd88450ede002c5c4800916ea28b613a81c08017002c5c64a2b8bba027c10e8216819b092c71f87708193032400980cc91fb3a0c3b947038e061aca3c3c1bd11f914fe2ea88fa838300245ba81af03810a0e02f81af0506076c29f85450386206447d4283835e1dec3be8845108e1dbc3c381c30a8223ea0e0c1c3025607042be8ba105062e72514c06b097d270e25484ab1c451ea640e87a893331b1c37448fd826a0a3c72348fb812a081a463c5050935230e2be8bd490630c9c1e4833c903339443b747bb8fd61eea40ace650edd20461b183a88f2b) (ReplayFast.packedGroup 6 0x13fc2934f858c66101271ece3d1bb13dce4978f850342067c4728915126e14243918f73126201f42e08f0b82c61d5c3af8e3910823f1c35d8f0b12593dce3918509033e24540d088e5098a37dc29a840f088224d40688fa7127a0bdc30c8f729f4f24cc1d7850310e621bc3638fa70dd21a44516814512561a9c3758ed30bb20c043864ed18d8e0c54768870ca02f12f40cc50159d121c22803c2f102d61fb471c817e9f0b401c49c4f578d723e1441b84db1ead404e0a2815f145a1d5c2668f56a0231e7c3ce876b201721447675007925e402c49b8dd90fe21f3c35c86910d36401c4954fff8b8e172c2b64b99926e3ffc5cc500f8dd616347638f190e19402e8058938a01b1634356500b926e0ab4774892aa01305140af4fff9b9e38e47ff8ecf1279401e3f887cf0d7a16f480050058da60b327e1c0d11f860ff2801c0d102f940063f8875b0fda1e640af8163027e01dc14d81ff04aa076415342f582d60bd27ffc8e5033624523dec7bd0ef13ff62c783509ff703447bd40db81b6120a7fcc75110813fde3df88509feb0da40788e1c9fe70ee41f84ff18eda210a7f7c8411fdb39e42944feb8da61c427f4c4b907513f9e36386ec9fcb0d842024fe38f9e1ae279ec5ff1e793f8630284570cf93f7e026834e9fbb13dc1f74fdb809a164c1a94fd986b22122242c4ff084a0cd42424fd7833203b607380ed00553dbe21e83b51edd3f567d886ec9be710f46f94fd38c6e202a7e8c1dd00e93f3e1ff80ff0cb93f362cb8e6c9f971f543f94fc9882621227e3c2f11f8b05ac0bf4fc389b205f27e0c4b908193efe27a86ec9f7b1f5442986f685eb0bd40bf4fbb809a0d427dcc68d1b993ede31b84049f6b0fe476486f29f6712f40c94fb189ea0fc27d7cecd1cf939c6766849a8f971b1c73847618ec21f2a7d6c06501193eae00e814c9f531b4c3854fa78e161c24171861303020ff47d2c7d50ed13e8e0a28a2c9f433cd427d4f9f8c321bca7cec4f507de0fac02683529f370fac780c09b1e013e6603e8f978b823ce27cacde3076e0faa7c9c3f91f23135c3794f8f89b61bd2109c213059d3e3671c8dcf1d9f3b3c7864f8b89461f241c24f898d360514772481d898220727c3c7eb100d0b1e16384fa9f0b3d0c5c44f8382e606627c0c02102993dfe02083ec96f32de42414ee39dc6058a7bec6c50de93cde3488f368807178420183be9ef70d641fd4f79808e0d3a7bbc3b709f53dd604585cd0252049c1d2804d0136032a7b9c6f710aa1dac0c04f7181ca10227b7c63708113db63f68e3902f93dae6eb85289ed3065425e84f90e21121e27f869b090d20ae0ec81fc890b121470487ef0a4d1f5e1fc86590fae20aa3e2c3810f8a0f2a7b3ce9906713d961ac8ef29ec705640154f6189ee10327afc59306a1382e1da8404890f149c70584869ebb056409e4f5b893e395414f4f5981ca102a7abce391e193d561bb87de9ea716241a84f518986126a7a7c7cf0d79397e72f81629e9b014c2cb81d69cbf1d6c72f4ec18d8e1c2a755c7850671397e3f883389c4f38e4708c7ed067126fe3e78eb291f71b1c384484d9e7e1c22424c3af07f1211e73e849b02960d42422c05106a10f4e1e984fa907b18641fc483b8b120d3240bc8170cf520d6018814100fe1fec3a048318086011c24c481f80d212fa24ec691027e127240ec5050a69205e2ec8e268feb144c3fa480f8a4238423edc5190fb5202e28e8eaa90031c5c76041c58b06071215ec57105791ff60d888fa8fef15ec418452b8366397a0e4c1af03910ce6289852a84bf06d412f41db8362076a103c1b3040d080e0d98202840b06cc1024327864e0ce219dc32706750cf6193833c891311b424441c3835e070a1fdc51507f5121e2368486890711b424146f58a2e1bd20c1c519030505f628c817c830314640c046f38a2e1bca37cc5170df10ffe28a83fe87f314541fc43fd8a2a0ff20e3c1af038d1d463fb8750801f20d40074743906a1d0a3f0c8470fc11fee42389be8f4b211c3d24771908e1dc23f5c847101d1efe41e87be8f9f20f441d47c190921f023d6c8490f9d137642684dc825f2134097472f8f5a1cba3f4c7ad103d1f9e3d6880a8f7b1eb43de435f8fd60d7a3a2c7eb0e891d4e40e87528a9b21142a647e5908a205a3a7c8450e9d15363fd854c8fc720042a647e18ffa153226ec7e709b91f063f484dc89471f8c25147bf8fc2128a3a8c7e509450d7e3df835e8e5f1f041af412f8ea204ba007c72f001d3be6362816b1df1149e28985269dc304e413644978986142c24b46f78a2e1bda6edc5191bb51ffe28f87fe9d3b146c74e4ebf8e3e3afa414c6c710513aee0d08ee09ceb06f473a4eb78a3e3ada72ec51b1d7514fe0d9853e9c6316547184e47837a391a146c28d1cb937e628f8df89c0f147470341d7836e075a1a6c32d06990d4e19683528d1f11dc347413d88f204f229dc51b0a7514e628d85388a6f146c29b45358a3614d224fc473093d12662398498893b11cc24e43bf86620efa1a7c32d069d0d461968350880f1474203453d8a3614f21b5c32f06d5085e0dd82168813147420444058a3a1012205c51d0815103628e840c8e23147c38847098a3e1c22386c51f0e192dd60048b7484df06f41374271837a09c2136c1bd04d909a60de826884d706f41354dcd837a))) (q (q (ReplayFast.packedGroup 6 0x1e043df874506be108403f4695a09e25643668173059a095486782a703b2226444e90d30a521fc43e7875b0d721af40b186950d321684715877d0fc21b0c37986130c36091c0798984a1a7132c28086f312fa184c12380f3130a18644c790d18e422e72867c79f0f321e7473c883710a214a419c86b90d7a13f426586910de61ba43258721131d413e7939053209d432e38b82ad217a432c80650cd846a0662864d0bd1136227c491908712b21b3486489910e2e403c865c4fd2189432617b9011054a095416681651e1a41dc3b3827b1fc5431e79389baa18b14a43f887cf0eb63baa861c16f02b2064a860c7bd064d42fe0ec82a89ebb05bc7ae50bd898e3e244c650bb8412089285cc50f216f183c37548098b8601fc3a28808a16b11747ba50b38802119a858c041018d4296209909d875e0ff2633c30f173128b6366817320b11cf630386ea898f42741569089098e0c5418d819f214a319c49189290d36051428b8a2d0e7a140c48e8df7123d319e8438c670d221a6c74a895898cf14642848c67216205148098a2d0e7a140c4bc8df7130542c628490871322256436686eb0b1a1ab434382cd02ca42367868fe30ecd421e843908d1f8d319e74986e90d9209ac633899112b20bdc12b8d6a98cf05148098c6705e2257a84ec2ad098e0c5418d819f122e42bc84e894ea15f0bdc77c9011127e0a9412a892b215b082416450ab8d9a0b32821c07d208542a627a870ca14f186437b50a5855a131c18a831b213b1424806509b82ea09b2806cec70d8e1abc374900d0dd5425e346826c9ec7056c7b1483d884e0ebc1ac883ca0cb03840ca4c598a0e427253dc27518b11d6638e87588f873a942568e5c8e77131472e44c78f86131c3919065131e1cec34885091d2641344ac89730b8229ec4cc899094f7413c72b86bc8e774194263898f0f861c8c39d85090a72413425584ad12e6170435d88370f3229ec491909b212e264284dc89b113e3b1c80782e31bba256284bc2f71f1709dc1524a7b8eb23a947c5473ba112131c391906514f6263c284873a94f7145c28c89910eb2248a39dc53b209a25cc2e086bb106e1cec03e88f3089226141ac8a7b0fbd419684487c30e4605146234e8f85fe03840cb47598eb214e425584ad1d1d3fe67fc86bc9d77131422d83a88eb3139c27283031f660c0c38544c7898e1424392909712e641444be853b0a723aec82e840f095a23cc4c2807d06b20ebc3ac83fb20861f4a7c5c959209e26423acc0cf01a2248c17f8196898f1c9482890970f861a6c0a284c720ca25ba263c7c3028a1a6c39285091d7641747c5807d02c21d6470484c69f1723c428a873c8f870ab4391909b08da3e2c84b9051128a250c19a8509212e250c29d8ebb20ba103c473894700fa14541ac87df0f860e0a76ac5151da9428e31a8674a0a3141c8284f8ba13611b439182ad0a1214ec826840f129a250c2e090a311ce01f47c589470876251419a87618ec20e1a7c5c51506b23e2a851c40f08da11542248945128e0cd428a835907021f2425150a18a123aea84fc6070dcd427622a853aa1370ab44a450998a1214ea84bc4c508b214f284ac07702c5424e0798194a1230cd4665508f877e13ea846c76b0f3d422e13a8c36a1130ab40a8508785e23772842ce430e95420e2e6845d074942062568538a0ff181c114507d8d921ab283dc13102b91f762ad86ac8fb316540eb473d88da131c3ec87dd1c121f7c39e883902c20ddc35d50798c0e088a83bcdeb02fd407e0288e6c898f11b4263848920ee05843ab873d0fbe210c80f507786e20df43ef88370d7541d62658528a0e71bdc838cdd70a4d41be2d685ab097d41b63208242a0d7101c11e8404a0bf1b9c3648f738b2a1ab274dc5871ee523f60e188fd05c135c66b882791d3535c66b88d109967417c6595069a076149a82fc27920bd41862c8821f03ad32ce8308cb2a0cf1a6c832c5031459418e35c87858f0a149a830c2751901417e13f8c72a0bb111c29d4aff957609d457f505b899a132c1654d7184ea35c282cc2f91bf9415e1048220a0ab08442b650538f42215a828c4530a75413e1798ddca09b131429c504b9dae3c9a824c37d19953d0e7a18f26a08f2e9c59f81051815411621b8526a0871d6c0b150418d4e1b9a800c7f10f9e1af435c85bd0d2240027cecf050a12114c3028f9d173937ce3028df2a07f131422c85cd074140f63098674a077388c3f641578a1e18141f5415182ae00540a8503981e6380a807c6c705fa403c74950379d9a3a4a81acfc70ece1f3c76686e89da31b1c18a8ed11d8e1ba437585fb0b1a3b4a819c0a500553dce2c286e69e1703cc2064b99925e3dcc5cc81a1033e239448a893b126e11b4782893100fa142439285191e16058c2de87570fbe40c61ac8935205f111c31b867aa05b18d4386502b89c614d25cccf73125e24ec49c893709fe2e6448a902b125a38b4796893ca0571c8417d8f89125640a6156831e973324dc49c84ff0e4221cc437817b034a03dc5cc86c7205224b47e38e390fda3e9c2078b9d1266104c49a86330e123cf433c50298d8e1c84439886f05fa3b1c38686af1e7a18b437386a70d223e8c49550279f1a1fb2812c2a50f321d5a811c33109f5408631a870ea03f0dbc35d501d8c6a37e280dc7851bb1406617c831e9f4f) (ReplayFast.packedGroup 6 0x9c278cc42b20c53c361f184669def15dc0e14d21856e348276cc60f018e0882768c50d1d7b131c18f4e8f9d8e12ac38b86c70e1a40343758f191c6b14343528e351cf91e163c286bc9d0701240aa4e5f802e006476945398a0a130429c4deb8b561aca31cc14d00560cb424c42518c72439c26382ad04a12bde280852695071404215852693c7140474140ef8a1a127a074c0ef01d200aa4ecc04d13a1275e07f8c1093a3026c06349998d9a13ea467c22d03f90ec604f80c684a3094407b88d3119e250c1d887f091a710cc03e8e5e84a30ab412888e6919f14a419c88e70a0210cc4a285d7128517ee0dc81b703f909462fd82ad04a2066c48b48cd809e127a128c5fb055a245c12883031d1e12f476348cb809e014c24c48618a1a126a128c63921ce17ec26382ad10c209440b1875b119a245a128c0f7122e23343e786bd0f3a232c26484710a5238b43f68dcf04a123360cd88511e4e3af449f48cb8a261efc1bb89430763130c286890484a306d418784d308de1bcc46582510f221e5c3bf83b091972a0c18d8af684a319341284861855a253a42fc43d1db117ee2fd82ad0c72439c4a7882b85ee182e82d90270a5117ee42f863921ce131c2fd85010a52182c3f845fb8de2217c31c90e7098e0ab42fd882b0c161d9c3f885290672133420f817f05c62742305c50d0c1520ae2868fc70ece182e3e78ecd133117ee263885f055a20ac4eb850d119e234c36386eb0dd2182c2fd869f1da615b431d870890571b1c42f8b9d10be276431c90e70d8e131c28682ad1196233480789cd1d1a0bc47e3813f0ece1f3c41585bd1ded20ae286882b1caa218424f49d98d8e131c28682ad0b9a276446588cd109b1bac42686e893b3113c4eac6050cf921864268f3f0ce9217e42f8317063618e487384c7055a24044f188611f8e143438b89d913aa272c17b90111e1a1b3415281651d21276626185d7120a21443f88ecf0a5214044ec49e39202327417b871713aa130c2eb850d13b22776280852913b71fc4482c7cf0eb63cda480c4311d563aca2ebc4c3092e175c348813f1dc906d60d881b5054d2326413865a90c31d9c71c87cf0fda1af432b833890bf0ab4390894c8ec313441fc4639a1fa067c1568917098e14142608861027e126419690fd06360c54156863902d6232449f89db215e253a31cc4c710c243f415689010a0a130409f849b0d22423428284c1027e126c34886b90636207420785050982126419981a109360cb431c8761062a20dc4208e390ebe3f1c0be8163019e034407f80f91192217c4ee844113a923260de81bb0592232242fc1a106362fb428284c1093612642c9832d103a01341ee80c706a216e44ed89ce8c731a4418d831510be1ae441b8e391e1a18e44824901855a131c87e831b0342141440e83151202239c3b3875b13c63b144a149038ed21f543b385191205278e765894c92033c3448047618b8201f43b04861898e43f4156819f10c2245a4edc505201d218618d83150a0a21840b5887710f242bc49f900f129d218618d81a1062a14144ed886110be41dc17b8ed11209276e6f58f0d1bd605f40688fc713a3253c49f9101128d240e06883590f7e13441fd49019f8e05f44e880d11206241480e890093a343fc4e889e313b6440631f8df8a1ff111c4ee901d139d3cde79b86b8a1fb131c87dc4c11cb93cde79b815ea1f3130428290f19cfa43c424d4ed1863620a476386c71da21abc35890f79bc21baa87ac173034943ce24d8e7d026a43c6028814ca1df139427382cea1db082411146398a1a3b1c36384ab0e1a126c31c86a51da543ae35c8ed70de543a631a870f0e1a12ac35884e50932126c2c98e88a1cf0ab44a550e59bce438c0cc880f09ee0da420350e38976056c20390e1877a00aa86fc40b081212ec27b8198a1bb130c2eb45db8bb60efa86dc4c3075143662de86bca1af01240268498a1ab17046e440d7a186035a869cf350dd521363638f3d10993ee61678fb90591035e06b83aba186065c0ca815b0755433e769870e81b3036406e802aa0c3021c040802aa02b012c8304ed98c660ed433d84050b8a172425c90148fc71c2c76c870c8763097c71582a686bf13441d783b10fbe1f8c02e835ea197022c09350c98b861f9c3bc50bd83363a3a3c0c5cd0cf51a563629068898f1a5426382ad0f02252a845c4f507d542260b98194a107139c6ff4e3d895a12ec1d34c739c7a05fa43ac22f03f91e0615687810d2a25223c0cf8b0d2e1a4c3488695055a31cc4a784ff08da144c7168dd91e8a1fb43f88e390f32373c3ef87cf1d9e0ca402e86bd0b3e0ddc43a893f122e1b340b982fb059a095415381db0efa1e043f0835f0d86186c3794c73a1060c0c17e89171c7a31ca841c87910ee1c5c76386b10d5e1b9c6f0892aa037022c1d14f8ba0361ae2639cfc7127d20ae3ad879d02c60aa403b882a988f16f44154c3d8aee2f5440a81da8d2b42f47748694913b158435648018116420a34ad0bd21121a5418a831705c622744ac86cd100226448678f8b188d227617190871bba248c3ce830310a2226679389908d331a6413b908a8d3330f413e8c728d2b42f4289889d113243248658991209e25643668173059a095486782a70d2a214442a87cf0eb639e435e816302be14a419c85a1006238ac02d84c906fe)) (q (ReplayFast.packedGroup 6 0x8141038099012e168c32783cf0f9a0afc26e45a38a2212cc253824f0b46103c4f883a08b470f3c3e687d109ba1b14311861f0b460fea4f8c51d0a3610b420b85cd142120665118ad703ee2b3a2a1c5430baa2b4a002c00304e601341f4858f06a20db440c8a1d0009000e139872b0006070a002c58f009a0fa41a880050baa146c290876f1ca2081c04780c701ee092c127830f0c9e069c54c900d072628ba40cc27306da287400285d5006627c440c872a800b2b5c50c8004943b15dc326859d2192070a4f8c36d04e600cc39587770ef21d143f389f10aee19342ce85c293e327c456b8a1987262b54327810b049d27c61b6804d040e023c003807f137b03dc063454395a614fc103872d14be001c5838ab7046e2b02002ca2307322b5a001c5810aee160c2a185410ade09cc0168003000a00cc01e89bd040e1e243cb89f114e62c4c1478afb056e097a4f8c3e906a227c42a58b21201a28da4f8ca1d073229da4f7c1af0f221e347218e51038a1cac0e18003006600f42b785410aee16042be89b7043a081c4decad314da2b6c1f48495203d26de53c8b1a920f0b643f581cb045241fc48344b78e5612dc0e1490784e6147c28d890703861ddc3b887bb0f1e294c4db830f0e4d26de28e851b049a092c32780f7149611a423383db06da0f04524803f064d241e2c08a510dbe294a25bc58114a215dc5268583149200cc01e8a19223628ea16cc2d90fd6072c1398a4715c2241c1118acd096e1dbc7328e51136e2bcc11c823d157e0a0c52d49b78baa14fc1038a5b000e08dc55b8abe920f0b645708a470fd609cc10e8aef0afa070c3b78e65046208ac1198a5b157e2bcc45fc05f156d0b6627684eb05c637f453787eb09d6137c523821d05b22afc56f82a115ba22f614486ec85b309cc10e8aef0afa070c3b7820d0ef21cdc0dd81af0a3a147c290822f045a2bcc52d82d9117a0bc417989b6917b0fdc57382f10ba21f94171851d0a3e146c2908907117a22fc17289b520520ab418e811d137a190c322861708d22bac2a6867f1ffd26f628f8521137a187c339859d15d5241e2e886190bdd0b66139857d03861de439b87770e8a1dd43d4851f0a42241c4d982ed05b1241e28f8a8713de27c406882f7120d27c628e851f05ee27c24f7c5d10afa147428d80f7023204745128ae70066016403f864707ee17c421289ee94df1fac0e58273148e088c56682b5096e1dbc7328e510e5a2bcc10282030a8a001c04a81db14b608ec55f44b7835e12cc25a84b7094e0714395812b15c600f457a83e90a9629ba53cca3314f22ca4588911b892a43fa40dc05f03b51fae0e58a3f0fd6206c88d8ab9044644762d4851d0a3e17643308640a2372a9c88d830f1552447c557911d14f944863bf81daa23f184c28e852105c61cb412282411ca2026c036878d01ea03dc125511b8446147c28d8abb0cda1c9a55bc5a503b5206e0e587eb147e206c88d8ab6a23b0c6455d511b8a361484156820114fa446608c81a4956f072c55b851f0a362aec556c6070e4d206e2f482228fd7072c51f851f0a42087455b8aa9103608241068aad0fd60c3c188830d155d1fae10e8ab7156a2aa4329824d0f221e3c3bf87eb22320af455c5119846a08bc52b8aa5222f017c88ac5a103b52ab61398aad154a08bc1158ab9155e1924188824d0f1e1e9417982d8955b147428f911514ae2ab455c85a90c82199c55d4aad8c9216945565115813e14742908231046a2abc55c83110c92169412687910efe076c02b805b01ea043450f4aad8a3a146c02f906501ee03fc0818a1f15620e7c23486731575206e0e58a3f1552087455b809f0a3e1484104911510362ae41198aaf062226d41568aac9037147c290851d136e1744324881b137a2a94115822d155e295c18883f7049a26d4558878d205219cc3f28ab50b3a187a88acaa9156e28fc04f851d0a3e445c4f8911915721744324881b154a08b452b80d107ee29f488a890690371474290881aa233147428f89f1155208cc11a822f155e295c18880d113d229f448382ad023207e288bcab7147e446455c8233222d446604f851d0a4217443249119154a206e2d2861f10361f943bf878d03b6093c02b805f01ee03d452b51198456445e1788aaea22b047455851138a3614840d4511180ca03d2887c0390e550aae17b90110555392e14c8495052d02c601d83271c9602c2768c7211da1443672285f0a2171674884c5772192441e01c8bd4a20b0e5472a510380be1684832c24f1bd2076a62bd06518ae09f4677506584ee09d462549ff85fe066c83249fb8d0e09b24e8c041021a2742317c62f13f61064504462f882610944ff46018c5e0d9c20243478a160ed421e8601068e0faa7d0c50f1f4143fe1cc8589008e0d4a87ec4190a4d439e30c8fbd107942be2189068a01b011c2c4839906a13b666c08d2b0ca635fa768c5dd0b22086c3084ec799be329c3298cd89d1f22bc2e088908c731c5c7688ed91d1e00640148025003e3b1c25586c70e2e40347618638a01b1c5c814900c91930ce446487f29db33b64437508d8a1a143c7364ed9837606dc00b80231db206ec0db81b90e2e0c84110810f047d416e1b685ce9db33b641114e8f8e2e0c7c74784c6a04f163c2c986e6a03b00540634e8f8d8e1c5c2868ec31d1d3cfe14f8f37826a) (ReplayFast.packedGroup 6 0xa865968a69159622fc6f488d081670b8c10580cd061e000c056851b0a42072c11482ad20520c742cd82a105b208bc5548ab914ae23443c8878d0f1e1d0c3a787e50e92069452b8091155203ec056851d0a360fdc1008a1f024619b4017805900fe02cc1b683c108c10fde0f7811f156a2ac42ce864d07ee189417b80d28b371474290822d03f2044c88842d984e6000c88787710f1e1ddc3a68039019a0ab418e9029039602b4114830f054208bc2cd82010b4623445798aeb0c5e2bac2ce86430c12180c338910905b20db402383508c5f024428e851b0a421cb405983c1034a022c08f8ae70c9618bc1fb8a108e5b146c290862381ee06922d1ca5b14c6299c326824c8b3709cc88787710f1e1ddc3a2874d007207bc336859b14b6286c082824a8b37146c29081a5012202b428e851b01ee048c12580b3144a0f0402c807f0a870db423042a183f6447412340cd800602b40e580cd04420a84104839e8543072c00180ad0a3e14841108209061a0a8229fd10f0a23205445f42a18396000c05682a1161d13760de81dd1e6e159c01544638a3614840d342bf83be07ea066c003015a072c15f911301ee09cc1508af915760334887439f85da147c29082e505d626ca1aad085015d0b665548ae715d62b941bc910a857f072c00180ad15460a8628f851b20fe1c9a141c2f705e6269a04cc05b156d025e17889e8807b1dc43c7824e800b015c55b40038fd6072c13982d9000600f4019872b0ede1dc47328e510f1e02640028229149e447404b8a4c800b072c3f582d9000600f413980330e561dbc7328e510ee21e3c04c821d0009043628f851b0e4d001628f851b021a092c127830f0c8600143938b2c821b13ac26f80ff0216043411a822d04622b2458682a115fa22f4581410d8a3e146c5338a61000a09341878a690cd61c9a04cc077035e088c1108099021a0a0c88e81fc8507147428f851b0a422b2402d81db0a8a081415882b5161a0c34187824b049a03dc0858643073d043628e8521021a026c03680f501ee08ec11b824b06222c32086c51f0a42043453380ff06aa092c15882b5061e0c34586410d8a3a147c2ec85b50c82190c332824f01fe042c530409995b2447456b8e2b157a08e411d8ad114b20c4407f824a807b000c16c87eb039609cc01e822304420afc56c8a35021a026453382831592147428f851b0a4207bc58f857703861dbc3b88e510f1e0d5415882b5161a0c34187824d0c86195c1cfcf0d162d026628e852101310afe28e8521223a0afc56b8a31073e0264531439fa23a0a0c5628239073e2c2c3c682b51ca20d5215fc57703861dbc3b88e510f1e0afc511846314360a0c1aa8a21056a08e451344638a36118c321865700160f8c08890b288c70934188823d144d0afe2bb81c30ee21e3c28e8521073e137415f80998136026215fc57703861dc43c782bf08c6093226ec51d0a360f8c332811b08cd0afe2bb81c30ee21e3c15f824f08c7195c56a8a6105062b0a1cfc5d90a3a147c11d85b50c82190c332824d049e0afe07b82be807b000c3f58273007a0874527911d149a15dc0e1876f1cca025e04b822f1481025e2d081db00be08d451c403d80060b643f581cb04e608a401e87710f1e09cc04b80f7049e00f43b78e65000a28d4086c1191539025e139851d0a36118c1268643007a1dbc7328005146a2c9c3298655163e2c5c1cf8468800b190c28e851f0bc608bc32082350b3616a4002865314ca206c5634005958a206c531400384e61fac16c890713de000c10e8005012e0434126846384120c3c1888462821b19240868a32812f03dc04b824f0c9228ca231c51f0a420c3428d852103562a3201ec1af038a1cac0e1812b007a15dc2be89b6857f0c3c28d8521057e040c0d58a54857f146c29081ab152d025e07b811b012e093a086c51d0a36190c324864d012e11a41cf8b1a800b087413989ef000a025c126824f01fe042c530831104622c2204bc64f0c922c52002c27300661cac3bc87370eee1d143dd821d13de00141b68a1d012e043407b8111049e01fc324805914c9043613980330e561de439b851d0a36119c321810d0afa1e8a086cb1b0ce62caa04bc3c101820f74019851b0a42069454d8a8f0afa0c9a002c51d0a36148400283c1018211a4321824d061e06a454d85d11719001628e851b08c60afc230400384e61fac16c890713de072c11180030ede1ddc7328e510fca1eec3a280050a86160c01f8097021a14441bd853f07c6137229fcad50baa14fc396820714c22c240038ab7046e2b0a288c51d0a420c9c1e084dd0a2203dc07f810b14c2026c07a805700da2adc5614511849e01fc327800715aa175410344dd8a3a146c2308511057f190c07b824e821b01dc28e84b30a36129c1b683a3074e0f8c337846701ee0474088807f00b2295204bc543007e160c2f489ef021a0db450e8096821b0afc19385a30c9e04341f180c109b9168e15f851d0a36093c07b851109ba10742198a110c12281a288c51d0a360f8c23144dd8a3a148426e42bf8a3a146c29083c1021a093c07b8463057e137656a8a2f0baa14fc1038a61011e444215fc51d0a3610b420b842913f9043628e851b0a42190c327846115aa28bc2ea853f040e29840478099821a444204bc54306da0cec193846d0a06144440c85d50a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x33ea534c1b914d1348e2aa855d0b9d2e3613b8eda96f3131c1924b2d9b9e1bda595c0531f992ca603e8b6c964f409c1a64b25a0220bdc1524b218d7220dc2f6ce391b9e17b258fc04f15a92c6e0e5829e96333cfc14c4b17826a09ba58ac4c1118e3d7c40d4b138c92360a588c5dd042d2c3e0db81bb04412bf61008fff15f92c3635c8ff11f8d2c2e38b8ace961317046dc4b078d522ae2581c2771a492bf610081f90b5e379257dced71d652be60e5822895eb0e4c7a94af3826a0a1c1364aef826a0b32576c4c706392bae6978d8d0c9e36021b8c3710795275e5b689d719552b9e0ee81fc95cb03441fd4ae39a5e361c3268d8c95c301347364adf9a6a36443268d8a95bb129c27d4adb8b1a163c24f4ad988262bda56bce9915592b562c881d6954b0bdc5524ad3841e0b3a568c76720150a6e3e7879d0d720a94348825505352b3e36386ea959b112c565c6371ee12b261048240958f03c40154ac589ee101a561c1d304512b0679e86ea957f0b8c31c4abd8f2614a255dc51f0da638a41674ab98936130c7ad489d8aa2227255bce571bb92ad612881fe9563058c35e8077155f16f40ff4aad8a0214a24d9c2ed05ca26ca554cfe30f612a9e1d780d102fa3e941fd465f8cbe1af253fca7f19352a6e54d8a8f9c72373c5474a3983961f3c3ce8a390d720a9409f869104aa0a72552c15f20ee1d5c26d8dcf17112a8e0b582e70ef52a7665285331a992a6e41b87571dd52a6617783130ef61ebc26d8e22951f0bbc2f6c6f509b605fa2f5c5ed0bd61f82543c2e90ee628d253fcd2b0a6634d253cc2e71bda3f1253bce391b9e3e3c0c14a738e2a3b02526c3af06b22932537c5c50b923a22536caed163219345924a698abe06ec2b2906c94cf02dc05e802a94cb1044212898694c735f46c783c917ed29862c48e6c94bf348c15b8d6e921f10bc2158415121d297623685030f81296e44d889f005529665bc838094af186437b8ec92139295614f82970d0e09c2529c3052111294675a84ab0f95293e0ca819709ce4202526c6c50c323ed2525c6c70e161f8c2558e3494931abc1364a47898a110429b4a43828a419a520c4a90a6d28fe072863f081528f628b8dcf0fbe134c37a4a3b889214dc25484ad080e13dc0c84a398f9e1d6c3ce86bd02c20aa42de807703b207f40ff81cb055d28de70c8ed8920f1c7c7ce472f8e2e403a201c4e3080511c6156890683c706e40f1412f88e204ba317c3290e5d07162c9862e835f06bc0e247f780761fda40dc4c110351d660cf8758946b1b1417486f494671b347614a3184c63a12517c40b08120da4870473988e61ce2515c4fb0807029c201436b80d20e341b54a2782e61484366850f09f5289665a83111935288e180863894430be418e4a1f8982141473e4a1b86620cbc22480e5080d2866196832f098a116c80d49fd9b66352c3248db493e313e437549ef8a023c624dbc019004a0314065815788ae055a4dac6cd0dd5269e21e8157865a0cc40ab490783960802468c1cb053122fe30988bd8b7a19d240dc505093118be24a83528bbf16a42ef856c8a7f146c29081a489db132c26d8e9e89bf412c35e44b785f228aa144c41912c10a16026858f1ced0726318862b0ad9000e001892f039214fa141c23903fd0726187851b0a42069c14184b7000613b4275851f09be2a8c39382890dda18140e4804b050a032c04f82d0839312dc28d851f061e14840d38aa30e4e13ac26f82890dda18142ff84a7000607243388f75108e3f7c331866d04e62a1c53e8a99152e2a74547837914390a260e480f70a36147c1878521034e2a8c3938643050613b427582890c5e0b341688a7f046608c45438a9d14aa20662d287e580be41920e4c30f0a36147c29081a715461c9c32184b7000609cc27584df01920f0430286ed15360a4c14a8a7d14d615f40e48e450bed1cb60d88e2a8c5f13b427582cd04560b42231c01701950a0e18785210a3e0c34231830f05062a3225bc4b70a7f118c54444b7896e000c29084630e5a2a3225bc62f061e146c2908819096e0a1418784ed09d6147c290830d04620b4225bc30f0c5e09cc28f85210a7e28e451f830d096e08c411e82b10ede290c5278e510baa081229fc7e50a36148429f8819834e29523f5c68104bd14fe01c82730a3e1484395876f061a39947288231047a08dc158852b15022af456c853f0132288a3f2c51f0a4229f452b830d046208f411b82b1154e2ae4552852b0f121dfc29f8099143d18be3178463861e118a3d1c07f0e9b1d143bb472d85d62452317caa3019e18bc0928a8904e613ac26f872d0ce219ac3398a9b0dda2a7454c8293057a29f47228ef68e5b0c3c086462f947a000c54380fb11c9189627684eb1bf917c64ac82f31321168e47c882b11e9166e01c809106aa071a29fc1132225078e2ae81e3005511861068222873f1ba455686ec8507147c290839f012f0a0c04b89b487ef1cdc2f742a18ba217c2059c11f0cf5000e00180ad016603360e5822081670334187800304e6082c05981cb055a0fdc118822b04660a845548a5b157e14fc57943f788c22b82150c2a107ed118628e8521155e443c3b8878f11a2092c52e80f7020a03d40328a2685430c3c118822b04660c6415043f7863a29f4118822b0466443c52a8a7f0a222a7216cce65117d) (ReplayFast.packedGroup 6 0x1edc74582b105d63bac2e08eb3106e38e43cc81b500f30b7c3d585191e7201e403d817f09aa05a40b38ff906521cca775c36d13261c5429c8c59164e263c84889809d171edc17585191d16170479c86bd00ee20dc71c8fc502fe41944ad84d508923fe41ac89569d171b1c4c9895d0a121c5481a47b79d161b1c17582b11fe209543db911e9d17148c1758fdf14f23f143b38e390f9e1fb419c837f0d79397e21883389c6b143c7754cc18952101a65ac6b909db20dc6608840807b271c04a8519007a13b44ca8acb85d62a3c78c88370eae135426d86bd02c61bd41bb8ff689db32d401e8095159613b47454acb905609cc15882eb13f21fc45654cb5807a271c65a89951df2256a65ac82b007a0bac0bd830d196a0abc6438fc5173b38d449e4acb86722ab420784191306262c1da8aca8e0f1fa43c1403d8e2632ec36382af173a32ac321809506da03dc797803d0b7a0bac66187070cf619d42fc85ff1cbe0d44665837d16da07ac08a8c8f2206304201ec2730e2632ec3218cdd03ee07cc5b68c83006600f439550e189323d7c24d4fed9fda1eca64ccc9912bd3fbe79586bd09963fba836c50f0182183c8364fdf92ba24044ad4f198a322a3c17782cb106e1d5c0bf84d30d7a058c78c87669dd718146fa4e8ba24a253a6b7c209047d33066e78e7921c1326616a894e990f20ac4af4a7392a60b544a149c78a121c7c22f853a93831c5477540959382142470f8095111e271a50ec6a9118d271e15889791fbe2b42447c30703673adc2558a72812b27042848e1f012a254c77c8978812b27042848e1f05d603dc38a86c71d6e14e466184ab0e1208f4119823918223264647805f036602544a9888f12e605ac53c883520ed27064e38e8b1382265454d894a938327044e3830705d60abc65a49c79d16270415889c71fbe2b444ca49c789b23a2c4e0827301ee0c1c175808b193a24e40e58a1c93833a2c26c89c112b60b544a549c19382271c49c49c185d603dc6b789c112b638d47e24a1d996a31d45af80330e561ddc3a2807f00b601646438c0d03da08ec65f8a1d198135be22e8d6f1e5d44961758ffb04f23fc251fc361147d3a2e26c91251d1544ae4a78145132144a6661831119554496158912505623f7c3f84e718a1a130c7385127837a06ec16451258a52133488f500fa04e39b2745ce8b224a0b5453c8b7b00ee24ac71c900f0fda2ab44a251259d162e3449f511f9bb61d9c7efcb8d1fbd3a2e88f82e714f22dec74580771c7204fc3f683e5155a37644be900f126d447e88f8aad1bb225544ac86a9092d447e1399126a01f11448074f518a1a3d42778c6a91de12c1e2868b0689b325d426c911ea23b0b544a944d9a23a09cc89282b109b23764893cfdf0fe11366892897312ee1aa42868df509b2183c49844d98a1a1aa46fa85e912de2ab4280842b0fda1fbc3f88e390f5a1d6c0af813f093e0ccc1e584d91bb544968928dd90fda38e45bd8952a24b13b44a98b7b126238e44b989790fda1aa428686c7155a1bb4307896ea23b44744ba8dd90fda38e42768b7b12a6448e7878978a23f2e344a1511d92ea25cc28684ed12f236444984fd381ca3f4a88dc3811c43388475951138c1208a21c1c35908220e0a888c58f0b1a39f2887c0cf1c39442e024814ea213072c8764d6f897212ac2e68d6e9453021c090406f80de28a2870d0750de94326175877aa16711543944213842600aa417c69d105e170a727c16700be168412f8e4f03b5422618390828f6f05943db50858eae058a840c6a30d1d41b61da843f07dd419e18390aca0cb06040678126a097160c0e350259ba20efa7f1d0d7018d18ce5538633088e138c272840509721c227ecc4111fb113b61778a8f09da1fb47f182caa03f03041f9501b8b820d642368ff8a01f03040944a418a0e10ec5208e0aa01707dc6664215876e08542f34ff1854a1e7c73c876b1fe13fee35c8837108238e473c8ff19bb63f8e26685289fbf0bac4fc4fcd866a3f3206dc503066a170406d4fcd8a06120a7d2c2e715512aee55d84fa9f3b1a9c350856c8853214c3ea84289f1f1c7c223881c9eeb1dfc3a54f71898a110429a4f21844608842f48f2095771b4c55d82cf0bcb17941df4f5b8f8e0e0241dc335107510a621483af1ff53d4e03b81fc95532aa418948c78982231a781c3131e06057a79fc71f0e793cde4fc8ad09e330ddc3df462f83b618bc3c14f0d8d2201f47714d879e6a361a77bc8371d653bae1578cba9db71c7c84f4ed98e921d0276bc7b106252c861778b209d3f1c648104e778c6e19da41dccc510763332553c7190c66111c82e89c30a69128628c84a08c5b18b438c870889430ebc0688417154e05f425087c10ec9395e3038df48b0b16142e74e45875e2972721c7b113f31f3c3ad879d0d7a1ae40af8163054a0aa4340812d1c85271e17589c713f228e456849c79c6a2dea4e0c2eb138205ac53c8b7b138e1d9c83b87cf0f3a00c435e8eb305521526396805b0a91390e12f8e4f0e5938d651c876695831b1c3898ac11e5d38ae35386a11cc12e361758b8d1c470a0413c902502bd2e3635c8b8d1dc93866352860d0dd937b63d787b11bd31e643e7875b054a1ae413d815e9b231b1c389873c9b1b119c65e4d878dd61ba434f8de09adf022c1d448258d6e209432c4d2f84fa)) (q (ReplayFast.packedGroup 6 0x33ba820c27919f52b4e01582d715a5405e2ff90409b53143c3078df48ddf1bbc684857b1a051bbe2c1857d1b5118b636385091f861bac37786a11e7a18b27decdcf0de50bf617e86389f771c8c5bc4f7785fe0c82751c1731d453dae7bb856c9d470c146ff4cf59ed628d264ad0170e21241e22986050e3e142437586e7120e13d47de4adb8176030c015419383263a8c0cc421785f2085a546cadb093e126c1f484c31f752a2e5468a8b097d2b862c48ae098bb0acc15b8c948a2314440e34c5199c232ac3248ce29893312413e827f04ea3172624cc4904ee0a0467a4c49989209e4628515181fa2efa8a7c6830d160a723a6c0350e9a01fa3c5c7830f16076c0038206a29b13e40cc50df861618fc07990dea29738ac7e1514988b6451e2628534a1270bfc849505d82de064267bc71f20b9136e22484da98bf317c629827719ed317e13e827518bd37361b183a6851f0a3c6e651458c9a194c6e54ad7882a2b5a52bc41514ad450e0998178a28318641fe513f89fe14044be513d8a021e1289dc88105e221aa3a6c74d035d43360ce8e1e9f530c240b98fa91bf212f48665139860618e289bc47908e60552191c2ff064544d6343826aa267016401780f900fd44c677a88c695770c240b986d30a3e2aea6f8c1730da637c26b4c6a91e5133ee6b4827519f5375e19c8dd714690ff63e88dcf07f944be6408c37090231da892c2f9055d3f0e36385090e2a1ba2372c50d0d8e1b927c8c1330299318e187803c9477094415743fd9f220ff226dc0e31476067427184e7080e12ec0c8443f8c6e10fa0c1c4db0dea214442a87bf0ed613540c144db89b6134c719818293f31fb46e78a350fe20bb44fc4c4b88423f0c7084a7998c609fc6254a7785ce05ac53c817f154638e40858e1093d30bbc53b49e793d218644f34fc38fa238e47e14a3f947e1fb48924e279c4e3f127f8c4c7055d294638a8a5093670bac4d94a3b833a28ea201c4f70805133e1808ff086bf133c1af4fcf88463f3a26ec13509b9240e20e8902a1c705648714edf88223b7a7e0cfc10e1d44b61db85e6965b1864596512588420ce288fc63f1fd53bae210911f0a4e0b8c3f687111c721f443098eeaa1a33e34868512188660ce288fc4210a4e28fc3f6510f8c7a10327f5c3071fd543463f68526a123077c0ff50658d9a0b3a81ac331065a0fc25d9cbb3020a308a816c6cd21a1408e23c847704d93fee3ab875b1c723f7e3f88fde9fe31c6c8164fe59cf21dac7efc529099a05fa7dec59307d528fe71c80d103011d8e2228a3e86e744943b183729f2b0bac1894f8588ea408a7acc605089e0faa7a7c4770d5910fe072843f1c9f0ed4204482f8c1e1bb23fac69b0d711d8e17587f5062620bc2948339099a195c3b18dda905f1fb43f88e390f321f3c7e3818105521af416f805f0b4244843d343739ff60bac7f886810a32393c2948dd9067213342648ddb0ece1f3c3df86bd06e615cc2cf882e9c9f0bac3f687f11c721e643e78fc71bb606041548e4f0d79120e27f84829e4b1afc3764eed876a10f41f74ac78a3a3bb2075c0eb158d3bde25c80749dd710847e147a58f4a1df2757c63f1d3b0ed421c8fe49d170c1c3f14e718842140429387ed1c72400a6f2c56d1c263aba64cc3b5087a3e125c6c11d0cf92cee1b08fd295af18647de884884270b5c1094a398c32259241dc60f01822be2013c017004e053216dc90515a10a2611d81fe82fb2cec0af405d827e2b5a01ec03d05b6143c144896b00ba387c62c84551d3a258438a8729095217044b6896708da146417b86bd1ff23cac41b835909b638e40c1910f12c9017601e8969107600f44b4828912d60b6c51c89671dd237643f687f10f9e1d6c7598e3908da03dc28c896108a2022c0be8b8d12ca107c02e8b62971b114451f417d82d605f406790ca947300f44b58889110a217c480896090bf143c228808b092e0cfc34f83a50b8e3e547ff428985b600f44e38969051220ee415896c8513271c4b4845711122214389885f1fc233544b285cd05110b6e01e851912c60b6c4b68a39171a142470f89610b82109c41e896508921ca441d8966907b109c41e8619075e0d643e98fb509a61efa5cec6911ea128e601e82db12da28e45c6c82b12d11f1624d849f0986395216dc03d12c61b1c16d85091472387c38a89610a7214ec2e0842712ce1124281833501b6259434883af06b21b942f487c485b700f44b18969155a1fb471c8b8d12d62e7464c8967007a2ab43f887cf14863acc23682b10eb61fb407b85191e8a01760af814305b61e9c3a187df00ba01fa64ccaad0fe21d6c3e7815f027e26fc7388960973b38e47e38950971b00f45c68f0f12a12e367848fc49597163c7364a8f8e261b1c7924a39807a271c4b549c1809e05523dbc4491eb1161673281da838b15f40e140958ffe01ee2c28de50dc901e602881c4807b00f403d809513822e344a7403d812a00f403d87b71382265c2e088b105d609cc158893d14721d9c03c49c18a322b2a3dbc7b700f600f404a87ab138232623dbc07b007a02543db89c112be0b9c5ce8b7a93832a3c77b47b792ba3be44cb407b807a025403d89c10f6e2e344a547b792021eda3edc3391e9e1fc23dbcb8d12991eae4ae82d512991cce34d87da836b1ecc0b3ce79067101ee01e809504e6) (ReplayFast.packedGroup 6 0x3c9c42888550eb639e44d18dd902be397c4958937027e0f9449849c98c323ef239dc73b019224e449d893d13922a8449590bd125e377477489369bbb11cc28782d5125a1b340b98ddf158e0b8c8c585d7126a10644984aa1927a2724302850f15421c844978ddd1bea37c44964e3b9c7624c26f8ca3510aa39e42878dd71bb224dc376849709f224c40c8841901c624d26eec6910d523e2c49b4aa18c0a21bc439850f0dd6115c302850f09ea1b241f5867d0cf216242ef49c99392413c4d049c9895a143c4e48721125e0bb44fc85291bb2132c49b86f51497241442849c99e521a4435c88371b9e3c9c5d0892c93473774793473b819224e449d893d0e7626868ae892c8e7724cc28086c505e641a42098425126a2cec49840c980f6032475f893b133e067439d84db13423164391892f126a24f430c82ed15f526860ce899f0e76136c8ae8935083624d4496893d149a24ca4cfc19d14a11cbe0ce915c8dcb1c8c19246118b823caa064c0c90e461c7c38a892f11ca24ec49e836f84921442064c07b02f61424064892f0eb2463472e873b0a7212b4752836f19ee24dc49a893d125a11b428a835906eb3fdc793436f91ca1cec7cc893a8193032447241b385da3b1451e875681930dbc49d8f05036624c449e807d01920bb479c8757147a16f4818436f90de21cc18782490a2224f4363830b0e1a292c8a5899e80f701ec48a836f061e2e6426081a10c221424439886f12560b6c843893d0e5e24b21b7c07b122a24bc0d1836f0dca24dc1ba871513410dd62368509229224c43218519133a170449e8f391ff202541ac8375126a11246dc46e5925e268426081a3125e142438a86e52292207422a8b1510de24ac16a892d060e45621b7c93b125e24541b789a1933a24f21b7c5090e3e0dba4cfc2af1ce526761758a9b1df23cda4cdced702c523fe38a8ace902b09241768b2d1dfd1ede2bb881517a914461768a871be10dbe7978f1c80f7142439d836d00f6271c28889a113361edc4ce88ff1346267c391836f125d267e28b873b0a76112441e899e91ff142438a809519b91ede4e389a10e7631643918715125e0dbc4d14511807a1c8c29c8b7886df3acc41b8dcf0fa20bb457d8aa7147a184c4cf83570f6d032676288e480f701ec39185090192060e511893c819324547c68ef9106e40dc496407b8e760db4284892f00f623fc38f90511e3614ec5508f93019246543668bcf04e63a543758b270cca19bc6658ce319ba32ac1be836f0aea00ec1888cbb16da0a4c0f58c83191e144449e8183122923fe48a88ff11ca3e348c848ff91fe3e644e451959fe232ea7c9c30d1366330a03dc73b0a121c5429d807b19ba3e4c2e0893a9f273adc797c4ab1e5d025636380949ce739cc0a88c64954f0d6420d86191f2518460d18611154d464e38f8ea895f72bec37b505389ee0faa6eed0531bb93a4674882a49eab1af47aa81628c671c6431951918eae3b12808d0110551462e19c8de98fda37a43f84df19c860c4a0cac1731d720c2425e8df103291cee39d8930a0ef03cc529473ba0ee39ec262873b0a12291c70f918a902b2054396518b9d6e24cc497893511ca24f41248a87153224b448a8a53019e0bb452b50779e0a24ea39dc73b126137be26a87be954f319c0d147ff91961f6203dc6c70ffe142475a904d095623ec334807a933726842e0899a8367142455389351e0a24c4472807d1e5a239418781a3122a06cc06882e31bdd1b9628485351d6e1aa43728a1d029639f40d183db08b63ff252cc33508220d6452c4b15805200640a68b149be7143c6f9428f8d0e0a3a314c6290bcd1b9635486e49f6711441f74edf866a3b7a0a9c16b20ed010e02181529ce7462c49543038606133c73984f91f65463e012802902f23e12697c6a90a1a0f9424f87c51ffa34bc14e518d833e24527d4cfa90ff93c6e29c8f1b1039213628686c71099462e0a28936a313131c18a8538a30f0f7457a47eb8a162332096c12d0fd5461640a8098a307011c7fe518199ae0df4663517f86da023239ac68d04dd1a06096868104f61cd2721cded1c8545f630389b4a0870c4c82187b0a2f703b4407515f85ce05ac8af4dab973e0df46d551798b060cec3dec7bd035d233602988cc8e7b1c8439e51779ec612fa1ffc359083a0ffa8bac7211e5145ce2108dd6836b06d41894b1d8c92194c58e51718a1e183c4da516f834e00f28b6c0e101ae435c4188120a153066c18e42c7858a0b1a7e0d0a91f811f0e0cf87c2a2d71c8c29d4e5d833e39728b4c50d09f5459e2848536a2cb0b24167817513f5458e30790baa2c3179c7ce515f828a41da8aec0e114a53b5e3ad8ed69fab3a7411e8e029c7713dc2738451068602fc1f64c358a1e183c7ea49d987ba27623fec1730da60c2416745459cca394471d85450ff92ce661a8c2f06fa2d2a01ac0351671456e18580f30e2213d427c840d097606628acc71514953b2e076823121851846354850d0e46287440e8a1f0dce1ba40a5858f07b61b2c1a88ecb0c21074610081ff03a2077410942d3837a06ec1694ae586b22b9269ec47704dd2b9628a86b9106e1f443ef84d115c934ee5df80f916b134e669c8d3d0c8a34ea812d02509f5455e0dc81bb0485455621a85c11a95454e0b881909a5f00541384a7994f20a046974cef84fe))) (q (q (ReplayFast.packedGroup 6 0x2354046817b063601ec2b1c5090d9a3cfa2aec509034614ea18dc08d0ac6235478780d191aa157417e888911aa157417e808d02f60c6c01e801f004a03d444b885b01a20c1c1758c0c8abb02342ae85638fa6229a2aec31b11aa225c2b1855d113e0594447864110ca22bc44488b70e46268a432c08d112e0bac6ed8e390eda1ebc42b8865133a2382432c30f007a429c5d28864911f0c6c44788d491af12ac47d431b811a2354576831b14ba229c175889f02ca376c3b3879d054a095483380c886372bb452e831b11aa02340bd88d911ba238444f816514323c6446b48d98ac615743208aed14ba0c6c46a808d112e236430c88b691b305ec58a88df165214cc56c8a1911b12ca60bd8a191a46435446c4b1585de429c42a876b114e227c0b2817e95db0c6c4444a199432068a56cc36d083617046918db494bb0c6c04688c582f638ea18dc31b0ac6157446a82fd0c8222bc45b88d5112e186404682f905ee369a18dc31906361c8c2b1855d11aa0bf4320808d112e231446f88dd0c320bdc6b948c591aa023417e87d3905622da17ac2eb147d0236046888105ea23143e9886a918b21ac0b9889e8fa73a8c46243838fa6214455342f590d60bd4046888114ba0e0c3668173061e41645cc4a5d8706266617d8aec91b73a646ec42f590d60bd446ac08d110122ee09f815e85eb0bd41c1c50d1d4d0bd617a88b70706225c00c8029004a007c444889514b62b643fac7f10f9e1fd44fc449d8d7212740af48b9846a1ff217ac2f510e5227e28d833108ea14244cc487980ee16f478a48639fb21f4467d44a1835a294a23ec0c122c50e0e1988475144d0bd63698ea50612420a062c1a10a71023617a8897011a0314457841f1c2238e46e78383116e44e47e3886a87071b147cf40c5914e0234457889705ea031404685630aba0e0c3208f3711b61c8c30c8ef919c6067c45d438385ea0ac41c140c5811a0bd406288968707142428d87591f25031600c847b0052053c062851b056214243918383112a11f42628a191cba216c77f886b231e1afc250447d865a348c4488e8f1e2d0e0e00c801f1bee348c4488e8f083636e422a838310b503161968503112a1c8c6fb8d231d1e31ac23e8db0811b031404688a69003130c0abc50d065a00640148b150931023617a82b1065a006419885670052009400f880109fa140427f8157112a296c42d8f590e4222440468d6900fa09bc0a68879171609dc5a8480185ea225c400885b0842149c3f68e391e5e21ac716886290030cb444f88011121227e44f88b721fa1fb471c82b1099e13e44ff8eff10d644ec0bf489f88323ca20abc50102ae2252181c71b0605218e89c88b6818b0bd48508f850032007c04680c5113e0bd439288631172067c43548b98032007c046832d0052009429c889114b6216c19a807d16c1218e45c88d510c6067c594489f85ea146c158889702f639cc0d080c51e6e227c284918e913f1afc363889514ba227a739c2f50e4a14e45bc82f498e712ac1808e9e974b092418942f585ea222444b8ba51e763ebc2b3856b0aba155476b889f18e6175c44a87131ce61404209886e9daf148c76b4f3b898a130c7d780190052009400f8a5b1daf13fc76b8e2d10821ae445b87130d22427c4394c73865a0cbc45b8c7305d23fbc22e8f3a9f5f3c144534c7390b645cc45b4ba59112225c5d288af083e0b9419c918b0fda1fc443c87990f9e1d6c15486bd02c607642de807710e6072c0fe4ba585ea2e9450c88a6974b22245d288a7115e216c1248a87116e3f0c34882e515512e9617a8ba5113e22bc42d84c31baa1fc43e7832d0a1a3eba5d2c889112e13fc457885b083e092429387f90f6a0b941894b2385ca31ca58acba51cf90bd617a8b15114e22bc4808890962b0bd444b8b151a46145438a88911d1e0d645918ff89e6f0cb400c80291036287c5d2c6a902992c5617a88af1112225c45b82e90c322bec4484383811a01f45d242f59112225c79b82f5018a2c541c142f585620bd428d8fbc85eb22dc51a88550ed63afc17a886a9f7b3afc2848f938d8e463a58ac32d143e1aa458a40c5865a0064198802501893cde44888a71e6e225c4448ad90fda38e47c98eff10d60b9c0bf4f9395b21fb46e78a351e5a22da79bc895112e222445384190562375c45b851f0a1e1b1c79b4f8b833a42ca71dc523034d114e3488ee287db108c2e083591c750316283845307d603141f64f85865a0cbc81f40c58c12031279bcf2d231d32be62e8cae9e5f05ac8014cfb8fda2b62677ccef19f53ca68388f269dff05ac4354a5d875e05ac28a850314ba12843b282f510c91d761748efe870700640148025003e296c42d889511223b1403e83350eba1f241c14f1fa092337277fc6c50c321be2639c16b18e53b5e73c8dd9114d3a9e3668ea58a4205cc7c24e9789e213ac25f49f189ce27c2739c50d1d4e39f4196856c9c7f143473e45358a1214d2313c3f50baa189a71dcfcf1e2937c607d8b309bbf2d5c15b8b5a87f70d6419a83af07063c7c1fd4ddd82be3a5c2944aa18d8a38fa4d1c61919c521be34890628e7724f439d80c9134624bc49c886f13430bcc4d0486f90de21cc07082ff22ba27fc85e83ab125a139c2568f270d8a45b442a89371cf22a0c27f8933215e38ea4d1c2ed0e76032449c915d125a) (ReplayFast.packedGroup 6 0x1b8c36e8015051a02ac0cd854504b205e22a4c4e9077e112c33d8403024515161878a5d0ffe2e6225bc2890e420c3c15686a9156d0a2639080c51fc21b9c25b80531ffa3d3422e808b0f020ab41448122896f1c8437385ff036e03141878549163e0a441928545096e1aee5cc89cd0391167e36682d08a8b1c843738549163e0a4419290290bfe06dc187854503be3cd47618b988a931c8407784848a8b0cbc198807b089641aa231c37d0a91031639084630a8a06dc74d830f173214344e68873018a171479886ea8a8b07cc19244638a8a02ac231859f0e423a6c26382ad03da07dc4e68129062a230434bc1c9048115160558721061e190c07b8325173221cc28689cd0d2e044c0f782539a3e34d46158d1704a615143c644638e420c3c2318325136e04645cc850d139a1a5e74d85c503f206e479890d288c7167c34b86610bf2181420287211d36131c2e289cd08c615b2202c32f0662101403d46978b3e1c8437384c7055a094428689cd136a1bac13584f518be12541f58e868b3f1c84337844b00f61a5c19281f30e420c9426386e71d361434354859f0dd51a5e33787210dce112c03d8e9b061e2e6428686a90dd603142cfc8c11d8d03160db8ec6815702ac76e82ad018a3b72055c6bb0156068449c40c59fe21c8435d80c5015624e225bcbf50cf512166338b788657131c80c40ab8156066c25b86051446273c055819b096e31543488a230bd206ec390850113960cac41588b71322167c29387ed0fde1fc471c87ad0eb63f1c4af86cd1d26138c34b898b08962cec3008fb712f23cc425c84851b6244aa34bc3af079612040af459f884a104c4bc8b3b13150cae491846d10ce140428986970a521a4c7a287ed0fde1fc43ef87ad0f9e1d6c35e8f5502be167c48e832b09022cec1e584131241272e28086bb0156066c25b8c550d22288c30287210a1a27347498b11139634bc09f8e8d123238b44944e8d90563a344af4c55896e288c30280ab033624444e7c91f1056260a488c501157912de05586bb0e421b9c3488911081e115c25b49118e421aec0dd830f0cf219f44e785e31d362e6443989cd0ad902ae35d8721064202ac48882330cf1244622b840f0e421b9c34884b79266085e3c98af681571c8419083250d7618142fc84b7042e0294055812508ba131c156850d13961b744884bf5823e07fa55bcb99064927ce36682630d42453c3474911802602a467d8a5d21c11aee10489110e4206ec51186bb05c60c8455b86070dce3fc44e686a513e607cc4d749f38e42181c37386a5139a27ca55bc7210c0e1b9c80b86a1052627ce83f811d13e619e235dc9110d76131a4f9c1bb03911aee48887210c0e1b9c34881bb018a273435486a514761aec2de89af839219d235dc9f3135e1aea4f9c9af12b52446390860703760c7c19281a1033608cc10686790cea047422b845d08963a6c03d8911139a17142b646bb8d7613b44af491183761c84303831f046619d483f82e300f61c8474d85bd1446181c37386910396171479a873d09fa244462a89af956e1aea488c911135e27ca488cfa312212ca62d48b28939f19e42d4867c939b1434364869f0dd1272e67d80210026143487880ef09863ff2460c1bd17ea2302488c9cd139e24444e541c98c6e01ec0e44ec98c0e43b2231c02308c526be4fb860b135d391628a8e44902f112c40b4ec78b8a3cd262ac94f1df2245a581cb0318a93ae6010801501953a9623991689d3f03b41d54a2981c228a2747c72318b139f62868f4d0ffe39f2745c10b01fe2eca739c64110c9396e67d8f91211d38ee31d86b11fd5235e46b8eb49bb71eec4284db580424072657c4f909ce42da649c2c9212e0b3a417c50f105d31766578c5d056a324a6d8c2630d1d22ee14086b8825b04b439682a68f771d6c45d829a864f15ec3dd83269b4f191c3278ca49433054450c8298908b287c42288c693b30c244ec42a18c8a0a82193c57b00760c9a59fcda70206042c59f4da796b204046054d7399422d8c0828bc49ad3143c1f74549805e1522523c509148d1b4636786d11cc2433a69ec1b903760902691c0111f5533ee0098f8099ef05144b34cefa22219d466bc5890b0e39f2635c1311d2d2fd60138c5e97e300c434045dd88f234f223ac1bb08ee11d42ee4b8b927a0bdc48a45dd8bba3c425a8cf75222d2ca62da81fa938311cc23c89c0962b011c5654aed8aee16842e14add80b203fc03f4ad988f2442a52ec4a515b929665f98bf507862fc2526d04119dd286e39b85f48bab0db47fe42078baa024c04c8e5b040d286609a814e93b305cc80249a78ae2167415e8f870b85268e3698e8a913f00fc44f49118a062962314c6d10c51238601f9178867b160c19e4317862e4622096c27b025900d603b803491bf04444ec48dd8a1233da46cca1b00f5100e27784028bcb02ac2f2435f934e01ea195c32b06bd20f628b883c91ab105452648138182444a3fbc5091e7d0cf601f833c87ff1bcc76483fe8f6709248648313099a1ecc73c90448f771eec40985f48f7315d41e487f70ca61ee42fb489f8b0643040d74897809a0a141f490db1ff9223e209891090cb3b1c43286490c9a335a432cca50c8a328a3e9c0e1048d1bee75c84bd1d010c6e31f915a81a30c2c31f80f31f82456c37d8c94811b12e47b0407b81a2)) (q (ReplayFast.packedGroup 6 0x65a35dc6bb1d011c9636387108e3b23ec2fe8ed28e1f0c2c123470d8e1e1c3425e914c8d770c2425e8f8287c30f541f084fa8d6718fc03d8e608d2f139c0c845f18c06172433e456386fe058a29ec5630191114e33b85330ce90ffe0ef869687631e6474843818ffa1bec11a84a0865714542e0841b1d660d6441b8ff90fa21d82191c07d1ec90c861dd85e684c31acc6fa41578762088a04ac1570642067c04a8725098e0c8a04ac15706421d644c8819f012a25f44c787c30e4614244ac904d12e6235413089848643055c391878d0656256217dc65319990a0e220853c84c3067c17f80f3149d055e14186cd131a0254190817305f60b3412a826102ad0c8614182fd132215244c6431589c613d4374428392b202544be898d062a02ac47982831ba50c564c6809512fa263c54182838fda38e46e7889922720c820e8c2ff1ddd02560e880950e4645c4064409583a2241c14181d10a0e27d41c08e7b13d617043918e8f062a23cc207843b00fa27b466e8f15012a1f1c1c189f687030a0c0e881a111e61c8c6fb8f9913d507461e081d113190a6e17b87bb15a10a0e1c08fbb07020a0c0cf829b120e3be44dc429b87020a6c1418907142d0e061e081d1053628541418a1322ea1a447a1429b85060a6c3ac871d070206846fb83ff0e3a31cc75443ff91e6280c03e84531f850e066fb85070a763164828843b11e626e45018a0d12063cba14dc283078207447998a1285070a0c064829a86433f1c49142d38c320ffa14dc283078207444e242838dc60f040e882d30536285426383c10be239ec1908a05141e3acc2e0851508360d6441f8ff90f92072c1c08283155517c60cf89bb05e23f1c238c7bb0ecd0a6e26382d308e20f040e882d3053617c42fcc2ff063917c60cf84c708e33be486382f31bb50a6e26f8f271e860bcc2de85c110a21a4450084c7039611c414d808914310b4e16983c103a217c4391850702a20ac430786e70dd644d43648f7318bd17c68278a1485a70f040e889df13c23c9c179885110aa1f3c3b58fc5134a067c73d8eb313a507464be82d303a10f1e8038dd485a70b4c49183c7144617c2169c2d3131e1aec4b382e50bf21fe43da8313126e092416a88f3107625222fccdd51cbe0ce42fc88f28d7744e42f845f9883e1aec4b945f193220b4c4c782b10be23c9c2fc885512ce39e46ea88f31e4e21443ce87cf09be3acc15485bd12e6076404584c703fd0f1e1e3896685a71ef44b382d3124617e479689908bf30b94362904f067a17e44a447bd8f1a44e44c882b10be213b435c869122e91e364918ef9144626423c0c20d22591dce0828c9a8dc7143c3078b0a8dbb030c561440d881a01ea359ce31044517fe1ee82288bf324dc41d88f28a8b0bb42a241d183a225f44b389590bf2263c2ff86b312451aee75889848d673a8c49b45ff85d61ecc479847d126d17e62fc8f0f132117e6302850f05da37d43488cb485a720ac799899083a325644be85f903a21aca130c7ed0fe21e643e7875b098e17fa0e8c2fb0d9a05cc166826105a625f42878ea7205a26640cd88f3131e37543f887cf0eb61af40b185bd00ee131c0e846b385fa15244c845f992b21b3481682fd132215240b982fb059a09547f885f9033623cc4c78dd50fda1fc43cc87cf0eb617fe0b182a70d7a01dc0ec8aae8bf30bec18e45499056248a19ecb9b067a214442a875b1cf2058c08583388a8b0cf418984cb1fd912de6ea8e0f174912160cf8f76878f0c3c4628a77007a23ca19ec77317350c8652083210c6e285a190c507087614dc2548e1d1cf628141da85c10642136c4dd8e8f00790c86479807d086a2d8c6668fad21fe3dfa18ac50922d50b0e0d090fa8513141c56342838f7a0cf212cc81b07ba2072129c4e31f7d075e2258e7682af44fc29440c5878e2962059c6830d6502ae05980ab20f21c843038225018a043c5c681f3061e190c07b81e904a5031605980ab20f21c8430386e70b2a06dc19284c703e627344d740b38e4203140ab80b3009609641568325023a04640eb425995aa1f6437341d78cfa19ec80a82ad050640a20c7c05b0b422022059c721018a02cc26389cd055a09440ab8fe11d0e317c75c826c82af031439081d704b212144e680b315e60ab412888c119f635c4352848f02ae063c36e8f35051219d409885b520c207f20c7c72103ae09640628485139a02cc579825115fe35c424781570d4a0ab467d88c10a1a11cc7f086eb0bf2205c79883bf1cb613ec0088015010e07f42a3815d0336063c19042898dba3cd433a85b30b623a5a059c0b30649096612c80ab03ae1c840628fe1090a273414482c3062a02ce18f81fb040208e40594315862a28ec62f826d04d604ec83242c38e42075c0628fe104b2121414488c1139a14342fc85ff064a0c8451d8c5f216a09b413582c30042005401486cd21c2205c1df8a5c851327345198d2e84b3075c06287210cea19f4225807b090a14344da86e70a1a273435286a90dd623041358f3518be28ec59441d7818a1c8418781b70512165412c86750d7603143908259051219d42ca84b703ae0114190823d024109661448595096e075c0228019036e031439085f904b20c9409484c703ca19944e68e7d0ada0a3625484ab0b75096639080c51fc20a242ca84b703ae004c02285f90a92) (q (ReplayFast.packedGroup 6 0x1a4412b904f1a5223e477186b902163aaa776c6bf0d2222044af8f3521d6171481e4d6d84a21f0c6b6895b1cc644e476fd04f1329398e84389249adb131c28682510f8635b473189dba10e143482788d31dbe44e44cb89db12f13b7e4698927123a276e6ea84c313b5398e827908711f244e44714d6d91d225746ea89010fe2398c4a949b18a024312242c485136134866908d6c9db7253c84389289daf13fc4a789970d3610dc8314ed1878e20ac4cb4ecb9df22652763c95f12b63ae641589189d53008c00b81b703762c3c06386090445324e216843713012bce05e814d151917fe1ed85fe95a705dc0108c9280371a2c5794013804a006c009802115a5312e4c48927189623da749c41f086e23c23e1c2f90f852176879885d21e11f0e263850d0d9a0ab43e18e931bea20bc75c8ed11d513ae63668eb9141e012482b4eb98a1a37d454690568f871b3434f87c29d5343bc0e687c51f223ee2466c8cd20ad2b4e8938ad29d3f01ec07282a09d1f1b3482c4b49845208940ea8b488543155415047078d621abc6f086c7217220bc38087069d1b06f4789415782ae08a2743c2ff1c1d3a0e3228d4e9d032db46558105179d37ce85f8ab09927083c6494ad5886217043c249ff83960a723cbce5515a904b63cb877f025927de0cd82ff217a27dc4ff49ed83be08bc4f6443f887e37ca19ec2ed067939f62fb90e29cdf17dc8724b0b805e2c2a460c56b118126e628089b8864710d4191432787920c9a076c0f300f603b20e9c1d3053e01241104e63898624126f9c6050a1e3dbc21e8df31e023d1a701c3b50872380c7cd8f46971b182406084571719398611e86769cb703cc4784e59834e330a728c63f131133be2408c9e93ef139c25689f68e37077c0fe44cf82f645ba180c635060234f438d8635099e0c0481086d109ca33ba727c30b0c7e03cc7e04e378d36259a631cc6312c138ce1839100978727445e749b38a3238cc7e340979366025a5e0c613065528e651c896a86eb145c1ba44f389e601ba5aecc9d178604145af477396ba1dcc5e04e1d8a2a406a707d0c31d3d37f612488e49be3108c8a04dcd8a063b7a6d8c10302122cba6b8c107175934ee019837f0f461882677c4ab19dd244e3f389129a5f05241f24cfb8312069a039c073112d26de79a868f1bc11c760ac905c8bef0cbc19889b68be7183438e45418be615042fb461f8ba2187a66bc4bd1ded326e08c90b098e70cfc71b4c678b42001c0ed481f8d8e42e2235c36d08d5019e033881e98b3398c88b4c5589ce414a5fac4e51f612e362738fdc88ff13d46b4440d87b211fa150c56706621acc20640b5816a0a825bcc52122ed2cee7b1819896530df456e4b1f8096014c1f84b1b81ea39bc03580f496230db4232440d865e103257fc36d06a12bb607d9102921b00cc1aa8620911f24cc2098934900f0e4c72a48058aee16845768805100e39943b881db00022f523f3c88f1219170e2d085c30fce1e2a2bac00700fd02c604880fd06f20f142ba80b08e8f2bfc3a34b0b812203e40574aff9ca214aa577c5a700c6076a51cca3912d92b3656682e505da257a566c95105e625b2141c4c50505202e56680e50c6e202c27184a91e392aae48f891d066a248a0e0c1c109f5283e0a68f9115dd283609a8e8293cf09ec15242cb85ee0b2a4f2c473141d272e1c185c11eb523464f389e48fc3384c555465d85fe42a21c2c13121e10b4e2e0843505a60e0c1ac865d0f8e03fc1c2419382b205bc0c947c38412272a3dec1cb14190a8e71d86cd041237841514781873e37fa2cec6f70d861b042ce87e10efa0aa43c081da88c31b7c2308f9c842b1f0c71d850f1bc637d471582151f390a8e3de8df483f723440fd825503b20a8a57ec50f0c0a37cc74e8eed1fb61bb23c0c06314791c1e3c08f9c8c3f16940ed87070c3d2b567fe8228958f115c302867695871c7c223855c956f17f46f08fff1b992a9e20d865c94331d7c0af465d8b821972506ca1916351da650687688cbb186432e88210fa2373c5534aaf9e6a27aa555d055059d29763ea8848934f19144d34a2f85ee404236bc405145d085636b82148fbb153c3ee42a18ae20a82460c32f1181235e38a88d68c4300cc31046d58daa36c2527c577220d259e04a8966946301348c3440389d2100a50dc7d915f9084e89382128c5b1c4c3164a178492410a50ac1bb1d95284e8238d3b01fe37c2507cdd11fc528363ea89d2940b1abc72c4a0386161b42500ca1b0ef127de07089b522d927d666b85ce93a70ebc4e948c18aaa159c460470d861618d4070870c93db3a24388484d8e2621323f1c32f06621032368c6d10fc50e060d6838093d7378477849e19e6a1fda144cff505ae0a224efc8d1105e06f479a47b385d61eca4e9c4111ef5272e164909b059d271674286b29377384c7b549b9882642947e58526936f101c03d49b5837206ec11f49a5895a064234bc6970a6d0fee20883fa93331a4476d4937895a3e0a06cc07b01b10e7e27384f9073d240e30390ba918b109479448c183920cc4785807a913313cc0cc484b8d7e212a433c43b1c15205e0e59056901303cc72747ff82e60c146fe47fd88aa407a3ecc1b9036e07e23e1c6a114611ef671591608f1b3784884426d9bce09b23b0c30b0eb2430c03d8e9e8eb30c2c18d80f3097a) (ReplayFast.packedGroup 6 0xbd614d80c91272060c47280f314a624b479382f310aa39e46e98cc3224224cc7ea89308537032449c818311ca0a6c499842d15ee1fb46e782f5125e0c0449e8f27105624b448a817321250c0617a8717125d0bd6064829b1266060c18782f50e4e0c043ac8914860324ec6fe80c9127223942168af705f31fe43da8f9485eb032449c88e5053624cc2168af70fda373c71c8713127a375c49682f51d9e245217ad07703050a6e14d843f03050a6e14d88e5019224e417a893122421fc43e78eb312750bd606489390306239474e86130a1e380c2f48605127610dc6fe88c885370a6c49880c9127224bc0c18717127a20ac81c89148537032449c88d311c9094686f87590a66393a0c1c0c9126a239449c829b125e060c48a8a3f14462e2a0c1c29b125e060c47289351272108414d82f5127607ec30c82f9125a294c067825085f30bcc59687ed1ba90bd649c887305ea24b417c893d1e4e059e0b3885485f324bc1808b9906050bd649c83390fe21d6c3e787ed0f320ac435e86b902c6057c09687a705620b7214dc93511ca24e421082f5122a0a6c49e83390fda1e646e78b9b1e4e0bb435f892d02e60c14748429b91ca24d449c82f5122a3cb44728939053612dc49d429b91ca24d449c82f5122a0c3c172892d094222e418781ad0df507ee0fd8b9884a310841fe8e1083f724e447281fb1266374c3f887cf0eb6057c46986b9027e2e7449841fb91ca24e446985d7126102ae05580d883c7143470c41d38f5625aa05cc0b9077235a20cfc1771a9635543238d5682ef05dc328864b1ab905de7418d4c81b327f432786551b8902ae32686571b75025604a80fb02062fca04acc2902122eba02ec19f0156036402e817712b602541288a2303f626520bbc0d900ba0bf45168925132a0254128829a812b025406c805d1296256c76f80d900ba44e4731409580ba03644a582fd132a28b4492817708fa02520bbc69b202503660cf825103421b9202ec17701b201740cf82510cba074c41581d303f624620e9c92912be0bc4305417781b2094436387171d86025431c82e31bb21eec3f840d994460c64291819f129e17e42d1405d83a6143402e8a2d0d9a0bf418c8523033e09442d186a91de23a346d48ab90c1a052c0a48e8f14420be485680d902ee098c1458d6f20ae078c08e85f7155d074e02e8a2d05fa0c6429182510b461cf417c8209215a420c13086df03a61ef22d1c7e10b45017617e831904a2253c3ec80950d5236a44c1805d160d1f6612890011bb111f63668273033e094423e8e8f05f21f62107c177041e167a3ecc20902ea4594366850d04e637d46948af3119a283a18cc19f063217e60cd85f88dc7413c4ae431990421f6418c86e31d711f6641589268633208418c8901098f20ac48e431990421bc4139819f04a2022c3ec84c71dd2025440084c310be0c6434889ef139d0c6628686cd0dd20c6442e48219446067c4108ee9012a175c28684c313ba260a410c99712f22b5475984c90a0220dc4c18ed520da262a178c2f305e224a23e1c95d08562552391c41513921864410865881b3039406c460b8f761d9c7ef45a3922e252c305894e890b44d4756826a88e3241c2609192863f14346c3431d89e213ac8378f3484f7008c00b80c7161d069679a90f6833f09440d28723063e0b8c18e819f0b46288c2388d3504f6238c4fb87230a121f0c24286071e0a1b9c78689a88f873e644d48df71ee226ac4d68a57165a03fc842427b863a067c49441d19d5a2c620d2c31d0b4609443e181a503a2276c13d825112b60bcc4fbcc4b1e4d09ee13d895d05e635b213dcdd50fda1fc43cc8dcf0f9e1d6c79386b902be4004558893f03b209ec15349db84a206940e8831d0f86168c511899512be265c6ea9001129e3b5c4ed80948f870c742d18a2304a223e447a89f711d2132c179904f0f86239a0fdc1cb1e4e21443ce86c505e63d0c79586910b7a07ea238c31d1446168c1288d190e460c7c171847115a23be455287cf0f7622ee45d893e88e305ec4af8fc708e23b6a68cc17b034b069418e45a39d1e1cf439190f4864b132c165431d8bf20c742d18251064a1c8c492431d9a32168c1288edd1446288418e82ff124e24a448c8f2710aa39e46ea4d6d8d8a413c3e1894c9a4b09e46924d198b46094418e82ff11c5168e2d187231a31168e1288a210b46288c76e817b1d8e3b4476545a39446094419287230b4534a63e28a789a3309441924c87949a39d453c47e185ee245a166cad31c260b5c01582cd04ce1f82625c8510f9e1d6c3ce8df293ef23a471688f893630a7c09a82988f87376c37a473d84a24062390cc4b132517e612885f8898f094451043178da60b5c16742c39a520adc68c42ad8a022a8212bc6b30e21094612b84c704a21f0c1619139055a22044fb42c3898e095c16182510f860c5c731895a862f094418b86e394461c8218bc31704a21f0c4d88954862f1b8c18b82570182183c263850b206a27da18bc251062e1c86843904f12510c5e12b84c705861f0c4ad87c305b7321c48c42ada09e22dc4fb425784ae131c260831704a20ab43e186391cba0b6c8278eda85b71414260895f05b6246212bcd6d0f86095c263825112b63b7c453830084af35b43e184c7055a094439086070a1a3aa44e686e71b221cf43528eed04d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c2f6894d106e1d5c35e815f02c615cc09f8031143a263c2368ad1145e1efc1bb818e86eb264c150803d06ea1b8a060c0c101910dd613985091c3e22a44568997124e25dc26d898906b20dd423684d309a211bc4c78f8b0e521aa450e840f143e21140a58fb51ffa15bc30e861b1bea15344ae882d0d3a3d0a1bac97709b626241ac872f06ea2572426c84d01911b8e1508993007a25344cb89270e5e1b8a3e6c411066a140c23683cd1daa1f3242fcea30191217617682a490b7454c01547a38a121bb206bc63d0e2d02fe05f80d6838f00cc3d181c6863b178c202401980320c7218fc019063d069600c81a4859b0064166484d80322d22075c01901d520ae00c8ada81d30064074482980323a1a383c0190e0d208600c89ec901f00647074801803226da3fac01916f11f9e00c8b3a842b006410a42a380320a8a230c01908c11f8e00c8ab68fc300644dd47d98032280a3e0c01913c11ef600c89ea8f7700644ef428980320a223d5c01922f517ce00c85f28f1b00643c647a580323f5a368c0190da11d6600c8f308e7b0064830473b8032213238bc0191f391bee00c8f628dcb006450a46ab8032268a316c0190c59084e00c82128d1300648984681803238aa32ec0191bc918e600c8ac08c67006450d462f803229ba305c01914cd177e00c85de8c0f00647d042d780320b5a2fcc01921d1035e00c80d6875700641d545f780323cf22ebc0191e69169e00c8ef48b470064355456d80323b4a2b5c0191d11159e00c8e128aab006434444e58032203a250c0191c2911f600c8de2887f00646f04405803215b2015c01900550c5e00c831687fb16241484209841203221e3c27314f2293409a814c838317740e043b3845a04821d6c3b3075a0f1c20b842114150f1e48983b3921e0ecc20f842312150ece4878909086e281a1d6ca110fce10b4504435f8dce0cc630380c8804f0a840138884819706ec0de80ca863341e4064402786320cc401388b3105621a218cc1bb037a0c64065887c86630c6443e81bd065f419c064431985aa21da12cccaf0191032e0b9859e804f15a40dd81b70aae06f443b88a30446009c62486df06321ab419680170046096440e80cb023a09ea196cb0f0191088e11180c8863315a42ab85390d590c0e6848d0d0dbe343a180cda901910a46272908a82d700640dd903280f71c4c33e405d927e2504591894880531e1c58b868d0dd900961798f2710a21e741528255209e25347a18691027e007e4ff80c880330064457801f10023cdc4488901114d0066197807b1fa603240b58019004a0d7c063807b003e3e3c286851d00ba240c31b88c120fe1f8c8c781a9046200a436c9129111100a600f832d003200a4077814d05222894444416b803200941af80c70192181c112401f8602007c0b588b710d620ac4534301803e21ac0b5830311b20c6418088b686330a844444301861e0c0454c430380f6111c181401f803e0a8602e80c8803f05ac03d801f114e142426d8ea710b60a8445b8889110222441748a3510a21f3c0648a170d72266445742a180f6006419880290ad603b46fd401f82d600640148025003e22dc52d82b9111105ae0b585670ad615543598019005215ac07687e282d70c644538029003e00640128a5b144622242b5886b1bb21fe43da816b1d3e3c3c1808f9482d721ac440816b00f615ac31f82a1080a033c2078f6d06710c662aa807b0c661c5418c8fc30d2200642b380290ad60cbc012801f115e296c44880db112a1acc43343198a123dc2184c3791729089611280c8860718dc20243019112216c12488ae844f089c06442f585ca2e9215dc6b902be04b40b142b989fe1fd429441fb884a3d2a0d0c63d10cd018e03185a70c5d060e67c827f1ae903260c181fb0342245406484ce8343060c0fd892f03420b94496872f05c6038449c82ed127a05cc3698c950c6a24ec15c83390fe21d6c0b1807702be1f3c3f787ad0fda1f443cc80d1126a3e0c25d84ad0c260cac35e86b9126216f40968e3d07521d2c19984511266140484e8b0b079907ee15d893d030607ec48a819b1342068215dcabf034107ee0d082e302f618e45c541a1857607ec17a89152272068439d8182834307ec0c181a1033624e448a82f59fca3fec420879f02be058c35e86b9055201dc2de89e703b22ad20fdc1fb0577032449c41fb83f624bc15d892d06020bd415c893b127a13b435c86911c4638d44fc8aad12650c0615d892d03f60c0448a82b9061220a449d430186e624ba15dc1fb125e0dcc48a82b912760aec49e84ed1efa2a847f786b910a213fc2b9875b0f3a058c1528bf102bd0aee0c18a8f1e66223a15cc183083e10ac218893512663ac449841fb8a46060c0fd893d06721fb43f787f10f321f3c3ad84cf122a0c0449687990a26060c07b887110da057c35e86b90552058c152857300b600c415d82b90d0211b427f8f550f8224c441a83ad1cfe0ecc49a430193b2095415242f586e624520fdc1fb06721fb43f887991b9e1d6c37b827305370aa4793816305be1e9404c41fba31624aa0c1c0c9030607ec18781ac83070a6c17a893d03060c04727891486030bd449e829b03060c04719892c86030a6c47280c912722a7c17a893d03060f1c7e389b3127638e41ab87ed1932374c49942f5819224e417a882b1229) (ReplayFast.packedGroup 6 0x1c3630c82510e1a2532425c61904a23afc4a6461991ce0a6c4a7885f127e09444a6861912963c1442589428c331b1419e429b84a23cb44a64251861e09444a5861906721fe43da829b11ce06b4124831305ca0bb449f8195129d0a6e128894b11162514280861906721fc43ad87ed1b9e1e64487894f05da0a6c839490f84a2252c30c83390fe21d6c3e787ed0f321b1c2a6893f05ca22fe51d8df2911709444a5861906721fc43e7888b08a23acc4a1488b84a2252c30c833901c21fc43ad816300ee03040914619885610dc218841f128a222c47342518c32251c26d88e704921444128894e8c3318644738815129e1b1c01385090e2a3f0c37588bd8b1a1f6230cc8bd033a184c30c88d7129d22f628490cd0656250a445c9431d62251a41ac9751ea226322afc9b1190d15662a8855887ff157c1ff4813804e175a405c03f209520060dc892e863b06ec18e47cd9d1a009a3e0c1bd0d0e10123c0c2a10f011efe7848acc8abb1834400439f85420e7a1bbc37700c2111c07b871f061e1574229c44701e624ea1bbc3771e0a018438f84710a7a114c0308f050e3e11c459387bf109625ba3dfc0610e3e290c3df888d1286254c80b86c505d21f0479583310c6222f23dfc33500fa1efc6a4445392fa25cc4098959075e0d6436282e91f6a3cac19888be86ef3c14030884b12e10ca61888d5282d30cd4487406180c205a438f845f103a0c3c2388ebf1e0a2c9c48f891d155636b4208880b124105a6030871f08e223bc4718f0511da05a44798b2714860cd44738d7d0e3e3c14476847111de0cd41bb844706510dde23888ef1b5a10444788e5b12750ca647887cd015a0d7c1988293045105a628488590e3e14e44e684d1130a18c42e2833108a5018638f8b211df21a440308e9511d1018617785ed106e1af42de875702be135403b830f0e3e05ec78d851708be19ec30986f710a221543b5893d030205fc1ab832900c20ddc0b48ebb111620d44b947698ed206023acc6c90eb126163ac89498bae1baa425c07d02c61d5c42587f68f7f0fec07d8dcc89ab0bbc2f6908485971efc26a84d305951efe28b87bf15a121363ac884c927718dc499492b818624ea1ffc55b0a9e0ffa414c2090445204e4c2841d12e503f603a802a81b303644094095812a2f8c60e80fd1a550196032816a833720a40cd8ba70212302a0cdc10322a1040659f8ca1181e03fc5b1400982020024495819a927b37bc0bf419b83362d1249dc1cd04510f0e6508ca50786327a49cc4470c6e24e438f8932922b0404005819b122a2d12464c2af0401040608088c89273039407982310e3e111c40e8ebd158524d63ac84050b9219da499c40b081212a481549318c1e0fca497c09b00da00aa496c2d705a124ae48a8e8b001124567458db0863b16a418e4913854a095400f490f882236b2485c90b0c9e19546e5490b9b7e19246e149099a5a1914698490783ba00aa481cd0506fa2dda472c56b0e21233608280ae8337040c07e8b34820304040cd48c99766042c6b8435586aa2f521efcee70a4d0f4e1ef83d2905332845e280fb181d1cae2b68fea8b9f10ac20f897a85070a0c2e742ff80661caa0cdce8b176603e45f441739abe35443288d58817302e430780c1044902fe0b98305215502e6070850f017e036405c81b70c1e030410586e7004a22544f8859509ea2fd47d980530eaa1bec3f386a90916006411982af15bd02fe0db80be81b306dc06c80bf83360bfc41480bf1451067e0cf8987083625d20cfc431083e25c206cc0b90a1e0364866872681b3036405c819f0e4d1ff637d8190833f183c3fe40d981721d547c587268157067c055865301b115662ac83b70c0d22be11987e6817322bc0db80e108ae232430480b90fce030409181f5119a2b1a46cc96d1282413c4a848cd84660892464c04b008a048a241cb4f090523062eb843f0dd90096150802512d5083e86b82268193083c06441e383c6032218fc31f019109ee13d80c8859b0b3406447fd8ffa0322415c82b01911b7636e80c882af055c06445ff8bfe032245ccad30191004e00980c88e0f1c1c06447978f2e032245bcaf9019122be5c680c890032004064481f903e0322151c2a30191118623080c8873f0e7c06447818f0203223f1c7e3019122b672b80c89153240c06447c18f82032240bc8170191229e8be80c88f7b1ef406447bb8f760322066c0cd019117ce2f980c884c3098406445f18be203223c6c78d0191225685c80c891233b24064488fa1760322444cf210191220661a80c890ef45c4064487395920322409c813019120ee41d80c890e342b4064486da1120322435d10901911fde3fb80c8905f3644064460b8c160322312c625019120b683f80c88fff37fc06446e39c02032221fc43f019117f62fe80c8843f087c06441cd839a032210cc2190191087610e80c88187030c064421b84360322106c20d0191084610880c88417082c06440bb817603220e5c1cb0191182630480c8845308a4064460d8c1a03220e7c1cf0191180e30180c883ab075406442218442032205bc0b7019102f605e80c88c3720bc064460f8c1e0322012c997133a249c012885f12b915363ff80c8804b28d4428875b004a057a0d2c1a50191134681386a5143d0dd647b82a113260dd40ce896b132e249c28b82ef1642)) (q (ReplayFast.packedGroup 6 0x28d442a8e7910a21f3c290888d12ea1bc435c8dd9067214a434889730a020e7c4b7834701b225c421088ec9117254c4458a34941725dc263ca0b02f63c3c2634a0b90be2472263c975098e25e229dc97506e62472194c3291b3506b615081ac8a731c5429a4465a09a14e429d837708c928266548cef187501160208045045125ae150896a940f0a844b2842312d527fe535827d14f927f64ff89fc940b391c62f4a03845e088a4ffc27f04fa31b24fecd110502314a187c30504120c3c2a641a186ce06824c4c19f12ee262420c899292770a842ed429b85420bb44b44293854203841828f83032635dc0ad82af0c16205a0d4c2a1099e0a4c14d81a906e62652149c2d506e60a4a453c1f30ce90a4e150893b12b60cc41af88a70d9a27c42868209112238c416841a9854205ec0d48cbb06e624ec1af82931df222444ad49f98542133a4fbc1b7037626824f7cd791b020f2452c417382e636dc3298dbc93db03c432046e98a1e175c23e86a10dd111f62eb847d1df927ae17682eb125118061da86010c0a2bf2383c22107c6088a353c7150a75095e363861b0d421a9c38382568b3b06f42ce49e193c2313413b8cf093c309f453d49df8ba228024eec56d0e49268630782228d9f1b3c502462f8b9218bc4d049db8afa44340e249cf8c6a19e24e0c50911fd01e61b680789377161c3e049b78bae1e8a355c6d30a121c5473388ff0b1a1aaa466c307224e1aaa17ec2fd035a23ac47a819506e6238a2edc2d50bb51f8e52687e2812710bc2168992805f024c01788cc93670f5c565478b9f96278a1fbc5710ba616841fb878a935b08d411981969293195465546458c8a37246e386491ab50d5601c8354863b19f433c85f1063919168a28d610c8a194c6b1487f8ab6154c43dc5d70c3520ce2558fe88f6704ec27d47a18a1225223b1c923131a0dcc4b345df8e261b9a17bc96d05ee246a184c5870bbd035606a8b931b260df46cc40d581aa2e441bf8d9481ab0dec18440d381a6001c06a469394da2c74574864515e1181634f86a50809167614e8026899b2cac73d8754878b1b6c27d41439a72050c32986491b3d050e0a18d9c831f00c40c740c594b20f140628d7a893b34546148bf31afe34ac51b8aec85b70ef4015425f8cee00920a1c64d1b4502e63d080b912aa1404150895f159a21ec43f8fef09da14a435c85730fda373c2ce86f4817302e44ac82a112be2b340a18dd90fda1fc46e787cf0dea1afc7668efa828702e40a189588173097c47482db0172183c24e425f8a160a844a8895f159a0f7c27686b9067a18143488f2482872574150895107be050c15c895e828737643f8875b0f9e1fb43cc846d11d2144c35c8ee91d661a4c4a9876312ae057c7a287df0282050c1ae807f0e7e39944198aef04be0a9a24ec0c104510f7e4ae82a112a20f7c3d9891887bf0a844a8895d049203dc291887d035a37543f8854511a61f3c3ad895f12a61d841ef895909860d1424e43df92ba37543f8875b02be058c3e787ed0f3210dc27f83df0d721af409687a705bd0c9686884cd064926ae3c99120915f08d445749a98b82446a4d1c951210e246a4d0c56d0e212666492842b123d265e01d857b079239324c2c98518b609f4679498584ee09d462747a58df61e92054c0a91c5125f611882350e490a5614a82ae9217242c6b08d630c8e354a4a7c8950c1e2fd24a6c0070e99252e2c085831b5d251e4a38cff04f233c24a3c27f04ea35aa4a2c1b70376088a436c29d229e09c2303c96b12c610544b242a3860e21c4131912710da1b4c10482cf09ee0a8a1a3c473087a0ed41a386010c0d250e36f822892830834112493d8e3e1b9a384c0eb0dad18a6079840a8ad715ac314856d0e111f8e14c86188b17178c2ec822289c308cc11144af89c212bc239859708ee072c35644e188e612bc59584f10c3512be0e5847708e63dcc4e082a1095e07c43f185da895f129425783a70b1611dc23986ad09c11f8e582828114e1138627884e10dda12940db84770fc524ee4b488f50492264a497c4731e9d245e215843711dd243e14f89b1026a239e5268618917f0a1c58b484b853a312430c429f853e29e430c470d8e1a3a4c21189868eb311e409983d681e30da407884068e1b3a4c47a40fd896212bc23c80fc80eb12a425680748c330a842ed45f78cde08a22edc05d12810ffe2098f4887631ba43ac86e6861f0ffc2b342518bca176c111405d84a2245c2fb88e700ba2534124830f154624fa187c5f711ce01744a6824905360c1c128891705361b1c1758f9521921ebc0b283b080bb0a6c1288917004e0c3c30c894b0e763c3c02e461985361b1c3fb45f785361b1c1288917004e18644a6863506e6252c38f845f0e1217dc33c461985361864386894b0a121c548a489430c2618fc19589468e1b09441b989168c33094448b82eb0c3224fc5bd87670f3a1d6c3e788be8c33094448b829b060e37e41b9871512950a6e4a78251133a245a128c251129a1c3438f894b0536253c17686190d9a27e427685290d72140442546198536253c49f8f2710aa39e4128894d0e1a1c7c4a586190a52140406c894490971a4477d89448e1b1c344258fa9129d212e425894b04a225343868ba1128a14044fc85288e1b09444a6893f0e1a253c793888b90a21f3c35c869106bd) (ReplayFast.packedGroup 6 0x1862229c0db11ed085611a8220831f03ec2c1835481b7114c10a89811326140401285290fe21d6c3e787ed0f3225ac3a3895d01ee0dcc17286b90d7a249c2b980db06da37740b1818f05511d1e2298993004a08544c0850101ee1d9449380db13b20db412a85290fda1fc43cc87cf0eb61af46ee86b902c61d1c153476588a6264c1b9896a8e8f15cc0c74453804a22ac38a85092292036422989271f861a443638215130225ac355895d16f6421c3b286191c123b0c7e6898e842b0094267896b042a257416a883b0c31085644d89270e8e00944ec8215131e125c14790dc842b264c45580251dd2085430c489b86e6264a3a3c96b1326009406d8373124d114e86680da805f1d1c01740c5818a27ba063c939018e114c111488d8cee222e11a822485430a844d14889854233ea17bc2a105ed0a5615082948c0f0a843034887854223aa442c2a11191220e15088d88f7f0a843df487185423962436c2a11471025e1508096908f0a8456641938542064a422c2a111a11f661508cf68fa70a8472940038542000a086c2a102191dae1508e2e8ebf0a8470641a78542069a0d1c2a1034506ae15081aa855f0a84157475d854225a23aac2a112c51cee150896c8e5f0a8444347278542220a369c2a10e4d111e150891a861b0a8418640c78da624e431b80c703d2090a063c47108a624e41128637088e06dc0258709004203940634453888e1b4c33686611266039422947199b2e0dec6cd46d38e3e40ba368c26312591b3e099910a8d7725141f4832c8c73098c16444af88e612bc3aa462d8c5a32041408c368c5b09fc13e8c448bcb0a8467b8c43180e30ec62c8c388bb70e9406c456b89c613d4375456399ba33541bc8cca8a7708b411044db9f86270438a858d0da1114e150871f08a62b0a1f6c3310c6a23ec31c90a30d9e1ac42718e9b080a08342b543819e0a0362191c6d3060e0824167817510e21c4410a8a48807b0a8401e41d38fa21f2441383ec81b7074c06c8f2d12d638841508f2d011a036c0e988eb01b20dd4191896a81b70a8406c81d301b602341ba83591e5a2624185896b0d8e03840c989b51d660cac4d4883f1c3a184c19987c912ce1c443e98ef30a1a12ac25e86b103ba01dc24c89f50f56052c02788c883a73cb406d80d903a60e044c689931c3a02344c3438181b2240428981d31e5a03644c7846d1bb21fb43f887cf0eb63d520e9c1d30a1a036c363838101b20b540f1805d0d52186c42384ab12020c2c04687111782261a0e9c4db1e5a036c36380d91326074c778860f1302109489e41d385423cb41c082b103a5136e79680db070203642e089930b821b1c17282d500ba1aa477884db04aa0a943cf8e790ebe158c19c44db85aa0174307801f130204fc74c89e289b31c547e189c10b1a1f64263c2a11109036e7e189c10b1a1a4438a8f2d0d8e03643ec8027115627dc4498ec301b6226a232c7130d8e3b0c013873a8703217c1c088e90842256c79683de884321f40ad4381870202344ab438181b20e044ad841906721fc479689bf12b90e060ce84db1d7e235c4ab8bc112b90dd6150896485270a844a840e9886a2c22046c0f30119036607480d905263cb448e40e981d225da149c0e912ee0a4c26c82a102f603641ba82930e3222344a98f1b12e6457c1c040d981b225e21c0c62d0c310dd607480d9224625da18dc6910f450be61738e2681d30a8406c829312f20be448e831b01d20dd4172838112a50dd614980e911da0c6c25b897485f30c6c07488ed12ea10dc149824905f20ce218dc29301d223b4124831b01b20a4c4bc888d1f861aac3488fa512a50c6e48e80d912f222340adcfc30a121c5445e88fe81d3056c14980e9123a03644bc888d06e625d40cfcfc30a121c5421088fe82b70a4c02e80d912f222340ad86ab2239056e149853b01d30a4c06c89790c8603a40ad897500ba0c2c070808d13123ba419c89730fe20b542868905126e254a0adc29301b225e4074897502b60ce43f687f10f321f3c3ad86b902be1a4409f82a312a60b9448940d186161aec388824703ca21b2046c31b01a218fc046415b81b225e420790df033d03a606c899f12f1036615082930de2131c2ed80d912ea146c284846501ee271c1ba888d12a6318c36282e9146a247442784db0f5a25c439780e912e620ec0e5896f082a295c1d785031c8a033c44481650e3a17940c884ad0962056c75a84fb0c161b6c45b40e985421cbc378829308ca03dc06c84c712ea271c1ba8c63123a176c4a982e9111a42cc3548a1d12de21140a4814b0c1a03a445b8ea1016e1ff2232c2930ed603644ba8509098e0a4c4bb88dd08e21c7c232472f8526176c5394167883e059c3ae40d98526148c06c45db92c2176c397888a898f176c4b0819d098d258648e899d0525131e263888b12a5131e2ed8961098e25da4b0c293150e3be4124891d033a23b22edc0d90525131e14980d905420a4c1bb871f098e1aa42ed488b911614f44bb488b85261dae1b788ec899f1c5440f40e9819e03a452b8970898f134440e84c11c7e1b9c1ed884488431a042f942938542258206cc29301b225d44a984c711da25dc17684b685270a8406c86f1111a254c26384cf0e4e2474176829281b325d451a88551bae1dac42887cf16f62a1c35e8657141625dc48e89531116))) (q (q (ReplayFast.packedGroup 6 0x27943b9425f83fe16dc05941d1836e165c029908d1caa02140e8883304be1bb42eb85b703fd097e0db85fd0662087c2b686d308b614cc3b982ac83a302140298b2b1caa165c84687c504be0cc408681d1098606dc408855d051643ca004c0090247048c15641d1965639541c4873900a6165c84684c303a1097e0db84c30dda13ac2eb83630e7207460e5838482af2da40828bca819b043475240a99a0e09fc6db4085808e097c04280cd01520d3a066c08504be011c0ab850d00d2009c042825f008e022c04083511ebe1e5c30585531bea046430c890f196622fc3164069810a097c02380cd06a23d7c7bc855702ae088c45b8081013e1a2403440cd810a097c02380a98116055a042c25f201a011c2fe860d06622c548c1908d09860e541c683a500060f9469786a903a20a1c045827b010a07ac2d380c9019a1ce42ae85bb20f602a429b88f50c7609c2054c17108e617f40d6818b103a16e436d902501520882138c6d319a903362b680cd061a068c13888f0819b000c10580ed048603342d885d713c9074658a9183074a011c306908d04be07447254271834614dc47a41d18116074436d84c31a5e000c4f283ad102e09c21d6c0030986279435487cd07ca11cc34580670b4e02a406641d18d5228cc0e843a5a306011c306908d162a097c1d286df0a960abc67e8c6504fa18621d2c2af098643cc473425fa01a011c2cb84af16563954882908d071a097c1d281cb03e20cc429f851b0a3a0eb4580453f8662130c29f8739070a1b7c40e88f51b090e161c287c48a7f17f40db856d055a087c04a8331004a0ec46bf8d851a561b6c36f864d0f8a360c7c88a2a87630ab4198873d11ea291c07981a2874b022c72a425f9caa022c12f8e55008e165c846910516560e941d8853f0db220740d6453f8a7e130c4f243b19caa0e9459581f104be130c0238597211a32ec36c8a8913c90e9612f8e55071a011c2cb908d220a2cac0db900d0dce1bb43e284eb0d8e175c1d284cd076216c433b86d28763130c39c8131039643c21d2c1ad1b6a072c87c425f9caa022c72a838d008e165c8469105165606dc806825f03e21a7c1568a37012a0e94375888d004a1c5447a81ad19710e9636386d9135e009212fc4c3036e1bb43e286c70bae072c0a681f102623a5c2d88a3704bd041e5ac8d73020e2efa1bfc55b0d420ec20c3c3a501b2061c1bf889b17010dfe1bc837f16fd061e1d288ff01b106160c2818691f71c7c47d48ff9a962e0c1bd8d4091330ecc0fe418987b62b2a0c3c18703121392258c4b1113123ee38a85c1004923e631f85391386235a47bc7250da510b63aa842d0eb923d6156809312fe245c4c04497874a125a479c373123d128e28a8a5d0945110622080d891e3025c65e48d1841a2342477c9f911a60ab20c1c9e10a96060a476cbd91752445c5e848a7914e32ea475c331039617141af871691d3075430182228da310142b386d08e331c645cb48e384860904070830c91bb3c7c5b648d99956335432b8cdc91a317f4111473d885e108c4bd435f841a088a0ebc5ad0b52102a034c2290182088c04f8c9b0236075c06d873d1032075c11480c113a2088c04f8c9b128a01a41af4819999e33443248ca08e7b075c06d82290182046c111809f193602f44a288d106be333c6508653078733340fb8cb886bf088c114809f0182326c0eb803c863b33544a48ce083df1c5c1af41d7844608a404f89450e7a088c11481ef03ae199c08d81f7063a1a844d841ef845203040eb900d0c86274408d8223013e326c07b894513f2432c39e81ef01b21c7448f8925078610946688c0f1032322a0ebc2290182046c111809f193602f44a2867703ae234637d89ac83af08a408d89f90cee190c06089d10446027c64d80f703ae303c6668ca1220608bc64541d7924a08a4060891f0826075c490403d81b600f44cc48c98b9a036206ac0d50bb5208611588208c3f192430f48bd86c207fa44dcd3f06fa352a443c63f1f86119a1d3c3a701b110562e7897f082a261a42dc1a70241113e22780d88ae317442b88e690e59170e2b885c281f32df45f280f9183d066e092819b055921661188220847f08fc31f830c8243048442c43b3876608b442cca13055916862d08c3c80d31c7405b811b0082182c37d808300d2064456289889077117406c470d8e3a216a20fc3750836181c20f80d91cf61d72266c72909990f161118251078913e66928d32892f0df406c436183960aba1a3c08501b10bf61b080d8855b221c17e88e9055a23e479388510f3a0b5402e82e905520a940ec82551e4e21443ad87cf0d72137c34885bd003e072c09f8f4103f90ab617e88e910b20ab416a819f00b90c6e35a85e906350bf61a382fd11f10d1e42c86ab05590bf6366899d05f90ab644382ad0d9a23d41b982fd8a9a238a156c887055a017416a88e8855b23a417e888711ea0ab447984ff19ea23e2156c2fd110e23e417488f5068e0ab4477434785fa221c354800311f21b1417484970c36036427c903b11ea216419c8e5f0832114c1a388f085fb1c34471888711ea0bf44748b7b05aa38e402e87ed155a376436388ef11e61aa430d470d8e1a0bf4474470d9e5a114c4438859035a0b9416a805d0616023412b870d1b19131626280d88ecb3f0c3488aa88e8f451c06c45738396) (ReplayFast.packedGroup 6 0x24640d38181019e0482057cf6702f6114c45d408f8a460654031802500ba255428087c30a4a01dc2618a830fe21f3c3f687991ece00c409f887d05c60bac42389190d8e023407081930a86085c35e86910b7a04b43a58789011e02e40e68221110a29540fe822f01a1023e047820b015e080c110836117c102e637d80b90055018e02e887d004a065405e80c1016e25543e185010a4a01dc03182e305d6246407086fb09ca240405cc3511fa1018e060895515061fc43e78f67117603044aa8a830ff202f443e8373039602e4266891880bb00940ca82e505aa095c02e806315061404215852500ee072c17c406385ca0b5402e8373018202f4289891f1126072c26689831e4e38b40b3885110aa13243ce8e790ea20aa472f8062899b02343b085cf02320be419c4257804a0654291825702c61d6c3f883391cbe103c04584c284af0b540ca8619004a01dc12b82e508a5130e091812901c2069a229c1cb0452183c17c8a830672247c20780e102450be63f687f10f321f3c1548c470d79095e291817b05f2103c0d38128832b009421b8249036a0b941ef415b85da0cf46f4907481270d8c19f8498804b114c0ad8093004a06b40ca896b12ba056c2298093035a130c4c988ab004a24ec172808d04ae0ab46498cbc8987024c185802482b7024c01288ab02b511f603b83a688d70bf420340f781ee45fa234c0f71621119e07b846a86db03dc1b642ad81ee119a07ac0f701e906b607b81ac834703dc0d1412982520ab2092c1250559049e09382ac873b0e74156439b87360ab222fc83b0559022e04582ac8107020c15640c181820ab222bc4570559115622a82ac8897112c156444988920ab2088c1110559045e08b82ac823b0474156410f821e0ab222ec45f0559045608a82ac823f047c156411b82360ab2043c0870559039607282ac81c30384156419d833a0ab2040c0810559037606e82ac81bf037c15640e381c60ab205bc0b7055902f605e82ac82330464156411382260ab201ec03d11e9116e32985c288b306ec457445193ee1ba2226c9f708f90ffe28083fe888b15942ac4317a24e0c5a03dc33100f50c26342830888870a1c3ca44398aee252a201c60f1ad10f96198893c87630cc42ef43a9836e16721b6c36d08d10d361b6834c86a70db41a9434f86da0d3a06cc3a901b10e861d080d887470e8c06c4345868a03621d6c43901b10e9622180d887270e4c06c4395872a036219fc33f01b10d0e1a180d8873b114406c439b888a03621cbc39701b10e3e1c780d887170e2c06c438987120362045c08b01b1022604480d88733171c06c4341868203621c8c5cb01b10e361cd80d8870b0e6406c4367872203621b2c39d01b1020e04180d886c7130c06c435186ca0362191c36301b10a0e0638282835706e44104093812625aa06dc367221d024e04989271156114c0128715132629dc469895d01b206ac34880db06463abc309838481b7264c06d898111ea085a0d5c209004a1b1c18382cf02ca43bc22988ab0dda055c30685fd13021cac7388e5081270d44373860f1156036c229802513023f0c2f980930356221c66a4351804a1a441a88619071a264c28488ab0d020c821c6c6c71d86207c1d24351903e1a441a8838d074b44fc55e438d9326270430682d5119a25721c2c0db0e410d4613980270d8e14340f1831f0c760c862f98ace8637082416841b180be06c404887fb0efa445a017cbf7171e00bc68f428b81b24334156427b81b2116c156427186b217041c18fb50fae1f3c35f831a84bf116406c41ff8d7e1fda0abc50f0c1e3f9a07dc44d01b103e607c80fb01fe04145d840fb966e03ec5a3407186c201c209bc157194d01c65958e550986014c2cb908d095e06dc03885bd100e0e2c0ff869f0d5217342e381e9087e1014409831f021a097c10c8137097e09c427b85e70e0237aa138c1b700a6395403881ff0b9a07a42e38b2b0d3e10fc2cb84050d520c7c12f8219211a16f44038137095e04342f0824116563954261838b095e043438184be82f32e1c0858d64826f12bc08685971026374410c81b7080a1a4402986fb026e45941718ee10942059427b86b70bce20dc30987051c72373c0bf86f7125104de257810d1ba2014c0db86fb097a2cac72a84c3026e178419082431636043c266803d197104de02981b70df604dc0bc425f965607fc72a80710b2e06dc2e3869f080a10fc4a041ff80e2201c0298597211a395459581b7037e02143e281cb0b9a171c0f4831f0bae043437685fd043e086c21f800903fe15b4345825f1f223a9212fc40304e2097c012427196ea345468e8d83040e2fca12fc4f70b3e100c47183b083ff014c72a85cd0b2e2cac0db85c7063e043484684c3095e0e1470d41d18caa191c69840718b2e2cac0db8071063e02148484071836e165c5958053211a3954261808503a21a7c36f86d903fe01c41d484b304be28dc138867701b62792138c4b3098627940e480da84bf0894116800880e302140e881ff165606dc2cb8053211a3954257838904be09c436f85b50cd6181408685e30bc21ce4112809d026e01c401542718db21b7c13d84c3051600943fb845d035a2a24138428b8a3e119438a80db04e1097e36c86df098612d412f84650e2a1c0413880db04f72b8c48486490ca63622138c2ad035a)) (q (ReplayFast.packedGroup 6 0x399457f91150782000400380b487ef17444d382bd06a620345b08e6518ce265a1bdcb6516b22cc4083821b16ae2db4090832d0ce200943268137080208f45ae82b5001614ac3c4877f1172445402b802b056f430c07a428382561b7c5b54281824208c45ae820900160acc5ad828303960734140816a850707f42de8f388503186409a8b4d05022dac085c2092269041e00d853f020e042c09441bf8c6e1c22084c62d026a32ca081c08b025100b6084802d004a006c65585f111920a0c64181bf19c2182408182b7063b2bfc05e859c850732ac00d81f5039a2db4085837b0252332c0608afe837f17a44a28109005a009446485c50be2006c0df822905060ade665837b16da07dc65d4283809a0c7c1a94109805a04244ea8024840b1d542088374821300b4012801b195615743018103021204a42ce85630115042600d8cab020600942ae86030cf6337410f80bd19060424402808b191e08ec080410995fe158a081c10b020604245b68bc3182100b646c801b005a338c3278caa805b0c74307801b21321054321803d1d3616a482d802d0116010e0718126805b10dc211842f12f60a0c4bf401b994200b463c804300360adc662858311f9006e0168c79056e33140d7876f1cca006c0128a91152a092465c82050b7a07b46458aef1ff1081600d8025056e333410285c10115006e016801b06310ade016801b056e0bee11183e904410ade00d802d04460fdc8068b6305f6162400d802d18f2088417f804d050a1dd457f847b0f5239ac1cc8cd50dbe0b7c66982b70b021a740de867f087d0fde00d802d18f233342bb822304420a142c783e9009a2bfc17d81c30eea39ac04285fb19aa0d8c23d802d18f233342bb85fd0dbe0d1466983230d3a19fc20243c3856a002a17dc02d18f209fc13e8cd30a963102102cccd16c6125c662402d840a087c01642059942006c64b8ccf040a079c0fa8c8b199a0bec1fb42058036325c2e983c302022d8c11e823b197a322c15a82050f121dfc65c872d03e633321e1c02d043e02ac0f98cb8805b16d40f88cb88037006c10a819b0b6a08d40164215803631e45e28ca1033616d442c8215197a0f0c66883110ee21e3c1268cb90c9a402a1e1ca4f078500b610d81f50155006e650821d199e086463c85b7005a230c3b8878f003608d42a285568b6f087410c801b03762344104823504621b942a280ab197a00943178096808709fc13a827d19a632c41478c408037027c0dd8a93152e04042db804104e6086463c827f04ea09f46698cb1188232e409a801b0056010c24780668b6f303c0808219043a31e466781c50ede39942db8c8b222e0f0a2dbc1eb197116d66b981288b3b04a4045808715fd155e104855704990bee32a82fa8acb190c0dd82090c62002c230861902a20b542f2455d91b219f40124559919200922abc00b044631e4667831105aa15f465e81c50ef21cdc2f785d10466334222dc5d308b50ade64b82b71961151640c8da7194e195466f453f96622d64094810916c5041e08381288a27027c4de41018202049a268c3b3044913362258024815702ac264c6770049108662e841b8592002a1b7c2fd07360e8a1a2c3a1010a0362149c0fb0e8d04b626280fb0a6d002e005812d052506ce1da846a832f022c093400b86de06cc1a2895f001609ec2208957102a0a4a005c36f098a06cc1a2819712be21f48b38f391dc6058c2de86910eae1d6c20d8dcf0f62067421082e30992255c2118df11f3e002c06786bf068e0224272861b097602141d044c985fa03cc1d080d9008e39ba210cdcf0c862e9437b8a3d0c2621141ab86288837065c0b18757068a257c48c80970bd90dbe0d981971f2d095e023834e832f0a4c1a2895f03660dbc03b887d133a24640ce825701c2065c05e80b70e3a049c4aa841b0171023e262808e832f11540cb436f852606cc1a2836f12bd106e224883d12ad0dde6e889bc8367009438f8025018e255c1bb881d04be0d6420d834512be06cc1494377804a0d144af83770525106e012834512be01841494345868a21f420d863b0841114e04585da88431c54268831e88370d14282887d0e2a0c821efc1cb11a106ae2b681aa832b03840ca830b1ed10ec628486a6868b0d1443e819e868b25641d8887d127e136c17183450e6624621a2c19d14a1052e19184be80ab435c0a5883111960d1402a43b190fa0a4c21081a30a12136c75b882f05c6131450b8024867b11c401242f985fa0e6c20542bb86b2106c4e542b988aa2bd212bc19d01c20482127c45f0bb5085e22f8024840718dc0124197818204a20adc0c1080505162c98352825b256c09683df028a25640cb895f067a056c35f893f06623bc20cbc95b025a05140cb8958828b256c09683df1bb23d1446d8077028a24fc0e587bf05f1065e23283de825b256c096895900ba376415c87f112be1f3c76683b0825b14344ad805d0c86119419887bf12be32d42a286910dda1afc0968791049d065618580e1032d059e7998024825b1bd479588510f9e1d6c3ce82ba81a31a4438b8ee303be3d4a057c2fd0815023e13d853680c70234072885a80bb0174012819500c6023c307822906e62464070836112020e740918931146e0cfc87f408f80c600940ca805d0a4625543e18a830a0214943f687f100ee38e43e7808f015e) (ReplayFast.packedGroup 6 0x1134005839902aa07c40f38d8f0586362c68f845b1a2d052e1b1833f1c7e1a7c4d085950a1e024c307820f08e6052a0aac32307320e9a0a5c10d004e06b40a68f91084204c4222875f02961012027c44f01f6183c0e0804f071a113c1ce80fb0052009c4d085950fba175c44a860f004a06b421080cd8fa62192027c44f01f600a40278877065e1b4a027c0fb089e268430780cd009e08442ca907d051e147c497815502660f8411242c582620552147c9a101f6113c108859520fa1b4c44a42118c1e07060ab86d30dcd033622780fb019a07040ab86d28383009c44e89a10b2a113c07d80cd0da615b436c800b089e03ec1ce80cd0da600941d689a10052103c3078027044a0f7430c81c103e607c41d382d506a21d744b38375105613fc7758f5d088d070658182490eba259c3ec8486819b2684307905f112900a6287860f0382033443b80290126084406688770bba070422783ad0d0e042e44a84eb103e183c12c850f0d5a1f742c38e17025503360e08211019a0d8c718810b1341081e1048e46819b03344d0810b042103360e082110a1e183c066820707e20cfc71842078422143c1e8828f1c6104ee287860f09de12bc1f840cd84221b640e0844f07aa04ec0668e30838308440e0813b827627ea0e0c21103821b3489a41c1842222540e083dd07a2081c06688a92269081e108859306a6005402982c71c8d07061628895040e084434381c10a1e009c1e984730d4a1264086878708221f821e9c21107da0f4c3c343ed858a186401288950422043444e87dd1c6217044dd83f714ea09f455942c5840e408c22b86190422070430782c51c6208a41f08a0d0a42188c4ff42c58a1e0a3e1478498840f084434381c1004e129425383ed0db20b14200801d002a04ec1f08445080a104422b81ad01ee081a208c6d31c7644d2200c9fb04210b1610883ed0db2129c252859513420fdc09d82c51c8d0fde30783e104510fb6287887709090846013821084d7113c36941c1804e0704108c87f060209aa0e0d135038211cc108828f10350b1e10489a08423146c287860f07ba0f441638224838338c428d850f13420fb41db86cb042207021f6c9a10876133c238860f0fba26ec320822908e2009428d850f0c1e0f543498645058e1b643d98e4687a70a3c18d420f9196083a025c04b13790f2628383c3834604b21bfc5d709f50dee284871f06620f941bf9017039223ac09543279f320092183c71f004908fe183800a83c7205c00540698a0a130486b86a9143a287c344814900e203c438488d104a618f410e806903ba08fa034c6a90d9a0c0410481e30f7a01a436886d50c7208e466b42a38546002a063c0c700490c5e0ce80e1128a1c74093808100550b3e0ce853709c6038c20384bb0d2d0b360708124857b0cfc50f42b78df6379c27283470171008e0118017137a0cb2141c20900150a0629b801b086a1312137c71f08ba42620edc331128a076a11ec86b0015084e42f800a83d3183c060888e83b71c4c1f641378d9a1e04104886b22c9041679388510f3a137c62382a8816b105400d40a78dc6002a052c433130d028e19180d880af01341094001814e041c000805703d2028c09b80a5016a329464286431d0219cc2b88ca2816b190c0828bc91776229c3398282814f02941378106814b028c09b81e900ae000408380a51d0202d410d80a7020a2ef45dd80990b4a1b4c3c186f10c1e1fa431382ac816b02947408025014604dc02b8001020e04841128865047a073c5df8ca50ba21b4c05a905b0b560ada05ac393064e327a052c001004a028c09b81e900ae029410d80a7016a076a052c057039a073c7408025040e028c09b81e90002041c2078121065a0894432823d014a2a146428bbf153a0a0402d85a50ba201c464f83c90af617d42c2880c8503146c52080fb20b616b42d587f500de03d211ec1050c922f22103c107047a028c1038281044a12ac0908e810da60ade1188724850715c45e34281820e015c74081e90ce622f2103c107040e09be3388e80840f041c103823d8a5a3a02103c1070002015c0f480a3026e081c3078466840f00941c681db0436029e6488c85040e2efa051c057020e04841968401050219940e581cd04363a0411e8b5d057a029c05184c50c1e0ab2051c23d0cca176420080a30c4a0a0c78386410b660e9a053c3db00e1028e210800b01460ad454040a388020b340518021056d028e2ee8665080209bc015868d0146029c1e984fb0a120ab2166c01d04d10af609086650802183c23442838dfa1c0418b84f3059d0a06445812083d3048411d8e810242015c0f48001020e04dc268822d0b2219c401281cb039a076c648812100da0cb411b81df16ba0b341e141e587b62bfa0edc1050c9a2f1a095c6450cea009202bc121044208b40908221046a04dc02b8c8518e208a40008e81230a04ac36f8ca880af04841108235026e08a4000810517722eec74080990efa1dc409586df17990006000822103ca2d540908235026e16941148b531d020a0c3b78e6503b6015c14041e5824214ec000c1cb039a000405a837b16aa07943b940b583e61dca000cb6d16ce08945ac81070242000411a8673026e1924012400196ce08945ac8b31039a073c0838b650ca6009433583b3026e2d541fb847b134e0af43dc880d16c2)))) (q (q (q (ReplayFast.packedGroup 6 0x225433380f113761814066835318aa0c6a078c60f041a44b2066c00b0126009c2c385d7112a199c2388095018602ec060850f105e186400c860f13761814300835318aa0b4c052c41d0149025604988c9012600643078027015618ac3028095018602ec04984710c1e006433e80ab004e03344d0822f046a08cc0fe82b722321592066c0950182024c307801908e20864054ce310c3205440d682c3084207c47308100812b024c00c860f04522234004808b03e20252049c04f0c32009400c860f004e024c0ab861b0dce0a4436980cd034221ec1a085970b12170421a80a8819b0064307861b02ae1b9c36982910d7e0c04005802710fe013c30c80250a1e033416a8a0704f205cc15e8e36819b00942c488c102aa0e62049c60f0d22013c30c80250032143c01380cd07d60ed41db80f10b7a1adc4208e790216024c0f989a10412002c16a8a07052a0532085c5870b523c1c30287c1099e0cbc00582d5140e259c7d3875c81e3183c28783eb07720ed462a892b0d2200940558a370c2603a42ed81f11342082422c800b03460b5420f801a81d317048aa86b7049220dc41f81d306e90336307892b0d22013c0128019004e0ccc2c9892f019a02ac51b861301e2042c1a9869f0d6603a4369873b0db20aec87583750d8a0a24005410b8c1e24ac07880190156164c19986910c32009c19f87dd113a259c2eb87c1112a042c0bc89a103e204ac32084cf09061d720bcc20b046a08cc15b82a082570bf431f80d9098a1b4a085c60f0412223c197892d07b227b2078c60f003202ac0128593125e013c30c850f004e092416a800b0d9a21dc104888f021a0f6427d82d701e2455419f87dd04c20cbc44e8640819b164c307892b009e186400c810b03e626844688209001604ac16a81f3009e18640128019019a01e421a814da26a2612066c1f30b26013c30c8019067e0e641c587c1019a05444c2412b8b5208d482d87c103660b5450382951309042e2de8593125e0ccc348804f0c32009400c860f004e024c18485a9112a416c639810d072e0e141c5889d0d5a1adc3e08683107212fc70482c5160609240bc896704ee1222049caeb03a2024a066c025086e281c433875c81272c4c695404f8c32009400c860f018207a40058229009e0024070807d85aa0a82027c22903e207d451b4029835a006a00cc6190052013c00c847108ae024c027860f003224ac03e867308ae113c69180f7110901f6027860f003208a41ea8471087a143c4178457089e18640668691081e2254278828c8033013c30c80cd0052103c307802700fa096443b8895103e002c62f810b00f22fd406080bb0186053421d812b091e0062095c61901d7009c16940198ad61a9418f80db0c7a03ac09581310031053640f88950d7e21dc107800a821701f4014804f0c32317c44a86c909e203343078027075a042c19f86a5091e0c7c5fa83990646030c095814d0b6231aa049c1ad0d3101f6066804f0c1e08a41ea850f005224ac157810d0db2186462b91371f2213ea027c0cd0d2201f41ce8457004a170435b804f00fa115420780930c3104ee106856d12f9024e4208e7906720b1c3ae407d819a09ac0f881f50c1e013c10c850f00fa0fc41db83b509d2253c7f981cd0276165430c8029012603ec47d80f71a460842049c093089e186407b81ad1a460b0a049c02706da1b4c1b2838f068e15b414784bf005604c4049426b809e086403e826b129d0b1e16a828284d7052c299800080fb013c10c80cd0c321a44014840f066609ac19382c708e200942e086b7107e1f2403e8386858f08640a581f1058d0c9e07d8395029509ae1e8804f043204ec06685950a1e125403c873101f6113c1b38389026204cc1358e050da509ae83e8894819b186c35f83010016055c066847108aa03ec21d820f804a18640aac2d504f1033630786e702ae0334135414b835a0002066c60f0dce055c06684570da50336180861900160b54469875c809f00a4207850f0c1e009c4d0804f02960334180815704a63a840058b1f039e083c1a98881017618640aa82d385aa1d744b3873b09fe3c8c2438695088e04fc1718f5d0f49055630d86bf0c1e1b9c0ab8471087623ec0128279049205540f984f884f31cec169837482ab356413c8d26819b26842ca814b009e183c013889d0fba175c44a80cd08e2133c21d8533004a416c73940cd9342013c2ca814b004e1f742eb8895041e00a4307861902a206b421082c303e607c40668155224a002a147c61902a20b1a146c6b9106e373c1468a271356261c5728924851b002c42382d51efa1cea0a5c9a10052052c260828f091e1864146820f03e60b1e0d682c2851b052c1478619009e00a4013848f0982268410781ad058607c414642c3995a09dc61f428d8982122c307820f035a108446e828d019b0334012428d8982122c307820f035a237436c89a1039a19ac0aa912d0016181449681e105190a3e0a584c1009e2684014850f0c1e0c040ab86e70fd6002c3698457044a0f7424f8d2301ee05520a5c60f0a1e083c0a5849907ba0892108cc6104ee359a107c60f018208920a5c0290c1e143c1078f910b3e002c027814b02aa0c9c027415588e206b403e8dde8297183c11280c11a4603da027c9a10052183c07d839d089e013c1b1833f1c7e165434f814b10ee) (ReplayFast.packedGroup 6 0x56203cc01700c601c446881b903be101407381390d0e01e4026804701f101e60ee81b900e200ac0d58f5d00f2069209cc0e703be005c031807111a206e4202806d0a9a04e40c4804703d6137414f418980e2005c03188d10372077c202806d0272039c0ee8189034a06ac02680f9844208b407c8122835706e440781850355039e073820b048906ae0dc87e701c208b44de8220834b06e403882fb0686082c11682b68313153400b806300e206240f6829f00a2137457f820b05f506262a6801700c601c446881b903be101423b852101560624134801502de0f5c57f418980e2080400b80ab00c60a1c3078aff069a013446381e5035a130a09cc1dd0a4206e403189470d1e186425584bd0972453c14c81ed00a207ac05587ab01b21d6457f406d8372005c03185d680af06e400b806300e22344171805703be01b442385670a99015e0ef82e30372005c031807111a2101403681dd012e0824164856704ce015c110406d8ada2392031c58f0b1202aa00bc01700c601b4135827a802f04e42398189002e018c23b8393072a01c438d843e8273163c031806d04f6110407d851b07260e54038871b0bf623440fe88850bae142438b81391cce14cc0f2414988e60f1209cc04d137a027481240f18922124c14f406d80c60e4c1ca807101e2233c03880f1041a01b40318393072a07f409c81490b1e09aa0a4c1bb035504e60788063072a0e4c03881fd04560824036826b108e087407c40ff993a2d7c07f8c0c81e301b40318393072a01c40788139034a0ab428e863d0bf6088c11081e10b1e0134239908d029107861118285044106963328222827301c4078806d00c60e241ca82230442013409c89bd1c0e0ab433881ad13ad04e603881388293175c1bb413991be0882078c3db07ba089a036c1a500c60e741c9839500e207f4100806d0b2603c473686a9055d01b6031839500e20e4c0fe81a500da03c602681e480db01c40318395072607f42fd81a501e2048405b890700e2081c036829d00c60e541c9800303fa17ec0d2845f004a0d9c23c82650272151c46884050b1e0842078c8df03c901b61038063072a0e4c03881fd00a203c446f806d044208a40b58149031103c60318395034a014403883930402081c14381fd0bf60e6c1ce845f024202dc12880f103c2052480741e180a2241a078c0510006009436980f10d8e07847528ad90431078609986cf005607843de421989f61b84108420780c60e54038839303fa069430c81e5040e18b2108c2110445081e30c8795196507961d98220834b01c408e822900c6117c0d2858f044217f41968393072a1b4c2b681fd045e08ac47b41a580e2018c1ca8393023a045c114832d044207f411785f3041208ac0d2406380e2081c0a68261023a047c08b85ff04420cb4114858f03ca0d34028820900c617dc33881fd045617e40d2c8470431018e08e822903ca014400a858f069a0cb408b811f0a86143403189cd034a036c27a8ec30511018e03186d284c301c42ff8261040e119c1a6860304d50986103807104ee01341a4882d08cd053603885ff029a0a540388261009a011c1474261829a0a54130820700e207941358aff0b26212c12a8af503ca06ec2078333089608a405688df023607f40ec822b07560a3489482b3124a0aac389899485670a3419c87ef0f5a0dcc48f89210a020f32146c75d11de111a0a6c295040e01c401285c1051a0794159846715fe2bd42b785930452046c0fe822b194631ec65f8cdb06220532159c28d040e07940a281c0852b01c414a804d04410a560f28222851f17dc44c428d808e013410380710bfe048423380e50a850a2630c8a0513f9055e369814502ad0986130805103ca01c413b80b7045109de0f2826a84c301440f2826100e220a2130c05103ca0984135c0710bfe0962130c05103ca01e4038826107ba28c408d834f15fe25141008553117e2b9c2d38cb30c31098602881e504bf01c411441e58b1e079210ccd0117f230b46d08b9701222432103c07104be00942ff8085040e09641148223017a0ae408e8218840f01c42ff858f15fe0d3400a804d00a208844638a1d128618641038c5e828b164c0a28aff0d52006212fc07108e20cc422e82598452088c0268512843307f4108c22f10c9083e1cc80a283e70b5c250414b8296130a0acc16f02b204f46f38305226907a60d3801a83a7242c012400981ca00220e8c52109d2188c06083ee80e3072c00c807083670e9401241a1859a038405b871d024e020c01541798eaa105c1ba41738dfe0c320adc7171df505560d3802c82a313140d3414d84fe23f2095c25f0049042e01d82c081d703ac20d40f19d0a1b4a075c0eb1a4102fe0de81bb224e002c05f80eb856a0acc68d40bf837a06ec8938d210015024e05f800a80a724540914027898a13041a940198126009c00c860f0b8a18c40554027812611c400c850f0c1e009c029887f0c36094c75088c108fe0a440ad834b0b2e162405d8341134202ac73b80cd88b202a605280958c46006a029c0190c1e009c04a80a91262100c1db8605028a014c11440a98126006430780cd015618ac3078019019a030c05d80c1012a143c0498471004e18140a28c55105e186473b80a50152002c89a80ea815308240548890819b030c04a80930032183c01385870bae)) (q (ReplayFast.packedGroup 6 0x920f2c3190049077e83b800a80f701ec01240cb8196002a064c0c90015074e88f800a83a3459400540138026002a0e4c02505621efa0ddc64310d906e6158884683571e3400541a580162244012419b93e6002a0c9c1c90049062e71d800a83132aec0054183856209a20bacdf5001505ce893800a82e3190c534416f8c8618ca0b5c6431c2d0576529800a82b31ffc0054157887a00920a5c6cd001505263898024827b19cc01241398cd60092099c669004904c63338024821b198c01241098cc20092083c6350049040e3158024820318c401240f98b8a009207ac6430c8103c633c802481db180c01240df8b92009206ec66f00490306336802481730b4400540b584c6002a059c6430da502c6182800a81430ac418640978142013c04b836c815318f406d80f30c46314204bc09d07c625141ea8019039621ac38388d1014a153c06d823101e604ec369809710e1029600c809d07c61c5c0e040a18b92171433984510031027630788b70031026e0fa822880df2d14610837d1849015e07680b8809f015c22b804f0c1e030445b406b83ca07f2033c1a70205019626283a280af183c060804d84be0fca023cc2d1b422fe46cd80b11b2d009e1b480df080d004600b806300e223440138d3d13ba015c038801700c6009c120824710e601bc02380650022019c114804d06a623240354067802e08740a54011802e018c0138d3d00ae21cc037807111a20904123806500ce146c04d8011002a013402882290c1e0d341cb838b0732101423a9167013a453c25f818b02b9027630c82691891026e7368353073221ea033c07111a2019c04d8e6d06a6141c1cc829308c2006204dc01700e20134114860f069a0e5c36f853480cf01c4033804d00a208a4307834d073223243e086d318be1c5c30c40679cda0d4c1cc88c9080a1b4c342889480cb01c4468801700c6009c69e806f00ca019c00a809b15fe01e204dc145067d01f60a2807987321812033c06f00ae01c4468801700c6009c1208d3d048e21cc02380650916082c03c851b103a019c015804d128501e61238d3d0482026c076816b0e12000406e80a9067d019602b8071002e009c1208d3d048e21cc03780470416019403e88c710c20e5c03c809b809a052a03cc0ed02d61c240d3807901b901f602880ed02d61c2406e81a30e52000419f8079814a006a000c0ed02d6037431189bd00010196038801700c6015c01382411a7a091c439806f008e082c00a806500f22bfc1cb80f880f3231c00e850b093612a40c981a71c16041c07a80c080cb00742d381350c32211c4a34047808e0e140fb8065028a26c42af861880df015c03881fd01420212035c6d303a5019e239806b00de41bc2b680b2804f019c2908057002e018c03888d100fa07f404e804d00f20bec35d83e901760f9c1ec82310df603f404d80270b8a24d400c88eb10fd009e012806320b641bc485802702ad026e37d8521072e083c1c580b902de155203cc07d013a013403881fd002e018c57f88c900f2090c070809b137901e6012830b041601e44de890b062e1b4a03ec0b5010a11cc0238521002e018c03888d105f61aec404820b0df602840fb807d20de0dac20287f50d061a2c3f140a1802e028205ac047002e018c87f8e6d0143183c055406780ae005c031807100ce078411880a1008e43fc1a98e6d0156022c1f481a30335028603881e10462005c0fe809d15c201340608353079203c204ec01700e208a403c822080cf015c00b807100ce027417d823100a6030407881a30e510276038806703f207f400b806311a202740dd8209046201e40298259009a049c57f8363073210140d38505103a0c34157856d0dfe1a8c8408443093502760fe80630442090c026809b15fe26f4464810f01ca009439480b480f30874118805280cf021403880670c1e08a2033c01700c601c4468807905f60fa410480ab03ee019c03ec48b091a0a7a033c33f0d76011c239830d0182147c2b6806701ed01e6023801700c62bfc4e8808b0a26090a02bc01700e2042402b822b05f6021403880170212015c03c8237002e01c4084822b11a2077c0ee801700c601c417d8aff015e07842398221037201f404e80b7014203c428d8505103a409432e817281e3188c080407d80c606e420282fb15fe02bc0f08221044600ac07888970976043403e826703e501f603e84e70c0a2a3203ec00b080a04f4132807d0c31043609a8133092a1284742830c81e306e420281e105f62bfc0f688c901e22734302810d02920a7c0ba914282130134023806d844208b4029405780f2015c0dc801700c601c446881df03ba101423b806d02b20424105821d005602ac0f68139026204cc0b8840d07ce129c28d84b5096607445454171805604d473681830b4e1862084c0630372101417d8245013620044de810f08421f0413281090c31056603888d10372077c202847703ba005c114822104160824116805303d604e48a184dd02b2000c2d189b282b31864307818282730a7c3e089e1052e1862073c08b024501e602b801700c601c40ef81dd00f208dc11581e104420bec0268aff015e039c0b880a1027208ac0f085211d4904e60dc81df0bad039e026807111a206e420284770a4200ac1df816f01ce04e4249837e82732bfc1b180f9a11a126a073c4950d46) (ReplayFast.packedGroup 6 0x14029875d008e02b4263875500020134041837501c6010c38e8041037d020e4f187f10f8e1fbc3d687ed0fa2109428083af01263f641e780cf0c2617a4093887901550136029875d0002025c02384c70002038c021846b0e3a010404182da808f00143aa8001008e0a1c0638729025204941ba896700ee033c04d4047800a1d540008047025200141008209010a07c40624047800a1d7402686190eaa0004266821706ea0d644f180930fda1fc40678dcf0f9e1f1c090807703f6259c133873b0d723c9c023409b87f6022a04bc0030035024e3c589d280e700142ea406d8826006a029c00104dd010e00084cd0085011e348869b12ce00762868210800700140294001808e0004100823c8003000402380030ab615a42b081ee800300740988011060e0002012c16912cd0076012801c80a71d542098374803b007400181fd00a601b405e80b700e60804264407383fa01b402385fb020e280c086822f047203ac13281b9005601cc06a4053803a0474104401d8396011a001c025008e000c2fd801d032609a40ea8874803b000c02382010156047445b4003808e000c087832d01f2089a001c003128a04248ab4003808e072c07c80df11a21012000c5590402024c05b80bd021e16f44a28001003a00140d386fb09ca0b8c18586bd106e21046e78e791efa260c4f189948003251404980b7017a00ac0ee80250126043c05e80b7128a000408e81bf008e000c07e80df03962344111805304be03c40dc82330e31014e00281a70b7a04c42eb82470e1e0b8c44490250d7a13f441b88411b9e39e47be8052800304042d685af0b5600041214093808e013610088b680030014000802b01fa01d43fa81a6808f025c0268093041a1a3402340978c32076c16a8218810f0b543ae40538a522652027c73b088e0c943ae404d83f2069a023c0e1012602c413640258232047c0128201013602aa012c005008e079c0f881f50406009404581190226047c0e5861905aa0804102849c808f001401280870102022c0ed8119065a044c08f8229044204340848233041603b40158aff1bce0bc402340258232081a00cc21d046a014a002c60f0a1e0064002804f009a1b7405d8025012e02ac04e8ea10396268422c815b0786183c012809d009e001400c809703961b9c0ad8273086a23ec8aa8db71b66341c124857911f9027604e860f000a025c0558613004a143c4fb8019009e1a4434087170c7a16cc05283eb0ad602cc07484c5074102963078005012e02ac4fb80190d021aa4012804d01761b74287804f028a072c0f084e1046a0adc0d1812d0166055204ec60f0032072c1af409793ee006404b85a9013a0f7c38b409d8c1e143c4fb80050dda0ff443d4097800a00644fb860f004a143c00883eb076e094c38b81cb0d2209cc0278399086a1bbc04b824911fa342c3248302812f001430786ef003209cc1e081c11a9a353c67485d1140206ba012c167067a0014307804d0176006436e89f7009e025c055826b0206040438b80250bae0e7c1488269019a0d0204bc0190396183c1af80f90c1e27dc00c8005004a0ff42eb4005803209cc04b80a501a2001404e83e3002e013c1e081ad1996331c09c89db0ba2332204bc0a9012e006404e83e301f62704061823c81a3029400c81cb013a1c1c1f1804f078208f40e481ad190631f463a81390a8208c41158c7f101a302416c8c6e814b02a400c81cb013a27dc1f1804f05320d7c052839901a2056a054c0190396027438389f707c60f54027815708760d7c052854f01b602a409d80b2800b025c00c8273009e0f0444f81af0ede1dd43bc87711cca1ea439b878f000a055c12482e0800b02741f1804f000a059c4e08298800b025c00c81cb013a1c1c1f1804f078208f40618299000a1504126823302720c446d240c393ee0064027829d04921cec3628278800b02741f1801903960d7c4fb80c3002e013c1e082990a820aac15981ad23022d9c66f81eb01ee001464641c19a86339c6a281c50afa277a04bc04f03820a843ae809711a60a2204bc2a1013a0f8c00c81cb06be27dc052809705590a860e089f7003202741f1843b01f60a744e08375154e1cea0e0c019013a0f8c11e89f7009e070404e801905420f8c11e840f055a059c0e482b0856702741f1801903960d7c4fb8017057e1c5c2cc87ba85632a1c0da8994855b02741f1801903960d7c4fb804f014a06b44328cab0c7602ca150c09d07c600640e5835f13ee0a8415580a5012f025c1cc42ab81f204f40f742a1803202741f1823d13ee013c0e0c0fb053a0b9450b40a58c8602920adc643038100960ad8024853f190c47b41ff83fe00920edc1db00490a761bd80248533190c1b642978c86150a137c26f004906fe0df8024852b190c156405d8c860ac402e413785621cd2005c13700150a4e197800a851f0c6c005428d8c86416a144c44f0049093e1278024850f117401242858702009213bc6431e0d09ae73b802483df07bc012403d8c8600f2134c8e90049099e232802484c71aac005426180160c3c012425f939e009212cc8cd001509461f28024848b0ac41504241935e009211bc6430c0d01860308024844f213401242198562220a108c00b115a0092106c54d001508264168024840f002c454802484030cc401241f9801614f401241f38fee))) (q (q (ReplayFast.packedGroup 6 0x2b82000c29f000104e61388000826f0004002829680d3001403441338002001414a405d80ba0002098c00504ad04b6002834c825700141a24129851a0002042c0050109049e0028a60824309dc000403d800a00f4000410d8002001420a4109896e0002083c9a9000104160008005046d040e0028c9a82030bd400040ff8e46000207ecef3000103ee0bb800081f300144bf40f78376000207ac9c9000103c6002889281db184400040eb86560002074c3830001037e853800081bb2e9400040db95f6000206ac143000103460028188819b2b5c00040c982e20002063c825000103160b780008187295c00040c191aa000205dc16b000102ce2f580008163197c00040aba1ce0002054c9010001029e7598000814b3e64000409f8fae000204ec6170001026e30a8000812f193400040938b7e0002043c2490001020e329800081031924000407b884e000203ac657000101b6328800080c7192c000406188560002029c42f0001013607a80008097196400040498cb60002023c5c1000101162188000808700143aa40418166000201bc005130500b6002891e8053001400080290e7a068c0468001000a10bc3aa82490a22260a014c001000a10bc207843712fe1424140402398660634194401d946a084a005c255051d0006002800103b6002c3aa873b004600740148375005a07fc0958037088e10a45c440378426076c005873b1e4e21443ad8023003a00b40958ec5000100b6002800b0eaa076c39d80230eba140479481db0016008c0238213088d00a600280c7000206b40058023003a06cc3aa875d13c61fb46e781db0e76013c012cf2703bd008e002800b000210b4063817880431b14109401d800a076c005873b0eaa000401480c703fe0dd41d7801d06b23ed43098011060e2074012401d80020a14014400b8016007401082070412021c2b94021800a002c0ed801d132a000401081cb039a18644de82d50192084c12a8b2512490086002800b03b600744ca8201000207940d2820b05d226f40228104803b0014000802303f207cc183801d03ca08241058003137a012414e8619026e317a00ec00503e61b2412883070402000401185950f4203e41204015800a088c025822480170014000852303b6005441b88411b9e39e46e9898309da28d410082e30015005686c80150d7200740db86910396073c30c869b05aa0984108850d0a91007634881db0396186434d82d5003a264200ac1a5000a000429181db037208240f2809f137a01040fe822b045a06b407f4003800a008400a89bc8003000c0a48001197600b400181f10412046c0fb807a805b00b42ac8003005a085c03d402d80061bc40168043009a01c401b81fc809b000c01680010292332a021c001009a2d8464f8ccb196e030409881ed198e33240218c88809b00140a68589025202f457f403780020534031823b024d00b61998001005a006c01b804d00a604cc09e8ce280a7237409c8cd8809b0ccc2de837d11ba04e45b4403780020ccc00180370b7a014a01bc001005a006c19980030de200dc026805382922372026c00101ba04f46708cab197607b4647804380b6187a01bcb6d027a2d92016c0010006103c0a4802c80070014001804d006e033c029899512fe010c49282ef00c21da4072898680c70014031831c80c3001410b8003009a014c4ca8043124a0bbc01b80cf00ce06044e8876d0ab2215c12786f70c260042021c0e1006f0134000803704de265201bc005009a000c000851700c225fc45288a300da0a6c0218987075e0574793885110a621543e3875b0f3a1f54040840f042e3dec1ac8fd90c3a020c03a807702360aa442e87511e2a058412d8a45006e06c203ac00500060184000815d1e4e213c428879d0102085c42987d512fe228c02189871fb2184c362829b0e3a048405e8011016e1ff401581651c8a0b544c686190552076403a86a91c7d020e001806105361f941544081800a0004451804312fe0204532801a81030004093812500820682021c001099a010c09280411cfa024c0c8802789ee009a036c04d00060184492800300c200040368987099a049c03b84d480db01b41ac82ca809b00140268983010225ec04b8083123e01b420c83248107001404b804d010225ec4c1800100da106419c87ed1b9e020a04bc0e1000a013447980028103039400284cd009a260c449800300020494093804100ee020404984d5123d024e73e870c809b000402684cd0126049c00d84250115024e072804d8126013428080031242262c04b80cf13d21fb4294409780da10941924093809a140400080e102ba024c4c588c500d9024e00080e10e3a13340218203024a01048ab86d680db085c0008196809b01341008003045208940e5893b0505013602680cf08260ebc001800100da085c4f183590fda1f441fc86130126373c29188ef125228f451a82e3014d024e1d78501082602b4000804d019e01b410b89e30fde1eb41e785e9128a02f405b87fd10de3a82026c4130002024c026404782f6013a001c0050eaa014c3ae8501000214a43f8875b02c601dc00184cd01ca049a001c04700a61d742238001000623bc026c2170035011e00280530eba011c3aa8001009a103c266821702222bdc1ba87ed075e0d643e88dcf07f2184c04181950e75020e793815c809b) (ReplayFast.packedGroup 6 0x373c37b802105ed010e00e85bd01ea03fc41b85e90d6a1a441cc8391136d00b60168449014a1102016c02d004a010c0d180f3014a02ba021c02d004a0674072844700861022016c613009e111c01086f310a21f3c053802d0d79013e012817b034603942248043080e0d5c165404389ee13d477c828f04aa2c9201bc01d098e0094207805300f604140ce84c505fa111c28480b11df2052c01b84f70776039420581d7008618641478a43137643cc4b34043829616a438b8175051e02d421f4037803a01ec029840f01ca11aa012c037004a0074029807b020a13140728050804b00dc012844700363e341658017106e1d5c1ab80a70d7a058c26285bd08f900de00e80250de21d74030804e804b007401b875d00c22bdc3f68dcf0042009407a8374806f084c021803680a3110429b84e308d5010e37881b90d8a137c076802c806b038c01a84f7089233041674037803a0dd408286f101ee084c17980c30432033c38e801d05e600dc066835701561b1437c88510f3a1f3c00d80171e861af415286910b7a095450f83a70112007a01bc01d0156131201ac44901c62694167402d8b7a02c200ec043005a007407c805d042500760168035027614240478047008a00dc05388371b9e007201ac02d02760672016c035005901164e08fc30762235c2f48691081e184c06340398d8a03b201ac03501f200e40a2899d006d00e601a80f916f61db442b82e701e2421c7be8619033e00da01ac373005900a62c180548033086c67e4015811a1cea006c08b06dd001e141800d006a15dc022800700aa025c10e80290dbe300c602801717fa08bc01f801517bd003600c803504fe003200cc0350aee001c02a821d001a09cc13e8275176e2fbc09a8182801b08740038045006a15dc014859b03861dbc3b88e650f1e445c0068019046608bc5ee40198622092a006c57703861ddc3a2859b012e300400b8bfb007e003408f8b291679003604b8bca800f0164023821d008a025c01a800d002e00640288577045e016c5978b4300720d5400385a080b715dc31080330eee1d14009807f00b62eaa028c5bd169630bc59c8bb5129a243200cc21d043616f4036400d808a00d42bb80970052016402f8a4f00721ddc3a2800d002600645cf400d808a025c014800d003236aa006c045006a025c02f8a4f0eea1d4c2bb8355001a00e4014858f00e604b4028847b003231a413e814680bf0874014801918010166023808a806b00d40428045012e087410d802900b2342c5eb8d03045e339402f806b1831017e014821b00b200d4089821480b300d402280970436047c63f8035023e021410d8c77045e00d408f8045043a086c02c8c6f00d62ee202cc21b006a047c08a8c08806b011404b821b006a016400b805f120501660228097043600a402c4035808a025c10d8029006a016600c8d0a806b011404b821d043616f400b805900c608bc01a8b4116e62ccc5b7806b80762d4416040358b7a00d40358ba91826118c60b406b95ba1cfc3a08e650e920b044764063812e34145bb8c1b17b600ec56e8ed90581016610d811703fa08ec63f4045843a086c01485bd008a33a402c8063022e01aa031c01719ce2dc41be8bd3182a2c2c3a5874322650166022821b005233a408f8c70808b0874022802917d2016459a811f177d0166022821d00522fa400b8be706fa1d3402c8bad022e2efa022c5bd008a018c0c380190021018e0318017012201bc6108117193d01be04880070b7a011400b807506fa01bc08b8b5880eb087410d874d168a01b608b8898808b00e40148063000e02442d0806d022a0112036cc23045a344a031c57706a901560488354808b047c605402980ea0154022821b043a018c0428d4917ce339c014857700da166c6108113193d01b613f86df1a8d018e022821d043601d4031840f005200645f58ceb170a24340038d3a808b01d4036804500aa350c038840f01f6017e2de8874808b01d402a806d1a8601c4114840f0052046402f8045026201ec39480f880bf00a4045405580520de420785bd0666114a00ac05f0b41004e2ba83548007004c2de8029012a146c0438047098a142405f80150162000c02a86a9143e005c042801b0256028c0d18351017622cc54380ca817711cc0c280bb0021000e04a80130b7a011c0588015010e02fc2628003150e264423681b901ba1ebc09983570256266c00b847c8267262c28a87de8163131422081328007021c04a8013008e072c2628283042608f40f181e10346000c75a8c9f18e2442c36f8a0911c10056043809500520abc53f40138052050c0a580870d7a02c442185e90f6a0c4c1718013050600520a2cfc313821c542c682588287025404380bf0372389205fc7150eca0b8c05f84da8203008437a4095812a040209ec3630c0a38fa044c089029d04ce17e812a8203021c0808213124a0bac54c877b132a059411f81588203021c01482e502022a1c3d789951c723f1c492808d061604cc69b410984aa007c30c4095827a02544f58108812b148c09d802902120b8c172817312221a4404a8159031604cc750843f0d5e074a09dc13b027a00b41758108827b084c1728108827703e4043813b01e2136c1718764827704ec0438037005a2a1c109413b810e04ec54c80368277021c4e087150c1a2a8c12c4005800a)) (q (ReplayFast.packedGroup 6 0x63c00c40058062000c00080410c32072c0028079000e055400d8d851a1e008c0078ba303ee022c0238db8801f000401982ff0ede1dd43bb874f0f521d1406982df15ba016c0548994800f000402086190396001403c8017000e01ac6418ccb0b06202c3b787750e9e1ea416f80a101c21c7460880d30b360fd45e78137019202dc05e811b00ad001e0e58001034e047445b8221006e001c35e88371082373c73c833902022652002cd53195633b400b8117023a3524613802917d90006018800105c60014185823f124a2c347e381530ece1e74007400585c600ec01087ed0fe21e643e78ddd001e1ae2000c00300260014000801f00761e1405485bd0116009200fc013000a000435786b1114610fc01380d50b7a1af441b8e390f320a94154825503b20a4c1238fc701c22492002c0030c260014023802b0c7e007a015c0470fb50016309800300fe00143ed801f800622844528987004e1af441b883f0f321f4441382a505520164025825506b62bbc149877d04ba0152002c08b0b7a00b401380050d7220dc3cc82a903b222f40fe4005805a009c03f89870086001404585bd0bf6020c348801f14321e7c15282a904aa07644e281cf03f9007e3488027000604fc00788350f3600f424087ad003d009e013802b124900b601087f10f9e1ae401087ed0f3200ec0028ddd006e003a002c003000a01ec17187db0b7a011c03f808b005a1a4401287250c2600fc034805d04262482012c4ab0972009201fc00300f60b8c3ed80470116024c2de80210fe6209c3f687d10076017c036804906ae0d7406785e9004a149486281c71d4212b430c81990396069c638402d800a1e4c0104005805a00ac002400f827e1a4415289e702110016002800f00de1ebc6f6813f0d221e644898618805700ac109402d924a018c03380271c85000e20780030219004e36380130f96038418586b1136a00b2009c1a702aa32ec655801706c20abc6658c8304e63b0c4058583007e1d8c3bb804f0e8a022c5b6801315ba2f3c0888c1080ff0e6c001407d8892000a007cf03001d008e011800e80bb0174007407b836a003a03cc1a9001d0076531801c80eb1354007407385da003a037caa9001d01b64dc801c80d744a4007406986e6003a033cf95001d018e551800e80c3033400e405f9f92007202dc0c100390166424801c80ab02cc00e40539536003a028c3370039013e19a801c80870ebc00e403d8a06007201dc501003900de188800e80570b94007402785d6003a00fc3cb0039005603d801c801b0b54007400985d2003a002c313001d000e0078003003a0034004819d000a01ec0728047002a01046dc8e9b006d00560468009801e0074006800500f600240d3804711f224a435e88371072373c3d682ed0a223ce45cd80db147a132c26b808106e1003600e8015000b039423584e3000a0a2c0138125003e0032013c01d01ca11ac27180050516009c2b580e7043a00ac0de88a30196018452f402b81ca11ac1de802701ce040c2b5821f062a0eec015876b0d0e0312015c00f01ca11ac01380e70ad6087418a83bb09ee13d417c80b905aa035c30c4027800a039423584e305160be431f8040800b039423583bb077a0bf40048869004e02c404580e700ca02f4038800500fa01a430c82af078d009e07282f90c7e01040aa400d8012249405e80b7006a1c74451802b004e1ff2004c0090017003c17580a7106e38e43cc8fc502fe0a940a5816500150026006800900620bf4262808b01b214d41b780bd0a1216f4038812722ce043c17c846b0b1613d401d86df151a04fc0be403b928a01e43d1400d82f607a40bd81a7007900260188009001a039a004c0090062003400e807b0452183411080070246021401b8db91a0e2ffc61886df0872015201bc1d70251003601880e4801301c4006803100120074023807b03ea07c46bf400d806e00c40bd8151001900de00e803102f6006c03d8067098a459a018c003001d0086556801c803f0074030801a802b01ec00d400f801e007c01084d90e75003e00e875d001e018428085270fe21f3c3ad87ef0f5a008439d86c7002a0dd435c815f0d221bb428689670fb2120430c83cd039602b4114400f803e008439d830b003a1d7403085010a4e17a400a8375075e1fbc3d683cf07fe00ec3f988270fda1f4426380210e7617f4306856d0d8e007c39787270e221c2c30986e110924274431804b00920d74067810b0122024c258874b01a23924007833b028205b412d812e805b3b0425e86af033210fc4f84015803e008400a401f803e008439d84c704c6067c1228618803f00743ae80610a02149c3f687f10f321f3c3ad81a71bba1ae40b186bd003604fc0188691002e03bc4b3801f2012186200fc1cb003e095415387b7225d009606c8017074d00860128021034e00743ae80610a023ca41094021803a1bc401b802d01ee0dd4010835710921f5442986f309a6128a010c01d004a00dc378802d01ee0dd402780510a5e0ebc2638139002e09ec0d1802101ea010c3ab9095074d014600e83af0a6a04e4262404f803a00b41ba83af0de203dc01b84c70e5e1c9c01285330a6204e409585bd0086132c36186c10d8a013c2f485fd0dbe012c04f81211b82208c1ad87ad05ba0f2c3d3857f1c81013e35f85bd0de21e8c34886b5106e) (q (ReplayFast.packedGroup 4 0x158400040058aa2000600580110032000400385bd06ae004c2368004800f00240038015027900060068017000e019400040038012000c00a88c08033001c00b800d0bb500160028ff8801f206c000400b8012003c005804c8027004c00789908013003400b80070012083a00bc0070062022a002c5190026003c0028928802b004c00788b28027002c00280030012004c00a86191f12248c49080731496037a00ac03100120014005800f0002001c00680131242022c10781cb11a201cc026806100220d5c0324013801a001c0048aa51eae01d477c8053027e1a4403b86190752083c0e5819b0355003e0068001001214e2006c007000200c413d4009800e131400040078016001400380470d7a20dc3e780e91f1a2482003c005002a011c00480070002000c00287151f86270434885e90d6e031c41b86131c720c847e38868801700c403e8000801300040a5828300123f0c11f82a303a100260028007801624a2002c003000200c4145819d002a00d40238045000a22d4458898b0a2a0d6410981b90d7a041c7fc80eb106e20fc028846f013a026c3cc87c910060aa407e878301310016001803100020a2c10980090071000e2848001800a09cc15780010082003401880031b0a005c6be8cbb023e045c08e8d3518562fdc00e8091005e) (ReplayFast.packedGroup 1 0x204fc0058ee48003002400780030002001400386ac80171a44001400183960002004c0710001000e0038005000500064688000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30642 : (runProg 6 (evenMask 217) (s30642,get4 s30642 0) p30642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h27 h30 h60 h64 h76 h78 h84 h87 h88 h91 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u12 Z1423 12) 27) 60)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s30642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5802,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2032,Z7024,Z2032,Z2032⟩,Z2772⟩,⟨⟨(R u84 Z173 84),(R (R Z4148 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u30 Z1326 30),(R Z6244 u16 16),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2175,(R Z7305 u16 16),Z2175,Z2175⟩,(R u49 Z2902 49)⟩,⟨⟨Z360,Z4827,Z360,Z360⟩,⟨(R u87 Z1607 87),(R Z6548 u28 28),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),(R Z7467 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3242⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z5168 u14 14) u78 78),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R Z1858 u44 44),(R Z6823 u88 88),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u49 Z2531 49),(R Z7755 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5976,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2058,(R Z7111 u88 88),Z2058,Z2058⟩,(R Z2810 u23 23)⟩,⟨⟨(R u65 Z227 65),(R (R Z4169 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1371 27),(R (R Z6291 u16 16) u64 64),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2216 43),(R (R Z7337 u16 16) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z400 u88 88),(R (R Z5066 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6684,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7611 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z823,(R Z5218 u22 22),Z823,Z823⟩,⟨Z1884,Z6872,Z1884,Z1884⟩,⟨(R u49 Z2579 49),(R Z7811 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z6048,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2080,(R Z7182 u16 16),Z2080,Z2080⟩,Z2834⟩,⟨⟨Z289,(R Z4318 u22 22),Z289,Z289⟩,⟨Z1503,Z6376,Z1503,Z1503⟩,⟨(R u107 Z2269 107),(R Z7374 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u12 Z463 12),(R (R Z5117 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1769,Z6733,Z1769,Z1769⟩,⟨(R u49 Z2491 49),(R Z7668 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3352⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z5459 u22 22),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1943,(R (R Z6922 u16 16) u28 28),Z1943,Z1943⟩,⟨(R u60 Z2645 60),Z7840,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4000,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1286,Z6148,Z1286,Z1286⟩,⟨Z2096,(R Z7252 u28 28),Z2096,Z2096⟩,Z2867⟩,⟨⟨(R u87 Z334 87),Z4720,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u30 (R (R Z1545 u14 14) u22 22) 30) u62 62),(R Z6464 u88 88),(R (R u30 (R (R Z1545 u14 14) u22 22) 30) u62 62),(R (R u30 (R (R Z1545 u14 14) u22 22) 30) u62 62)⟩,⟨(R u109 Z2314 109),(R (R Z7394 u16 16) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R Z5148 u14 14) u78 78),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨(R u107 Z1815 107),(R Z6772 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3439⟩,⟨⟨(R u84 Z972 84),Z5642,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1984,(R Z6961 u28 28),Z1984,Z1984⟩,(R u113 Z2719 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1070 87),Z5819,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2046,(R Z7053 u16 16),Z2046,Z2046⟩,Z2776⟩,⟨⟨(R u84 Z183 84),(R (R Z4152 u14 14) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1337,(R (R Z6256 u16 16) u28 28),Z1337,Z1337⟩,⟨(R Z2179 u44 44),(R Z7313 u16 16),(R Z2179 u44 44),(R Z2179 u44 44)⟩,(R u113 Z2930 113)⟩,⟨⟨Z369,Z4876,Z369,Z369⟩,⟨Z1614,Z6608,Z1614,Z1614⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7475,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3258⟩,⟨⟨Z753,(R (R Z5174 u14 14) u78 78),Z753,Z753⟩,⟨Z1864,Z6833,Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R Z7760 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6005,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2062,(R Z7131 u28 28),Z2062,Z2062⟩,Z2815⟩,⟨⟨(R u65 Z237 65),(R (R Z4173 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),(R Z6304 u88 88),(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59)⟩,⟨(R u107 Z2228 107),(R (R Z7341 u16 16) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z405 u88 88),(R (R Z5072 u14 14) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6696,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7642 u64 64) u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3318⟩,⟨⟨(R Z827 u78 78),Z5259,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1888,Z6886,Z1888,Z1888⟩,⟨(R u113 Z2602 113),Z7819,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1221,Z6076,Z1221,Z1221⟩,⟨Z2084,Z7191,Z2084,Z2084⟩,Z2844⟩,⟨⟨(R Z297 u78 78),Z4426,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1513 u94 94),Z6392,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2298 45),(R Z7380 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z495,(R (R Z5121 u14 14) u78 78),Z495,Z495⟩,⟨Z1775,Z6742,Z1775,Z1775⟩,⟨(R u49 Z2499 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3373⟩,⟨⟨(R Z908 u22 22),(R Z5505 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1962,(R Z6928 u16 16),Z1962,Z1962⟩,⟨(R u84 Z2667 84),(R Z7847 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4122 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1301 u91 91),(R Z6168 u64 64),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2100,Z7280,Z2100,Z2100⟩,Z2872⟩,⟨⟨Z341,(R (R Z4757 u14 14) u78 78),Z341,Z341⟩,⟨Z1576,(R Z6474 u88 88),Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R Z7428 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨(R u45 Z633 45),(R (R Z5152 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1828 107),(R Z6776 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R Z7695 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3464⟩,⟨⟨(R u84 Z1019 84),Z5716,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1988,(R Z6976 u88 88),Z1988,Z1988⟩,Z2734,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z5843,Z1077,Z1077⟩,⟨Z2050,(R (R Z7067 u16 16) u64 64),Z2050,Z2050⟩,Z2783⟩,⟨⟨(R u1 Z195 1),(R (R Z4156 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,(R Z6269 u16 16),Z1347,Z1347⟩,⟨Z2198,(R (R Z7320 u16 16) u88 88),Z2198,Z2198⟩,Z2946⟩,⟨⟨Z383,Z4885,Z383,Z383⟩,⟨(R u30 Z1627 30),Z6640,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2382,(R Z7488 u64 64),Z2382,Z2382⟩,Z3263⟩,⟨⟨Z772,(R (R Z5182 u14 14) u78 78),Z772,Z772⟩,⟨Z1874,Z6856,Z1874,Z1874⟩,⟨(R u113 Z2555 113),(R (R Z7767 u28 28) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1188 87),Z6012,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2066,Z7158,Z2066,Z2066⟩,(R u87 Z2820 87)⟩,⟨⟨(R Z269 u14 14),(R (R Z4185 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1466,Z6328,Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R Z7347 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2480,(R (R Z7649 u28 28) u88 88),Z2480,Z2480⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5264,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1898 45),Z6893,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2612 113),(R Z7826 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1226 u20 20) u23 23),Z6096,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2088,Z7200,Z2088,Z2088⟩,Z2852⟩,⟨⟨Z309,Z4455,Z309,Z309⟩,⟨(R Z1517 u94 94),Z6420,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),(R Z7385 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5138 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1780,(R Z6763 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z7676 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3401⟩,⟨⟨(R u84 Z923 84),Z5604,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1970,Z6932,Z1970,Z1970⟩,(R u49 Z2682 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4131 u14 14) u22 22) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1306 u91 91),(R Z6194 u28 28),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7295 u16 16) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2880⟩,⟨⟨(R u87 Z345 87),(R (R Z4761 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1584 27),(R Z6482 u88 88),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2323 109),Z7436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3211⟩,⟨⟨(R u109 Z659 109),(R (R Z5158 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1841,(R Z6781 u88 88),Z1841,Z1841⟩,⟨(R u49 Z2523 49),(R Z7732 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩,⟨⟨(R u84 Z1029 84),Z5737,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1994,(R Z6994 u28 28),Z1994,Z1994⟩,(R Z2757 u22 22),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,Z5956,Z1127,Z1127⟩,⟨Z2054,Z7076,Z2054,Z2054⟩,Z2795⟩,⟨⟨(R u1 Z213 1),(R (R Z4165 u14 14) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1355 u94 94),(R Z6276 u16 16),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2203,(R (R Z7331 u16 16) u64 64),Z2203,Z2203⟩,(R u60 Z2961 60)⟩,⟨⟨Z390,(R (R Z5062 u14 14) u78 78),Z390,Z390⟩,⟨Z1661,Z6674,Z1661,Z1661⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7577 u64 64) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3298⟩,⟨⟨Z776,(R Z5209 u22 22),Z776,Z776⟩,⟨Z1879,Z6863,Z1879,Z1879⟩,⟨Z2574,Z7803,Z2574,Z2574⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1192 87),Z6032,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2076,(R Z7174 u16 16),Z2076,Z2076⟩,(R u87 Z2828 87)⟩,⟨⟨Z277,Z4224,Z277,Z277⟩,⟨(R u30 Z1472 30),Z6340,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2238 107),(R (R Z7356 u16 16) u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5097 u14 14) u22 22) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1754,Z6724,Z1754,Z1754⟩,⟨Z2484,(R Z7662 u88 88),Z2484,Z2484⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5299,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1925 109),(R Z6917 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),(R Z7836 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3978 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1258 27),Z6120,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2092,Z7240,Z2092,Z2092⟩,(R Z2861 u64 64)⟩,⟨⟨(R u87 Z329 87),Z4620,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),Z6440,(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u45 Z2310 45),(R Z7389 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u107 Z551 107),(R (R Z5142 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u43 Z1789 43),(R (R Z6767 u16 16) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z7680 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3433⟩,⟨⟨Z936,Z5631,Z936,Z936⟩,⟨Z1976,Z6941,Z1976,Z1976⟩,(R u113 Z2708 113),Z3707⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4140 u14 14) u78 78),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u30 Z1314 30),Z6220,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2890 u88 88)⟩,⟨⟨Z354,(R (R Z4767 u14 14) u78 78),Z354,Z354⟩,⟨(R u87 Z1600 87),(R (R Z6492 u64 64) u88 88),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2327 109),(R Z7445 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z665 u78 78),(R (R Z5164 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1849,Z6800,Z1849,Z1849⟩,⟨(R u49 Z2527 49),(R Z7748 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3496⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z5746,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2017,(R Z7015 u64 64),Z2017,Z2017⟩,(R u126 Z2762 126),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5803,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2038,(R Z7026 u64 64),Z2038,Z2038⟩,Z2773⟩,⟨⟨Z174,(R (R Z4149 u14 14) u78 78),Z174,Z174⟩,⟨Z1327,(R (R Z6245 u16 16) u88 88),Z1327,Z1327⟩,⟨(R Z2176 u44 44),(R (R Z7306 u16 16) u64 64),(R Z2176 u44 44),(R Z2176 u44 44)⟩,(R u113 Z2921 113)⟩,⟨⟨Z363,Z4834,Z363,Z363⟩,⟨Z1608,(R Z6560 u28 28),Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z7468,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3244⟩,⟨⟨(R Z750 u11 11),(R (R Z5171 u14 14) u78 78),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R Z1859 u44 44),(R Z6824 u88 88),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u49 Z2532 49),(R Z7756 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5980,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2059,(R Z7112 u88 88),Z2059,Z2059⟩,(R Z2811 u23 23)⟩,⟨⟨(R u65 Z231 65),(R (R Z4170 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R Z6292 u16 16) u64 64),(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R (R Z7338 u16 16) u88 88),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59)⟩,Z2982⟩,⟨⟨(R Z402 u88 88),(R (R Z5067 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1676 u88 88),(R Z6685 u64 64),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2435,(R Z7622 u64 64),Z2435,Z2435⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z5221 u22 22),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1885,(R Z6873 u64 64),Z1885,Z1885⟩,⟨(R u49 Z2587 49),Z7812,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6052,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2081,(R Z7183 u16 16),Z2081,Z2081⟩,Z2840⟩,⟨⟨Z292,(R Z4338 u22 22),Z292,Z292⟩,⟨Z1504,Z6380,Z1504,Z1504⟩,⟨(R u107 Z2270 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u12 Z474 12),(R (R Z5118 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1770,Z6734,Z1770,Z1770⟩,⟨(R u49 Z2492 49),(R Z7669 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3353⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z5484 u22 22),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1955,(R Z6924 u16 16),Z1955,Z1955⟩,⟨(R Z2651 u20 20),(R Z7841 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,Z6152,Z1287,Z1287⟩,⟨Z2097,(R Z7255 u28 28),Z2097,Z2097⟩,Z2868⟩,⟨⟨Z335,(R (R Z4751 u14 14) u78 78),Z335,Z335⟩,⟨Z1572,(R Z6466 u88 88),Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R (R Z7396 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R Z5149 u14 14) u78 78),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u107 Z1818 107),(R Z6773 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3460⟩,⟨⟨(R u87 Z981 87),Z5649,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1985,(R (R Z6972 u28 28) u88 88),Z1985,Z1985⟩,(R u113 Z2720 113),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1071 87),Z5828,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2047,(R (R Z7056 u16 16) u88 88),Z2047,Z2047⟩,(R u126 Z2777 126)⟩,⟨⟨(R u84 Z186 84),(R (R Z4153 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1341,(R Z6262 u16 16),Z1341,Z1341⟩,⟨Z2195,(R Z7314 u16 16),Z2195,Z2195⟩,(R u113 Z2934 113)⟩,⟨⟨Z372,Z4878,Z372,Z372⟩,⟨(R u87 Z1618 87),Z6612,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),Z7476,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3260⟩,⟨⟨Z755,(R (R Z5177 u14 14) u78 78),Z755,Z755⟩,⟨Z1866,(R Z6838 u64 64),Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R (R Z7762 u28 28) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1185 87),Z6006,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2063,(R (R Z7136 u28 28) u64 64),Z2063,Z2063⟩,(R u87 Z2817 87)⟩,⟨⟨(R u65 Z239 65),(R (R Z4174 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u27 (R Z1386 u11 11) 27) u59 59),(R Z6309 u28 28),(R (R u27 (R Z1386 u11 11) 27) u59 59),(R (R u27 (R Z1386 u11 11) 27) u59 59)⟩,⟨(R u107 Z2229 107),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2992⟩,⟨⟨Z406,(R (R (R Z5089 u14 14) u22 22) u78 78),Z406,Z406⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6700 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7646 u28 28) u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3319⟩,⟨⟨(R Z828 u76 76),Z5260,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1889,Z6887,Z1889,Z1889⟩,⟨(R u113 Z2603 113),Z7820,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),Z6080,(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2085,(R Z7192 u28 28),Z2085,Z2085⟩,Z2846⟩,⟨⟨(R Z298 u78 78),Z4438,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1514 u94 94),(R Z6400 u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2300 45),(R (R Z7382 u16 16) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z505,(R (R Z5122 u14 14) u78 78),Z505,Z505⟩,⟨Z1776,Z6745,Z1776,Z1776⟩,⟨(R u49 Z2500 49),(R Z7673 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3375⟩,⟨⟨(R u84 Z920 84),Z5599,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1964,(R Z6929 u16 16),Z1964,Z1964⟩,⟨(R u84 Z2670 84),(R Z7850 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4124 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1302 u91 91),(R Z6172 u16 16),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2101,(R Z7286 u64 64),Z2101,Z2101⟩,Z2874⟩,⟨⟨(R u87 Z342 87),(R (R Z4758 u14 14) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1578 27),(R Z6476 u88 88),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2320 109),(R Z7431 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z5153 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,(R Z6777 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2520 113),Z7710,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3465⟩,⟨⟨(R u84 Z1023 84),Z5719,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1990,(R Z6979 u88 88),Z1990,Z1990⟩,Z2737,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1082 87),Z5853,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2051,Z7068,Z2051,Z2051⟩,Z2787⟩,⟨⟨(R u1 Z200 1),(R (R Z4158 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1348,(R Z6270 u16 16),Z1348,Z1348⟩,⟨Z2199,(R Z7321 u16 16),Z2199,Z2199⟩,(R u60 Z2949 60)⟩,⟨⟨Z384,Z4894,Z384,Z384⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6648,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7506 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 Z3292 126)⟩,⟨⟨Z773,(R (R Z5183 u14 14) u78 78),Z773,Z773⟩,⟨Z1875,Z6857,Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z7797,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1189 87),Z6016,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2067,(R Z7162 u64 64),Z2067,Z2067⟩,Z2821⟩,⟨⟨(R Z270 u22 22),(R (R Z4186 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u30 Z1467 30),Z6330,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2235 107),(R Z7351 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1731,Z6716,Z1731,Z1731⟩,⟨Z2481,(R (R Z7650 u28 28) u88 88),Z2481,Z2481⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5267,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1905 45),Z6895,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2613 113),Z7833,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z6100 u64 64),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2089,(R Z7201 u64 64),Z2089,Z2089⟩,Z2853⟩,⟨⟨(R Z324 u23 23),Z4456,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1518,Z6424,Z1518,Z1518⟩,⟨(R u45 Z2307 45),(R Z7386 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z509 u76 76),(R (R Z5139 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1781,(R Z6764 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨Z926,Z5619,Z926,Z926⟩,⟨Z1972,(R Z6934 u88 88),Z1972,Z1972⟩,(R u49 Z2688 49),Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z6208,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7296 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2883⟩,⟨⟨(R u87 Z346 87),(R (R Z4762 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1585 27),(R Z6484 u88 88),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2324 109),Z7438,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5159 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1843,Z6786,Z1843,Z1843⟩,⟨(R u49 Z2524 49),(R Z7745 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨(R u84 Z1030 84),Z5738,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1995,(R Z6995 u28 28),Z1995,Z1995⟩,(R (R Z2758 u22 22) u62 62),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3821,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z5960,Z1128,Z1128⟩,⟨Z2055,Z7079,Z2055,Z2055⟩,Z2801⟩,⟨⟨(R u65 Z221 65),(R (R Z4166 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1356 u94 94),(R Z6280 u16 16),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2204,(R (R (R Z7333 u16 16) u28 28) u88 88),Z2204,Z2204⟩,(R u60 Z2962 60)⟩,⟨⟨Z392,(R (R Z5063 u14 14) u78 78),Z392,Z392⟩,⟨Z1670,Z6676,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7587 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3299⟩,⟨⟨Z811,(R Z5213 u22 22),Z811,Z811⟩,⟨Z1880,Z6869,Z1880,Z1880⟩,⟨Z2575,(R Z7807 u64 64),Z2575,Z2575⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1193 87),Z6036,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2077,(R (R Z7176 u16 16) u88 88),Z2077,Z2077⟩,(R u87 Z2831 87)⟩,⟨⟨Z283,Z4232,Z283,Z283⟩,⟨(R u30 Z1473 30),(R Z6348 u64 64),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2239 107),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5098 u14 14) u22 22) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1755,Z6725,Z1755,Z1755⟩,⟨Z2485,(R Z7663 u88 88),Z2485,Z2485⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5302,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1930 109),(R Z6918 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,Z7837,Z2626,Z2626⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3980 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1266 27),(R Z6124 u88 88),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2093,Z7242,Z2093,Z2093⟩,(R Z2864 u64 64)⟩,⟨⟨Z331,Z4692,Z331,Z331⟩,⟨(R (R u30 (R Z1542 u14 14) 30) u62 62),Z6444,(R (R u30 (R Z1542 u14 14) 30) u62 62),(R (R u30 (R Z1542 u14 14) 30) u62 62)⟩,⟨(R u45 Z2311 45),(R Z7390 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z5143 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u43 Z1801 43),(R Z6768 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2512 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5634,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1981,Z6943,Z1981,Z1981⟩,(R u113 Z2713 113),Z3708⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4145 u14 14) u78 78),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1317,(R Z6229 u64 64),Z1317,Z1317⟩,⟨Z2155,(R Z7302 u16 16),Z2155,Z2155⟩,(R Z2891 u88 88)⟩,⟨⟨Z356,(R Z4800 u22 22),Z356,Z356⟩,⟨Z1601,Z6508,Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R Z7451 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3238⟩,⟨⟨Z724,(R (R Z5165 u14 14) u78 78),Z724,Z724⟩,⟨Z1850,Z6812,Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R Z7750 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5792,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2018,Z7019,Z2018,Z2018⟩,(R u126 Z2768 126),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5806,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2043,(R Z7035 u64 64),Z2043,Z2043⟩,(R u126 Z2774 126)⟩,⟨⟨(R u84 Z177 84),(R (R Z4150 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1335,(R (R Z6246 u16 16) u88 88),Z1335,Z1335⟩,⟨(R Z2177 u44 44),(R (R Z7308 u16 16) u88 88),(R Z2177 u44 44),(R Z2177 u44 44)⟩,(R u113 Z2924 113)⟩,⟨⟨Z365,Z4837,Z365,Z365⟩,⟨(R u87 Z1612 87),(R Z6562 u28 28),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),Z7471,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3246⟩,⟨⟨Z751,(R (R Z5172 u14 14) u78 78),Z751,Z751⟩,⟨(R Z1862 u44 44),(R Z6826 u88 88),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2549 113),(R (R Z7758 u28 28) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5984 u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2060,(R Z7113 u88 88),Z2060,Z2060⟩,(R Z2812 u23 23)⟩,⟨⟨(R u65 Z232 65),(R (R Z4171 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),Z6296,(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59)⟩,⟨(R u107 Z2226 107),(R (R Z7339 u16 16) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z403 u88 88),(R (R Z5068 u14 14) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1677 u88 88) u94 94),Z6690,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7633 u28 28) u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3310⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5241,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1886,(R Z6877 u64 64),Z1886,Z1886⟩,⟨(R u49 Z2588 49),(R Z7814 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6053 u88 88),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2082,(R Z7186 u16 16),Z2082,Z2082⟩,Z2841⟩,⟨⟨(R Z294 u78 78),(R Z4352 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1509,Z6384,Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R Z7377 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u12 Z475 12),(R (R Z5119 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1772,(R Z6736 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2495 49),(R Z7670 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3357⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5494 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1956,(R Z6926 u16 16),Z1956,Z1956⟩,⟨(R u84 Z2661 84),Z7843,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1290,Z6156,Z1290,Z1290⟩,⟨Z2098,(R (R Z7256 u28 28) u64 64),Z2098,Z2098⟩,Z2869⟩,⟨⟨(R u87 Z336 87),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u27 Z1573 27),(R Z6468 u88 88),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2316 109),Z7405,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u126 Z3205 126)⟩,⟨⟨Z618,(R (R Z5150 u14 14) u78 78),Z618,Z618⟩,⟨(R u107 Z1819 107),(R Z6774 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z7691 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3462⟩,⟨⟨(R u84 Z1017 84),Z5710,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1986,(R Z6974 u88 88),Z1986,Z1986⟩,(R u113 Z2726 113),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1072 87),Z5839,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2048,(R Z7060 u16 16),Z2048,Z2048⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z189 u76 76),(R (R Z4154 u14 14) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1342,(R Z6264 u16 16),Z1342,Z1342⟩,⟨Z2196,(R Z7316 u16 16),Z2196,Z2196⟩,(R u113 Z2937 113)⟩,⟨⟨Z380,Z4879,Z380,Z380⟩,⟨(R Z1621 u91 91),Z6620,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7477,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3261⟩,⟨⟨Z758,(R (R Z5178 u14 14) u78 78),Z758,Z758⟩,⟨Z1867,(R Z6842 u28 28),Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z7763 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3842,Z35,Z35⟩,⟨(R u87 Z1186 87),Z6007,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2064,(R Z7151 u64 64),Z2064,Z2064⟩,Z2818⟩,⟨⟨Z247,(R (R Z4175 u14 14) u78 78),Z247,Z247⟩,⟨(R u84 Z1450 84),(R Z6312 u28 28),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2230 107),(R (R Z7343 u16 16) u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5091 u14 14) u22 22) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6708 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2478,(R (R Z7647 u28 28) u88 88),Z2478,Z2478⟩,Z3320⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5261,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1890,(R Z6889 u88 88),Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R Z7822 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z6084,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2086,Z7194,Z2086,Z2086⟩,Z2847⟩,⟨⟨(R Z299 u78 78),Z4440,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1515 u94 94),(R Z6404 u88 88),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2301 45),(R Z7383 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5123 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1778,(R Z6748 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R Z7674 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3378⟩,⟨⟨(R u84 Z921 84),Z5600,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1965,(R Z6930 u16 16),Z1965,Z1965⟩,(R u84 Z2673 84),Z3671⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4129 u14 14) u22 22) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1304 u91 91),Z6184,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7292 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2877⟩,⟨⟨(R u87 Z343 87),(R (R Z4759 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1579 27),(R Z6478 u88 88),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2321 109),(R (R Z7433 u64 64) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R u45 Z637 45),(R (R Z5156 u14 14) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1837,(R (R Z6778 u16 16) u64 64),Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R Z7711 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3467⟩,⟨⟨(R u84 Z1024 84),Z5732,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1991,(R (R Z6981 u64 64) u88 88),Z1991,Z1991⟩,Z2746,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1083 87),Z5856,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2052,(R Z7070 u88 88),Z2052,Z2052⟩,Z2790⟩,⟨⟨(R u1 Z206 1),(R (R Z4160 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1349,(R Z6271 u16 16),Z1349,Z1349⟩,⟨Z2201,(R Z7324 u16 16),Z2201,Z2201⟩,(R u60 Z2950 60)⟩,⟨⟨Z386,(R (R (R Z5058 u14 14) u22 22) u78 78),Z386,Z386⟩,⟨Z1657,Z6660,Z1657,Z1657⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7525 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 Z3293 126)⟩,⟨⟨Z774,(R (R Z5186 u14 14) u78 78),Z774,Z774⟩,⟨Z1876,Z6858,Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z7798,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1190 87),Z6020,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2068,Z7164,Z2068,Z2068⟩,(R u87 Z2822 87)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4187 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u30 Z1468 30),Z6332,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2236 107),(R (R Z7354 u16 16) u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5095 u14 14) u22 22) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1742,(R Z6719 u88 88),Z1742,Z1742⟩,⟨Z2482,(R (R (R Z7651 u28 28) u64 64) u88 88),Z2482,Z2482⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5276,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1918 109),Z6898,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),Z7834,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1254,(R Z6108 u16 16),Z1254,Z1254⟩,⟨Z2090,(R (R Z7228 u28 28) u88 88),Z2090,Z2090⟩,Z2856⟩,⟨⟨(R Z325 u23 23),Z4592,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u30 Z1520 30),Z6428,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2308 45),(R (R Z7387 u16 16) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z5140 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1782,(R Z6765 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R Z7678 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3418⟩,⟨⟨Z927,Z5624,Z927,Z927⟩,⟨Z1973,Z6939,Z1973,Z1973⟩,(R u49 Z2694 49),Z3684⟩⟩,⟨⟨⟨Z139,(R (R Z4137 u14 14) u78 78),Z139,Z139⟩,⟨(R u30 Z1312 30),Z6214,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7299 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2888 u88 88)⟩,⟨⟨Z348,(R (R Z4763 u14 14) u78 78),Z348,Z348⟩,⟨Z1588,(R Z6488 u88 88),Z1588,Z1588⟩,⟨(R u109 Z2325 109),Z7442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z5160 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1844,Z6787,Z1844,Z1844⟩,⟨(R u49 Z2525 49),(R Z7746 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3493⟩,⟨⟨(R u84 Z1031 84),Z5739,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1996,(R Z6997 u28 28),Z1996,Z1996⟩,(R (R Z2759 u22 22) u62 62),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,Z5964,Z1131,Z1131⟩,⟨Z2056,(R (R Z7108 u28 28) u88 88),Z2056,Z2056⟩,Z2804⟩,⟨⟨(R u65 Z225 65),(R (R Z4167 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1358 u94 94),(R Z6284 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2205,(R (R Z7335 u16 16) u88 88),Z2205,Z2205⟩,(R Z2971 u62 62)⟩,⟨⟨Z394,(R (R Z5064 u14 14) u78 78),Z394,Z394⟩,⟨(R (R Z1672 u88 88) u94 94),Z6678,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7591 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3300⟩,⟨⟨Z812,(R Z5214 u22 22),Z812,Z812⟩,⟨Z1881,Z6870,Z1881,Z1881⟩,⟨(R u49 Z2576 49),Z7808,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1194 87),(R Z6040 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2078,(R Z7177 u16 16),Z2078,Z2078⟩,(R u87 Z2832 87)⟩,⟨⟨Z285,Z4251,Z285,Z285⟩,⟨(R u30 Z1474 30),Z6352,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2240 107),(R Z7371 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z455,(R (R (R Z5101 u14 14) u22 22) u78 78),Z455,Z455⟩,⟨Z1756,Z6728,Z1756,Z1756⟩,⟨Z2486,(R Z7664 u88 88),Z2486,Z2486⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5309,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1931 109),(R Z6919 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,Z7838,Z2628,Z2628⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3991 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1267 27),Z6140,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2094,Z7246,Z2094,Z2094⟩,(R Z2865 u64 64)⟩,⟨⟨(R u87 Z332 87),Z4696,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u30 (R (R Z1543 u14 14) u22 22) 30) u62 62),(R Z6452 u88 88),(R (R u30 (R (R Z1543 u14 14) u22 22) 30) u62 62),(R (R u30 (R (R Z1543 u14 14) u22 22) 30) u62 62)⟩,⟨(R u45 Z2312 45),(R (R Z7391 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u126 Z3189 126)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z5144 u14 14) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u43 Z1802 43),(R (R Z6769 u16 16) u28 28),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2513 113),(R Z7682 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3436⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5637,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1982,Z6951,Z1982,Z1982⟩,(R u113 Z2714 113),Z3715⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4146 u14 14) u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u30 Z1324 30),(R Z6236 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2173,(R Z7303 u16 16),Z2173,Z2173⟩,(R Z2892 u88 88)⟩,⟨⟨Z357,(R Z4805 u22 22),Z357,Z357⟩,⟨Z1602,Z6524,Z1602,Z1602⟩,⟨Z2329,(R (R Z7452 u28 28) u64 64),Z2329,Z2329⟩,Z3239⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z5166 u14 14) u78 78),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1853,(R Z6821 u88 88),Z1853,Z1853⟩,⟨(R u49 Z2529 49),(R (R Z7753 u28 28) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5797,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2020,(R Z7021 u64 64),Z2020,Z2020⟩,(R u126 Z2769 126),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5818,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2044,(R Z7037 u16 16),Z2044,Z2044⟩,(R u126 Z2775 126)⟩,⟨⟨(R u84 Z179 84),(R (R Z4151 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1336,(R (R Z6248 u16 16) u88 88),Z1336,Z1336⟩,⟨(R Z2178 u44 44),(R Z7312 u16 16),(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z366,Z4858,Z366,Z366⟩,⟨(R u87 Z1613 87),Z6604,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),Z7474,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3255⟩,⟨⟨Z752,(R (R Z5173 u14 14) u78 78),Z752,Z752⟩,⟨(R Z1863 u44 44),(R Z6829 u28 28),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u113 Z2550 113),(R Z7759 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1146 u94 94),Z6000,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2061,(R (R Z7117 u64 64) u88 88),Z2061,Z2061⟩,(R Z2813 u23 23)⟩,⟨⟨(R u65 Z233 65),(R (R Z4172 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),Z6300,(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59)⟩,⟨(R u107 Z2227 107),(R (R Z7340 u16 16) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z404 u88 88),(R (R Z5069 u14 14) u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6692,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7638 u88 88),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5258,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1887,(R Z6885 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2591 49),(R Z7816 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6056 u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2083,(R (R Z7187 u16 16) u64 64),Z2083,Z2083⟩,Z2843⟩,⟨⟨(R Z295 u78 78),(R Z4355 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1510,Z6388,Z1510,Z1510⟩,⟨(R u45 Z2297 45),(R Z7379 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z484 u14 14),(R (R Z5120 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1774,Z6740,Z1774,Z1774⟩,⟨(R u49 Z2496 49),(R Z7671 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3372⟩,⟨⟨(R Z907 u20 20),(R Z5499 u22 22),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1959,(R Z6927 u16 16),Z1959,Z1959⟩,⟨(R u84 Z2664 84),(R Z7845 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4121 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1299,Z6160,Z1299,Z1299⟩,⟨Z2099,Z7270,Z2099,Z2099⟩,Z2871⟩,⟨⟨(R u87 Z340 87),(R (R Z4755 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1575,(R Z6472 u88 88),Z1575,Z1575⟩,⟨(R u109 Z2317 109),(R Z7427 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨(R u45 Z631 45),(R (R Z5151 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1827 107),(R Z6775 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R Z7692 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3463⟩,⟨⟨(R u84 Z1018 84),Z5713,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1987,(R Z6975 u88 88),Z1987,Z1987⟩,Z2731,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5842,Z1076,Z1076⟩,⟨Z2049,(R Z7062 u16 16),Z2049,Z2049⟩,(R u126 Z2780 126)⟩,⟨⟨Z194,(R (R Z4155 u14 14) u78 78),Z194,Z194⟩,⟨Z1343,(R Z6268 u16 16),Z1343,Z1343⟩,⟨Z2197,(R (R Z7319 u16 16) u64 64),Z2197,Z2197⟩,Z2942⟩,⟨⟨Z381,Z4884,Z381,Z381⟩,⟨Z1625,(R Z6628 u64 64),Z1625,Z1625⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7478 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3262⟩,⟨⟨Z762,(R (R Z5179 u14 14) u78 78),Z762,Z762⟩,⟨Z1870,(R (R Z6847 u28 28) u64 64),Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R (R Z7765 u28 28) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1187 87),Z6008,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2065,Z7155,Z2065,Z2065⟩,Z2819⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4176 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z6320,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u107 Z2232 107),(R Z7345 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z429 u11 11),(R (R (R Z5092 u14 14) u22 22) u78 78),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6713,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,(R (R Z7648 u28 28) u88 88),Z2479,Z2479⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5262,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),(R Z6891 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),Z7825,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),Z6092,(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2087,Z7196,Z2087,Z2087⟩,Z2850⟩,⟨⟨Z300,Z4454,Z300,Z300⟩,⟨(R Z1516 u94 94),(R Z6412 u28 28),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2303 45),(R Z7384 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5126 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1779,Z6758,Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z7675 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨(R u84 Z922 84),Z5601,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1967,(R (R Z6931 u16 16) u64 64),Z1967,Z1967⟩,(R Z2675 u124 124),Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1305,(R Z6188 u88 88),Z1305,Z1305⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7293 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2878⟩,⟨⟨Z344,(R (R Z4760 u14 14) u78 78),Z344,Z344⟩,⟨Z1582,(R Z6480 u88 88),Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z7434 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u109 Z657 109),(R (R Z5157 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1840,Z6779,Z1840,Z1840⟩,⟨Z2522,(R Z7722 u64 64),Z2522,Z2522⟩,Z3488⟩,⟨⟨(R u84 Z1025 84),Z5733,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1993,Z6990,Z1993,Z1993⟩,(R (R Z2756 u22 22) u62 62),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z5859,Z1093,Z1093⟩,⟨Z2053,Z7075,Z2053,Z2053⟩,Z2793⟩,⟨⟨(R u1 Z211 1),(R (R Z4164 u14 14) u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1354 u94 94),(R Z6272 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2202,(R Z7326 u16 16),Z2202,Z2202⟩,(R u60 Z2960 60)⟩,⟨⟨Z388,(R (R Z5060 u14 14) u78 78),Z388,Z388⟩,⟨Z1658,Z6664,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7530 u28 28) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u126 Z3294 126)⟩,⟨⟨Z775,(R (R Z5189 u14 14) u78 78),Z775,Z775⟩,⟨Z1877,(R Z6862 u64 64),Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R Z7802 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1191 87),Z6024,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2069,(R Z7173 u16 16),Z2069,Z2069⟩,(R u87 Z2823 87)⟩,⟨⟨Z276,(R (R Z4188 u14 14) u78 78),Z276,Z276⟩,⟨(R u30 Z1471 30),Z6336,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2237 107),(R (R Z7355 u16 16) u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z5096 u14 14) u22 22) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1743,Z6723,Z1743,Z1743⟩,⟨Z2483,(R Z7661 u88 88),Z2483,Z2483⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5297,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),Z6915,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),Z7835,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u27 Z1255 27),Z6112,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2091,(R Z7238 u28 28),Z2091,Z2091⟩,Z2859⟩,⟨⟨Z328,Z4608,Z328,Z328⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),Z6432,(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨(R u45 Z2309 45),(R Z7388 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5141 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1784,(R Z6766 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z7679 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3432⟩,⟨⟨Z934,Z5628,Z934,Z934⟩,⟨Z1975,Z6940,Z1975,Z1975⟩,(R u49 Z2700 49),Z3686⟩⟩,⟨⟨⟨Z141,(R (R Z4138 u14 14) u78 78),Z141,Z141⟩,⟨(R u30 Z1313 30),Z6216,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7300 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2889 u88 88)⟩,⟨⟨Z353,(R (R Z4764 u14 14) u78 78),Z353,Z353⟩,⟨(R u27 Z1591 27),(R (R Z6489 u64 64) u88 88),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2326 109),(R Z7443 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z5161 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1847,Z6790,Z1847,Z1847⟩,⟨(R u49 Z2526 49),(R (R Z7747 u28 28) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495⟩,⟨⟨(R u84 Z1035 84),Z5742,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2006,(R (R Z7000 u28 28) u64 64),Z2006,Z2006⟩,(R (R Z2760 u22 22) u62 62),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,Z5972,Z1140,Z1140⟩,⟨Z2057,(R Z7110 u88 88),Z2057,Z2057⟩,(R Z2809 u23 23)⟩,⟨⟨(R u65 Z226 65),(R (R Z4168 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1359 u94 94),(R (R Z6289 u16 16) u64 64),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2206,(R (R Z7336 u16 16) u88 88),Z2206,Z2206⟩,(R u126 Z2978 126)⟩,⟨⟨Z397,(R (R Z5065 u14 14) u78 78),Z397,Z397⟩,⟨(R (R Z1673 u88 88) u94 94),Z6680,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7596 u28 28) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u126 Z3304 126)⟩,⟨⟨Z813,(R Z5215 u22 22),Z813,Z813⟩,⟨Z1882,Z6871,Z1882,Z1882⟩,⟨(R u49 Z2578 49),Z7809,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z6044,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2079,(R (R Z7178 u16 16) u28 28),Z2079,Z2079⟩,(R u87 Z2833 87)⟩,⟨⟨Z286,Z4252,Z286,Z286⟩,⟨(R u30 Z1475 30),(R Z6356 u88 88),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2241 107),(R Z7372 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3105⟩,⟨⟨Z459,(R (R Z5116 u14 14) u78 78),Z459,Z459⟩,⟨Z1768,(R Z6732 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z7667 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨Z883,(R Z5439 u22 22),Z883,Z883⟩,⟨Z1939,(R (R Z6920 u16 16) u88 88),Z1939,Z1939⟩,⟨(R u60 Z2639 60),(R Z7839 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1279,Z6144,Z1279,Z1279⟩,⟨Z2095,(R Z7247 u64 64),Z2095,Z2095⟩,(R Z2866 u64 64)⟩,⟨⟨Z333,Z4708,Z333,Z333⟩,⟨(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62),(R (R Z6456 u28 28) u88 88),(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62),(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62)⟩,⟨(R u109 Z2313 109),(R Z7392 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R Z5147 u14 14) u78 78),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨Z1807,(R Z6771 u16 16),Z1807,Z1807⟩,⟨(R u113 Z2514 113),(R Z7683 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3437⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z5638,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1983,(R Z6958 u64 64),Z1983,Z1983⟩,(R u113 Z2718 113),Z3716⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4147 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1325 30),(R Z6240 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2174,(R Z7304 u16 16),Z2174,Z2174⟩,Z2893⟩,⟨⟨Z359,(R Z4812 u22 22),Z359,Z359⟩,⟨(R u87 Z1606 87),(R Z6532 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),Z7466,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3241⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R (R Z5167 u14 14) u78 78),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1856,(R Z6822 u88 88),Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R Z7754 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5798,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2021,Z7022,Z2021,Z2021⟩,(R u126 Z2771 126),Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30642 ok30642)
