import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s25181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 10847144904496058220550) (lf 94568603549726) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197744825) (lf 1004417077522071594) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 17181229094) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205152083657170948) (lf 1179715) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 129204227498123) (lf 7600896322462261133356) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893197963) (lf 1152999579059339272) (lf 13893197963) (lf 13893197963)) (node (lf 7449960527) (lf 130857453863016) (lf 7449960527) (lf 7449960527))) (node (node (lf 927828394321764486) (lf 15033172035) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607889) (lf 900822185156345914) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762089264516544363790356) (lf 8781695088973470040072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249001705) (lf 855775192826740774) (lf 17249001705) (lf 17249001705))) (node (node (lf 84122774184073) (lf 13422952520) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 1004407180038225934) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 1153051256375050252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 8707908134668730171440) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 819741998700740638) (lf 31339370061863) (lf 31339370061863)) (node (lf 55530505183301) (lf 1062972119417978928) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129453998121) (lf 104465416306736) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793767399558) (lf 878304192119652376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723179) (lf 116560447045686) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556239) (lf 6493992579054663139336) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695761) (lf 765702100633337892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936845489248256136) (lf 864793393975787578) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12550824083) (lf 1080973869248512072) (lf 12550824083) (lf 12550824083)) (node (lf 1827033) (lf 127552744914956) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 1153018273038991402) (lf 16846250171) (lf 16846250171))) (node (node (lf 1532059) (lf 113259361976396) (lf 1532059) (lf 1532059)) (node (lf 33539064487963) (lf 14966669354) (lf 33539064487963) (lf 33539064487963)) (node (lf 1585320401323098192) (lf 747675607495917582) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 1153051259327840312) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 94569274638376) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 129757338239036) (lf 13490512007) (lf 13490512007)) (node (lf 8855486620552901755048) (lf 12348522552) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 113263120072776) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 6494019600652427411464) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347177) (lf 8707691955289546227748) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253525) (lf 1008919579315667022) (lf 1253525) (lf 1253525)) (node (lf 134152768077972) (lf 1004403881100640264) (lf 134152768077972) (lf 134152768077972)) (node (lf 5973385289) (lf 747674507984289804) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 8560172049193664806954) (lf 3187075) (lf 3187075))) (node (node (lf 1288063580368977934) (lf 6862963498122637312024) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1423172670715281452) (lf 2097363) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1892581) (lf 91269397528596) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 140753326932028) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 128105521225897) (lf 864783492532666408) (lf 128105521225897) (lf 128105521225897)) (node (lf 119311039013061) (lf 1062977070374420584) (lf 119311039013061) (lf 119311039013061)) (node (lf 7584194605) (lf 2097212) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 1080971124496269356) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 7379562420672666271798) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178546321) (lf 1153022668803866632) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007157) (lf 8781532974780047196196) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 1008893187614048286) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 122604942229516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 855760899175579660) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 936845484885508144) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 864796144299327646) (lf 1004396186532397094) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852597349) (lf 114360215797796) (lf 7852597349) (lf 7852597349)) (node (lf 3227975) (lf 8707908152260916215888) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 100066161770526) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231119024) (lf 1099000916034355242) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 11408998442) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370119) (lf 107214867136570) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053936882281627786) (lf 8265042159511796252716) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 96766150443016) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436268774) (lf 134156257230956) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 114908697059469) (lf 837769597188259894) (lf 114908697059469) (lf 114908697059469)) (node (lf 1080969475564863632) (lf 1080966172667117626) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8117540287063797563540) (lf 78074720927756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985273) (lf 1071947978161750054) (lf 17248985273) (lf 17248985273))) (node (node (lf 972861642219094152) (lf 16107307120) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526441) (lf 1062972117136277518) (lf 12953526441) (lf 12953526441)) (node (lf 794717) (lf 96766553096206) (lf 794717) (lf 794717)) (node (lf 3227941) (lf 1153051258790969392) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 837756397210255390) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 1004407182454145074) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 129754184122416) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 1080971123154092056) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 109963645616186) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920481182758518798) (lf 7231862342004387381256) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510992464) (lf 8707628904894762926116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 954870336271843392) (lf 12013707411) (lf 12013707411)) (node (lf 12416606373) (lf 1008919572671742028) (lf 12416606373) (lf 12416606373)) (node (lf 1728711) (lf 6125057699778824273932) (lf 1728711) (lf 1728711)) (node (lf 208914994659388) (lf 8707691958588081111082) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 12550627475) (lf 1080977169931173966) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 14161477688) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345441489) (lf 855761998687207438) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178801) (lf 936856480001851452) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222823) (lf 109962437656616) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874309) (lf 17181696060) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 127555697705016) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797121270128132100) (lf 11544059948) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577765) (lf 13825065036) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 8560054936911655288840) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347121) (lf 936838887815741476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220741) (lf 711652313672171544) (lf 1220741) (lf 1220741)) (node (lf 34638441930803) (lf 1044957718224109576) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973286937) (lf 765688906493804556) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 1153035865225297962) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552459926) (lf 102264782405656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592315) (lf 950356289404665892) (lf 4362592315) (lf 4362592315)) (node (lf 1876131) (lf 104463537258516) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1153029269497610302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 8855301938875533361192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668971721) (lf 1071986468652433516) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016382146554406048989228) (lf 130854635290686) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1216014781350232070) (lf 13087752250) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1369155863667154988) (lf 8265006136212335362102) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1080978823360086160) (lf 1044909887320457224) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007283) (lf 1153035864822644772) (lf 2007283) (lf 2007283))) (node (node (lf 12282159239) (lf 900812294115098664) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 1004417075508805644) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1062926485121630220) (lf 1827037) (lf 1827037)) (node (lf 3293455) (lf 140749300006960) (lf 3293455) (lf 3293455))) (node (node (lf 10773348921001831055364) (lf 864774696439644184) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105565935550622) (lf 1004407181648838694) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693637) (lf 17181212708) (lf 7315693637) (lf 7315693637)) (node (lf 3539273) (lf 1153051260938453072) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 10603823134) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1597507) (lf 1004403883784994864) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 127554758180906) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001391241) (lf 131954482741360) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 1080958476085723180) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458639373) (lf 107761266884616) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407344877774) (lf 6494001601647080685604) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 97316510998665) (lf 900827140072210486) (lf 97316510998665) (lf 97316510998665)) (node (lf 63225878470707) (lf 1008911876090331200) (lf 63225878470707) (lf 63225878470707)) (node (lf 974937) (lf 1152999579327774732) (lf 974937) (lf 974937)) (node (lf 15638143161) (lf 8707745999584586399782) (lf 15638143161) (lf 15638143161))) (node (node (lf 972878684850651272) (lf 864793392700719162) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1515689) (lf 1004407180440879124) (lf 1515689) (lf 1515689)) (node (lf 15101305045) (lf 129751902421006) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 140749434224690) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3260777) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 8855274911780210950174) (lf 57727649128485) (lf 57727649128485)) (node (lf 954873085387358340) (lf 1044957721445335096) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789404873) (lf 101167015591986) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 878301993499017246) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 123157785346106) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 1153011673687425032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419363565) (lf 7231916400593078714404) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46730922074117) (lf 927851487487967304) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443138213) (lf 1004379691844468744) (lf 16443138213) (lf 16443138213)) (node (lf 2023647) (lf 738667308729532428) (lf 2023647) (lf 2023647)) (node (lf 25636487230) (lf 1044928579018129450) (lf 25636487230) (lf 25636487230))) (node (node (lf 10335977612) (lf 6862900447727854010392) (lf 10335977612) (lf 10335977612)) (node (lf 1126004372998078634) (lf 14966833214) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564942032) (lf 8781505941087655018510) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162419) (lf 1044949469739221052) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 131952670539816) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 1071979319612260414) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 17181376568) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 837764099630121004) (lf 9731940491) (lf 9731940491)) (node (lf 1062946280693907620) (lf 123159127523406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573321) (lf 792708305234821128) (lf 123709085573321) (lf 123709085573321)) (node (lf 132506789224625) (lf 140748494700580) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 837753103238774808) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1004380791624548364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368537) (lf 792710504258076684) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 801737494722134064) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 113259898847256) (lf 303139) (lf 303139)) (node (lf 34638576148511) (lf 122606552842276) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 91270471270436) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 1153051259730493502) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (node (lf 32438613270539) (lf 109962706092076) (lf 32438613270539) (lf 32438613270539)) (node (lf 7969930299079227113608) (lf 140753864745076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080994218402152620) (lf 127556503011396) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113809185431687) (lf 13423370312) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390276241) (lf 1008906378532192310) (lf 97318390276241) (lf 97318390276241)) (node (lf 696403) (lf 7231979435594699227144) (lf 696403) (lf 696403)) (node (lf 974963) (lf 8781713118765142343716) (lf 974963) (lf 974963))) (node (node (lf 31337759285257) (lf 837764098355052588) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617518104) (lf 1099000914021089292) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810587) (lf 8781505939988143390732) (lf 1810587) (lf 1810587)) (node (lf 3293461) (lf 8560172052492199690288) (lf 3293461) (lf 3293461))) (node (node (lf 15369314469) (lf 900803493458673688) (lf 15369314469) (lf 15369314469)) (node (lf 35738356260913) (lf 1062972118746890278) (lf 35738356260913) (lf 35738356260913)) (node (lf 6778560549) (lf 101166210285606) (lf 6778560549) (lf 6778560549)) (node (lf 3490125) (lf 1153055660595642472) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 131951999451166) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 950367285326413872) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 17181261866) (lf 16577781927) (lf 16577781927))) (node (node (lf 6198790635083801870468) (lf 10939990040) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898341) (lf 105565330604086) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827885064449117683724) (lf 134149546344456) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946225) (lf 8707610890496253411364) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 792713258540826760) (lf 1008906383028650038) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11289920815357025861650) (lf 8855392024062220468288) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 974919) (lf 96766418878476) (lf 974919) (lf 974919)) (node (lf 1108019664322756792) (lf 7010555475006696325162) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3959676955) (lf 1080969473349779520) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 14966620196) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 738668408241160206) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 1044936275599523896) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 8855301933377975222302) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 122608700391484) (lf 5302198343) (lf 5302198343)) (node (lf 16175145161) (lf 127555295051826) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476787339) (lf 900827138461597726) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 113262583201856) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 7010510420318724866056) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 1153018272636338212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268876947) (lf 1080973874818842696) (lf 10268876947) (lf 10268876947)) (node (lf 16443187349) (lf 1004392885984198664) (lf 16443187349) (lf 16443187349)) (node (lf 2023575) (lf 8707601870102859120652) (lf 2023575) (lf 2023575)) (node (lf 17248952513) (lf 8707718980185845383210) (lf 17248952513) (lf 17248952513))) (node (node (lf 120956615032972) (lf 756688305382555672) (lf 120956615032972) (lf 120956615032972)) (node (lf 35738222026797) (lf 15839518828) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 8707908115977032499214) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 1062977062656868412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289445) (lf 7822257249148155150376) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614661) (lf 1062972120760156228) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 15570108476) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 107213927055404) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 8707655911099364409352) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464106941382832) (lf 1153025969217847332) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268893331) (lf 819742003264143390) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 1004393985764278284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777865) (lf 1153018271025725452) (lf 1777865) (lf 1777865)) (node (lf 3293449) (lf 8560118009296671146032) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 6863008534118911098904) (lf 1351843) (lf 1351843)) (node (lf 106115691405495) (lf 1062965521542905892) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990819) (lf 101166076067876) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 8707908145663846449220) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061028098481635332) (lf 107212585435160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10994736873683535806474) (lf 123156845821996) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443753096) (lf 8707493781512778776584) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957302001836) (lf 129756331606096) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 711647915559436422) (lf 14228414548) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132503030833297) (lf 864793388137316410) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728659) (lf 1153029265873731592) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 8560081975002093977638) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028832560988180) (lf 1080958478233501740) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639145) (lf 1004393985898496014) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 8707800028486463782924) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 8707800048277673082928) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 1080947480969445400) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 1004403883382341674) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 6715389548831227346974) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744817) (lf 1044957720505810986) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 96768432144426) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 1597584) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167022219) (lf 8855274919476792344620) (lf 129205167022219) (lf 129205167022219)) (node (lf 1053955576127045770) (lf 90169080578056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927759) (lf 134155988795496) (lf 7449927759) (lf 7449927759))) (node (node (lf 927828394254614662) (lf 15033983072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 864788446778294416) (lf 7822320309438543102010) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762974726248130400632852) (lf 1153049057083326472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001657) (lf 882796790993616934) (lf 17249001657) (lf 17249001657))) (node (node (lf 101715094462601) (lf 1179724) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 1004410478573158414) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 1153052355886694412) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 8781695110963702595632) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 7822239229252087496734) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042086981) (lf 1071979318672736304) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960349040712) (lf 107763951239216) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7379454317793767399556) (lf 900827138058944536) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 123157516910646) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197523471) (lf 6789140484234552836104) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695729) (lf 7010528450110397169700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936845489248239752) (lf 107214866579514) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308986035) (lf 8265069196502723313736) (lf 16308986035) (lf 16308986035)) (node (lf 1777863) (lf 129751768203276) (lf 1777863) (lf 1777863)) (node (lf 138004951548090) (lf 801734196187250730) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 10671579283) (lf 123154966773836) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115755) (lf 14161412144) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556802136) (lf 765690006005432334) (lf 193520556802136) (lf 193520556802136)) (node (lf 3309867) (lf 1062953972912341052) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 100066832859176) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503843527) (lf 130856849883196) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 104465953177656) (lf 1925227) (lf 1925227))) (node (node (lf 42334217674763) (lf 13087604776) (lf 42334217674763) (lf 42334217674763)) (node (lf 130303739125925) (lf 116561655005256) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 765686707470549000) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 1153022670682914852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295441557) (lf 1008922877850550356) (lf 14295441557) (lf 14295441557)) (node (lf 134152365310100) (lf 122604673794056) (lf 134152365310100) (lf 134152365310100)) (node (lf 5973385241) (lf 8707610877302113878028) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 1153029268155433002) (lf 3252619) (lf 3252619))) (node (node (lf 10551816850382935736334) (lf 7379472332187444281368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 2097375) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 93468420816916) (lf 1925349) (lf 1925349)) (node (lf 3178813) (lf 140753461166140) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289417) (lf 7600923341861002149928) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 1071984269629177960) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 107764890763326) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789794827) (lf 12215148598) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369129474381414440) (lf 864791189114060854) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132506252353681) (lf 855758700152324104) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679253) (lf 8560226089090658467876) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282159251) (lf 11275468840) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 950363984375562252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 882782497342455820) (lf 680011) (lf 680011)) (node (lf 3293453) (lf 1044931877553012784) (lf 3293453) (lf 3293453))) (node (node (lf 10773096719422698307588) (lf 8264961083723387158552) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 105565935583414) (lf 1004399485067329574) (lf 105565935583414) (lf 105565935583414)) (node (lf 7047258181) (lf 127554355527716) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 8781695128555888640080) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 102265185058846) (lf 127005875298439) (lf 127005875298439)) (node (lf 140750441922744) (lf 140752455024682) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 104465013653546) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432581) (lf 107215269789760) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633913990596238000266) (lf 8855337969871575646252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 97865662087176) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796814) (lf 17181802604) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316511015049) (lf 878304194132918326) (lf 97316511015049) (lf 97316511015049)) (node (lf 1080969475564830864) (lf 8855364999165921312826) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9003002018649834406036) (lf 6051171644292049518604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580601) (lf 140748628918310) (lf 16443580601) (lf 16443580601))) (node (node (lf 972878684850667668) (lf 900819990696493110) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526425) (lf 140752454795278) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 97866064740366) (lf 6241820749) (lf 6241820749)) (node (lf 3260709) (lf 1153052358302613552) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 7600896314765679738910) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 1004410480989077554) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960348811304) (lf 130853695766576) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885804043) (lf 878296495940796446) (lf 2885804043) (lf 2885804043)) (node (lf 33538393350157) (lf 12482871354) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 8560027915313891016712) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 1153014974101405732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 1008913531800387648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606357) (lf 1080977167783411788) (lf 12416606357) (lf 12416606357)) (node (lf 2023635) (lf 6272631652368769122316) (lf 2023635) (lf 2023635)) (node (lf 208914457788476) (lf 855777391849996330) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12550627467) (lf 1080987065535823968) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 14966784056) (lf 105015911211163) (lf 105015911211163)) (node (lf 9445746397716005191888) (lf 882783596854083598) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211569) (lf 1044942872669356092) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 11274911784) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 1004417078864248894) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 129754720993336) (lf 16040960235) (lf 16040960235))) (node (node (lf 1207006484530044938) (lf 13087637548) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 130304007577741) (lf 14227767372) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 8707628889501600137224) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 1044925280483246116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295408773) (lf 774702708455473176) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 1062972116733624328) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272277) (lf 7010528436916257636364) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 1153049059365027882) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459918) (lf 105563317338136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356211743) (lf 1004399484933111844) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 127553281785876) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 8560226103384309628990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 100067101294636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013001) (lf 1099008066416705644) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057873069) (lf 134153170223166) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365067) (lf 13087801408) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369155863667154984) (lf 7600959378354602573878) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1080987069898670224) (lf 1062924286098374664) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007269) (lf 8707908128071660404772) (lf 2007269) (lf 2007269))) (node (node (lf 6715326495144419672198) (lf 1008898685172187176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 1044957718492545036) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 1071933684510588940) (lf 1810643) (lf 1810643)) (node (lf 3326223) (lf 8707718983484380266544) (lf 3326223) (lf 3326223))) (node (node (lf 10773348923200854310916) (lf 7600923333064909127704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105015844192414) (lf 1004410480183771174) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315693605) (lf 93469628776486) (lf 7315693605) (lf 7315693605)) (node (lf 3375437) (lf 1153052360450097232) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 113260301500446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 116010288382000) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 129753781469226) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 878288798956634136) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350187) (lf 8265069181109560524844) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551661581) (lf 114358336749576) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 747687702123823140) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 107214598144054) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289668611578869858322) (lf 1080969471202000960) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 729111) (lf 90169349013516) (lf 729111) (lf 729111)) (node (lf 1153056760913527000) (lf 1153049059096592422) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1269787) (lf 900822189719748666) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 1004410478975811604) (lf 1515673) (lf 1515673)) (node (lf 1843421) (lf 130851414065166) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 8707718984583891894322) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 864777994974527518) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 1099000916973879352) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257833) (lf 11945869362) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 837759151492251678) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723173) (lf 131953878499386) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297806) (lf 6494001586253917896712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 7674638258362913259556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243006692703223812) (lf 954873077803057187) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443138197) (lf 1004380791356112904) (lf 16443138197) (lf 16443138197)) (node (lf 1826967) (lf 7010501415318493364236) (lf 1826967) (lf 1826967)) (node (lf 210014640652350) (lf 1062942977796046890) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120956615032972) (lf 92369177608216) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126004372998078618) (lf 14966980688) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564909264) (lf 1153025967741452302) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227955) (lf 1062963868517138492) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 7084369471799921393704) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 1099000917376532542) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 12751192124) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 878304193461829676) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062946280693907596) (lf 131955220676686) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595529) (lf 7231916385199915925512) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419117745) (lf 8560145024297365651492) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080579607) (lf 900803498022076440) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 1004384090159480844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 8560081960708442816524) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 7674647272159237783600) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 116558433779736) (lf 319523) (lf 319523)) (node (lf 4228341815) (lf 1004407181514620964) (lf 4228341815) (lf 4228341815)) (node (lf 1925315) (lf 93469494558756) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 1153052359242137662) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666164743) (lf 1335363) (lf 22541666164743) (lf 22541666164743)) (node (lf 58827831877675) (lf 11543347244) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 6051162634893771505672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080994218402152620) (lf 129755526299716) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124972175) (lf 1335372) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030833321) (lf 7822347328837284118582) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 8560145008904202862600) (lf 1745107) (lf 1745107)) (node (lf 974951) (lf 1153051257985663012) (lf 974951) (lf 974951))) (node (node (lf 48932092846089) (lf 900814493138354220) (lf 48932092846089) (lf 48932092846089)) (node (lf 1405158271937331240) (lf 140752454778892) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 2056415) (lf 1153025967607234572) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 8707746005082144538672) (lf 3375385) (lf 3375385))) (node (node (lf 11611185285) (lf 7822320290746845429784) (lf 11611185285) (lf 11611185285)) (node (lf 35738356228145) (lf 1099000915765919782) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906709733) (lf 11140562982) (lf 15906709733) (lf 15906709733)) (node (lf 3359055) (lf 1153055660864077932) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 6863008537417445982238) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 1004410480854859824) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 97868346441776) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 13087473688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 109963377180726) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 17180983304) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913489) (lf 1153012775078117412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936828446616682632) (lf 1008913531129298998) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12550856883) (lf 8855446067257749012544) (lf 12550856883) (lf 12550856883)) (node (lf 974871) (lf 101164465455116) (lf 974871) (lf 974871)) (node (lf 1153056760108089528) (lf 7674638261661448142890) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1302683) (lf 109960827076680) (lf 1302683) (lf 1302683)) (node (lf 34638710399027) (lf 14161330214) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826975) (lf 8560027918612425900046) (lf 1826975) (lf 1826975)) (node (lf 3326247) (lf 1062950674377441336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 7822320294045380313118) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 122609505796156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145129) (lf 129754318340146) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476885643) (lf 107212987531294) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 116561118134336) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 8560036922513145774088) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419363537) (lf 801730897652367396) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220755) (lf 113262784528460) (lf 1220755) (lf 1220755)) (node (lf 16443023509) (lf 1004393985495842824) (lf 16443023509) (lf 16443023509)) (node (lf 9076798002143725928598) (lf 8781388846397831544844) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248821441) (lf 8781505956480817807402) (lf 17248821441) (lf 17248821441))) (node (node (lf 14765162636) (lf 7822176175558769311768) (lf 14765162636) (lf 14765162636)) (node (lf 4362575931) (lf 15973736558) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 1153049057485979662) (lf 876647) (lf 876647)) (node (lf 3424567) (lf 1071984262045827132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 8264979106917989695528) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 1099000917779185732) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 15838576700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611021453) (lf 927848737165393964) (lf 11611021453) (lf 11611021453)) (node (lf 35737416605737) (lf 7084387493895012302902) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595473) (lf 1153018270757289992) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 7674728330355460833316) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671562903) (lf 837756401773658142) (lf 10671562903) (lf 10671562903)) (node (lf 135802102669479) (lf 1004396184787566604) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564270233) (lf 828739301277106188) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 8707691961886615994416) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 7084369463003828371480) (lf 1368227) (lf 1368227)) (node (lf 106115691405471) (lf 1062972118612672548) (lf 106115691405471) (lf 106115691405471)) (node (lf 8929278100447367282850) (lf 11006345252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260741) (lf 8781713136357328388164) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205152082650513412) (lf 89620802043934) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90068884532266470469812234) (lf 131952938975276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 1152998479547695112) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 14228676692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751733905) (lf 7600923351756606799930) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 8707800026287440527368) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 1153018272770555942) (lf 2023607) (lf 2023607))) (node (node (lf 84628054252196339615170568) (lf 12214992950) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639129) (lf 1004399483456716814) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 8707908114877520871436) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 8781587024572645507120) (lf 3359007) (lf 3359007))) (node (node (lf 30239321546759) (lf 92369580261406) (lf 30239321546759) (lf 30239321546759)) (node (lf 1441187619047669808) (lf 122606955495466) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 129753513033766) (lf 15906676933) (lf 15906676933)) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 6862963501421172195358) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 1062972119015325738) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 97867943788586) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 100065222246435) (lf 92918464454791) (lf 92918464454791)) (node (lf 837764100167843978) (lf 900814488574951468) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 91268592222216) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666995278) (lf 17181769832) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 79724190736521) (lf 16107462768) (lf 79724190736521) (lf 79724190736521)) (node (lf 1080969475564863656) (lf 8265042167208377647162) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134704470204565) (lf 8781713103371979554824) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 936839987327369254) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094446217) (lf 14228258900) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639145) (lf 1004417075643023374) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 90169483231246) (lf 6510321749) (lf 6510321749)) (node (lf 3178789) (lf 1153049059767681072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 8264961087021922041886) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412128261) (lf 1099000916437008432) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040680) (lf 114361021104176) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 107212584878104) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 131953610063926) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551622) (lf 738665109706276872) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129722499121) (lf 7674611236765148987428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 900827140743299136) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 8855365006862502707272) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023641) (lf 130851279847436) (lf 2023641) (lf 2023641)) (node (lf 7852630077) (lf 8707664936990316838954) (lf 7852630077) (lf 7852630077))) (node (node (lf 10671579275) (lf 131951059927116) (lf 10671579275) (lf 10671579275)) (node (lf 32439015923739) (lf 14966718512) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556802128) (lf 7231916388498450808846) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326251) (lf 1071961172301299772) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 134155384815676) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 107764488110136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206988890263601156) (lf 900827139132686376) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130303739125901) (lf 123158724870216) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 7231889363602151653384) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856689) (lf 855774093315112996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876933) (lf 1080980471888609364) (lf 10268876933) (lf 10268876933)) (node (lf 134152767963284) (lf 1004407179635572744) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510288969) (lf 6494019602851450667020) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 8560226092389193351210) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 774702703892070424) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244535) (lf 1004393987374891044) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 96766955749396) (lf 1990885) (lf 1990885)) (node (lf 3244349) (lf 7674728344649111994430) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 7822284270745919422504) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 1099005867393450088) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693645) (lf 127556100358206) (lf 7315693645) (lf 7315693645))) (node (node (lf 43432789794823) (lf 13087719478) (lf 43432789794823) (lf 43432789794823)) (node (lf 11216124835161333661736) (lf 7600923349557583544374) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670280) (lf 882780298319200264) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7852564565) (lf 8707800041680603316260) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 837761899331797032) (lf 10671546503) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 1004407179904008204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 936825693676208140) (lf 679963) (lf 679963)) (node (lf 3326221) (lf 1062946276330930224) (lf 3326221) (lf 3326221))) (node (node (lf 10773348923201055662114) (lf 7379535382582227583000) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 864796144299327646) (lf 1004403883113906214) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258149) (lf 129753378816036) (lf 7047258149) (lf 7047258149)) (node (lf 3408201) (lf 1153049061915164752) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 819747502366670982) (lf 105563719991326) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 140750441922736) (lf 1004400585250062384) (lf 140750441922736) (lf 140750441922736)) (node (lf 6912794663) (lf 107763548586026) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 13087408204) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053944578863022218) (lf 927836086473424940) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 101164197019656) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436268750) (lf 17181818990) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 114908697059465) (lf 864791194952532022) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 8855392020763685584954) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 639588116927201292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248887001) (lf 8560145025396877279270) (lf 17248887001) (lf 17248887001))) (node (node (lf 7969822186296669536392) (lf 100065222426678) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581241) (lf 1004396185324437524) (lf 1581241) (lf 1581241)) (node (lf 761941) (lf 9529950222) (lf 761941) (lf 761941)) (node (lf 3309861) (lf 828760191998033970) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 7822257243650597011486) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 122607895019576) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960214593576) (lf 134152230699056) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885902347) (lf 13087522846) (lf 2885902347) (lf 2885902347)) (node (lf 59927477755949) (lf 113262180548666) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967695) (lf 8707601867903835865096) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312604388730732592) (lf 6789194542823244169252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 1080971125838446656) (lf 1220629) (lf 1220629)) (node (lf 16443187379) (lf 1080987063388209228) (lf 16443187379) (lf 16443187379)) (node (lf 1728663) (lf 6493992581253686394892) (lf 1728663) (lf 1728663)) (node (lf 25636552814) (lf 882798990016872490) (lf 25636552814) (lf 25636552814))) (node (node (lf 10403094669) (lf 86871619387416) (lf 10403094669) (lf 10403094669)) (node (lf 138001528610987) (lf 1728572) (lf 138001528610987) (lf 138001528610987)) (node (lf 1013431976714764496) (lf 1044913185855340558) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244337) (lf 1071964470836232252) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 113260972589096) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 1044957721847988286) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 130854232637496) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270128132100) (lf 819749693805658147) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130303739076749) (lf 15033172044) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1153014972222357512) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314385) (lf 1062939679261163556) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1745045) (lf 10201727000) (lf 1745045) (lf 1745045)) (node (lf 34638441930791) (lf 1099000913752653832) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 8707628891700623392780) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 8781713122063677227050) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552427150) (lf 109961363914776) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592311) (lf 1004403882979688484) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 129752305074196) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 8781695118660283990078) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 102266124582956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 140753327874156) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823917) (lf 17181425726) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431691) (lf 13422362659) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124835161333661736) (lf 8265042165009354391606) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8855446076609906933904) (lf 1071931485487333384) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007253) (lf 8781695104366632828964) (lf 2007253) (lf 2007253))) (node (node (lf 1253401) (lf 1080956279210246184) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 1062972117002059788) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 140746884087820) (lf 1810635) (lf 1810635)) (node (lf 3178773) (lf 1153025970023153712) (lf 3178773) (lf 3178773))) (node (node (lf 11611218085) (lf 7822284261949826400280) (lf 11611218085) (lf 11611218085)) (node (lf 1581121) (lf 1004417077253636134) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 96768163708966) (lf 7852564549) (lf 7852564549)) (node (lf 3391821) (lf 8781713156148537688168) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 116558836432926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 122607358148656) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 130853293113386) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261177481) (lf 878294296514854936) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131661) (lf 8855364991469339918380) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 127552476479496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946281) (lf 7010510435711887654948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559501) (lf 954863187500105782) (lf 114910844559501) (lf 114910844559501)) (node (lf 11289920815357227327522) (lf 7822347334334842257472) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 974931) (lf 91268860657676) (lf 974931) (lf 974931)) (node (lf 1153056760913526968) (lf 6789194546121779052586) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 2080595987) (lf 102264245682234) (lf 2080595987) (lf 2080595987)) (node (lf 12953526425) (lf 1044957719029415956) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 17181032462) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 8781505960878864318514) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 7822284265248361283614) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 140752455139384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388457) (lf 104465550524466) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 878304192522305566) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 109964048269376) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 6789149491433807593480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107185) (lf 8560081973902582349860) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243039678052057092) (lf 954873077803057219) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416491669) (lf 1004384089891045384) (lf 12416491669) (lf 12416491669)) (node (lf 2023623) (lf 7674584201973245181964) (lf 2023623) (lf 2023623)) (node (lf 210014640652350) (lf 1071950177185005610) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14765211796) (lf 7084306412609045069848) (lf 14765211796) (lf 14765211796)) (node (lf 1126004372998013082) (lf 15571083368) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 8707745986390446866446) (lf 843877) (lf 843877)) (node (lf 3277107) (lf 1071971067906097212) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222821) (lf 7379535391378320605224) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485877768) (lf 140751649882174) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 13153894460) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 900814488306286627) (lf 11610988683) (lf 11610988683)) (node (lf 1062944631225090188) (lf 123159530176596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858284177) (lf 7674638242969750470664) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818464107210014928) (lf 8707718976887310499876) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3691192343) (lf 756691608480841758) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 14966423564) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843417) (lf 8707655913298387664908) (lf 1843417) (lf 1843417)) (node (lf 3227913) (lf 828759092486406192) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 4228341791) (lf 1004417077119418404) (lf 4228341791) (lf 4228341791)) (node (lf 1925283) (lf 96768029491236) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 8707800059272789360708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 107214597963811) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994520700901422022666) (lf 113261241024556) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262138234951729288) (lf 630578718649188360) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957302050988) (lf 17181474884) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 113810124955787) (lf 1597516) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751766673) (lf 8265096208204882935862) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 8781505937789120135176) (lf 1728707) (lf 1728707)) (node (lf 974903) (lf 1153052357497307172) (lf 974903) (lf 974903))) (node (node (lf 10330428896601853558792) (lf 94567664287788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405154423445192728) (lf 14966439950) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1826971) (lf 8707745985290935238668) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 1153029268558086192) (lf 3408153) (lf 3408153))) (node (node (lf 15369347237) (lf 8265042148516679974936) (lf 15369347237) (lf 15369347237)) (node (lf 35738222010417) (lf 140752454991910) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241477) (lf 104464745218086) (lf 15638241477) (lf 15638241477)) (node (lf 3408207) (lf 1153055660998295662) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 7084369466302363254814) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 1044957720908464176) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 101166881374256) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454313395251101828) (lf 819744752580083736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 12214435894) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 6125057697579801018376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856913457) (lf 6494019616045590200356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7674638247921714299016) (lf 1080963977066709046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 927851479636213832) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557378146326) (lf 9395732492) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1153055660596461752) (lf 8560081977201117233194) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1269907) (lf 1008916277358231624) (lf 1269907) (lf 1269907)) (node (lf 34638710399019) (lf 14966636582) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 8707601871202370748430) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 140749836877880) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 1080950779504328734) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 127558314950716) (lf 13893181639) (lf 13893181639)) (node (lf 132506789159081) (lf 130853829984306) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 1008913529518686238) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292621) (lf 123158187999296) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 8707610875103090622472) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363505) (lf 828752495416639524) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295408787) (lf 123158389325900) (lf 14295408787) (lf 14295408787)) (node (lf 101167016476820) (lf 1004396184519131144) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777753) (lf 1153011673955860492) (lf 1777753) (lf 1777753)) (node (lf 141303419248833) (lf 1153025969620500522) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1302559) (lf 8264898033328603856920) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 16376389748) (lf 4094124077) (lf 4094124077)) (node (lf 942183) (lf 8781713106670514438158) (lf 942183) (lf 942183)) (node (lf 3211577) (lf 140753058463804) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 8855274917277769089064) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 1062972121565462608) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 15972810812) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 1080958476085461027) (lf 11610988677) (lf 11610988677)) (node (lf 62125695672361) (lf 7379535399074901999670) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353737) (lf 828737102253850632) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 8560172045895129923620) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 864777999537930270) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 1004399483322499084) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777817) (lf 8707691942095406694412) (lf 1777817) (lf 1777817)) (node (lf 3178765) (lf 855780690384879664) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 7379517368183718068248) (lf 1400995) (lf 1400995)) (node (lf 106115691372703) (lf 1071979317867429924) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 104464611000356) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 1153051260133146692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760605869319544422404) (lf 107212988088350) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102815948431499) (lf 7379535393577343860780) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302231115) (lf 6493893499862860808200) (lf 5302231115) (lf 5302231115)) (node (lf 7584211051) (lf 17181573200) (lf 7584211051) (lf 7584211051))) (node (node (lf 927820697673220230) (lf 15033172003) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132504104607913) (lf 7822284280641524072506) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327135043605) (lf 1153035862943596552) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560988168) (lf 12483428410) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515703) (lf 1004403881503293454) (lf 1515703) (lf 1515703)) (node (lf 1663131) (lf 1153049057351761932) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 9002947953457562779696) (lf 3408159) (lf 3408159))) (node (node (lf 56628540153895) (lf 7084306415907579953182) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441187618913452080) (lf 1004407181917274154) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676901) (lf 130853024677926) (lf 15906676901) (lf 15906676901)) (lf 3391829))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 8855211861385427648542) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624272048) (lf 1071979318270083114) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449944167) (lf 101166478721066) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 107214598701110) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578930204834) (lf 7600959372857044434988) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551710789) (lf 93467615510536) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080995317913796814) (lf 130857722298476) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316511015053) (lf 16107724912) (lf 97316511015053) (lf 97316511015053)) (node (lf 1080961228892078224) (lf 1008908577555447866) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9003002018649834406084) (lf 1153051256106614792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248985321) (lf 1044926379994873894) (lf 17248985321) (lf 17248985321))) (node (node (lf 828746454143238280) (lf 15033565280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 1044957718626762766) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 93468018163726) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 8781713125362212110384) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 7084387480700872769566) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 140752455073840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 127555160834096) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 1008913529116033048) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 105565599039546) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322785372643846045710) (lf 7010501413119470108680) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129454063665) (lf 8560054952304818077732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 107215269232704) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8855446071655795523656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777815) (lf 17181016076) (lf 1777815) (lf 1777815)) (node (lf 208914994790492) (lf 828755793951522858) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12550660251) (lf 1008919575893114958) (lf 12550660251) (lf 12550660251)) (node (lf 11584834534455803985946) (lf 14966734898) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 193520556769360) (lf 8707655914397899292686) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391789) (lf 140750239547452) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 17181597756) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 114361557975096) (lf 7315742763) (lf 7315742763))) (node (node (lf 1207006482449645572) (lf 107213658619944) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 97318390243469) (lf 131954818023496) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 7674611221371986198536) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347153) (lf 882795691481989156) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295441557) (lf 1080987068958376032) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 1004417075240370184) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 6789167508031340363788) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 8707800044979138199594) (lf 3285391) (lf 3285391))) (node (node (lf 999886538786652302) (lf 100065759117336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244511) (lf 1004396186398179364) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 9932603412) (lf 1876163) (lf 1876163)) (node (lf 3277117) (lf 8560172060188781084734) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 8265006128515753967656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 140753059438696) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 129755123646526) (lf 7315497005) (lf 7315497005))) (node (node (lf 1215988393071165446) (lf 12483584058) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1369155862660481064) (lf 7822284278442500816950) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1008921229322158224) (lf 936823494652952584) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1675403390463279188) (lf 8781587017975575740452) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12282224791) (lf 864783497096069160) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1004410478438940684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558296054108602394) (lf 1044912086343712780) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3162383) (lf 1071953475719888944) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 7822257240352062128152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565935583390) (lf 122606687060006) (lf 105565935583390) (lf 105565935583390)) (node (lf 7852630117) (lf 130852890460196) (lf 7852630117) (lf 7852630117)) (node (lf 3424585) (lf 8781713142954398154832) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999074) (lf 109961766567966) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 140750441873584) (lf 950360688256548912) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040927463) (lf 114360618450986) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 123158389719136) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 1008900880974053420) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9127297032) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957436235982) (lf 17181868148) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 114910844559503) (lf 900819991971561526) (lf 114910844559503) (lf 114910844559503)) (node (lf 32439284424723) (lf 8855337980866691924032) (lf 32439284424723) (lf 32439284424723)) (node (lf 729159) (lf 8707502790911056789516) (lf 729159) (lf 729159)) (node (lf 17248886969) (lf 1153025969352065062) (lf 17248886969) (lf 17248886969))) (node (node (lf 972878684850667656) (lf 927841588460765238) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416524441) (lf 1004399483859370004) (lf 12416524441) (lf 12416524441)) (node (lf 761933) (lf 114358739402766) (lf 761933) (lf 761933)) (node (lf 3326245) (lf 1062947375842558002) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 8264979101420431556638) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276696404162) (lf 1004407182856798264) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16175145191) (lf 17181311024) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033517067) (lf 819744752982736926) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416781) (lf 116560715481146) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 8781388844198808289288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 792723698397610020) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46730922074131) (lf 109964249628744) (lf 46730922074131) (lf 46730922074131)) (node (lf 12013838485) (lf 8855446074954330406990) (lf 12013838485) (lf 12013838485)) (node (lf 1827015) (lf 6789140486433576091660) (lf 1827015) (lf 1827015)) (node (lf 25636552766) (lf 936842186350624810) (lf 25636552766) (lf 25636552766))) (node (node (lf 14832279693) (lf 6715326495137909162008) (lf 14832279693) (lf 14832279693)) (node (lf 855786745484361882) (lf 1826876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564942040) (lf 1062927584633257998) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326257) (lf 140750642249788) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 123156577386536) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 1062972120357503038) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 134152767569976) (lf 15906726091) (lf 15906726091))) (node (node (lf 1207006484530044932) (lf 878301994438541356) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 792728653582860428) (lf 16107044940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220488) (lf 6789194527430081380360) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419314353) (lf 1071946878650122276) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408773) (lf 819738704729260056) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 140752454746120) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777877) (lf 1153014972490792972) (lf 1777877) (lf 1777877)) (node (lf 3547567) (lf 1153051258388316202) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 10201169944) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 116009483075620) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 7674638249566820237332) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 1153049060707205182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 107213658325027) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034107016) (lf 105564659515436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 140753462091886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957302051044) (lf 114362363281476) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 87420906365063) (lf 13423108168) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766697) (lf 927841584031563830) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898621072) (lf 140746615652360) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023543) (lf 1153049058962374692) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 11543904300) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 1071979316256817164) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 8707718963693170966540) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 7674728336952530599984) (lf 3277077) (lf 3277077))) (node (node (lf 95119098552453) (lf 8265006119719660945432) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356260921) (lf 1044957720237375526) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564517) (lf 97867675353126) (lf 7852564517) (lf 7852564517)) (node (lf 3457357) (lf 1153052362060709992) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 1004407182319927344) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 134151828045866) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 102266795671606) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 129751499767816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946257) (lf 8560036937906308562980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114910844559497) (lf 954870335600754742) (lf 114910844559497) (lf 114910844559497)) (node (lf 11289920813158002606098) (lf 8265096213702441074752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 679959) (lf 93467883945996) (lf 679959) (lf 679959)) (node (lf 1153056760913395896) (lf 792726996932493354) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 2080595979) (lf 1080966174814896186) (lf 2080595979) (lf 2080595979)) (node (lf 12416524441) (lf 1062972117538930708) (lf 12416524441) (lf 12416524441)) (node (lf 1843423) (lf 6493992582353198022670) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 855785088431390776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 8265006123018195828766) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276495052932) (lf 122608297689148) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241449) (lf 114361155321906) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 878307491057238046) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 12885524544) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 747672308961034248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363561) (lf 8707655926492527198244) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876947) (lf 1008916280780783688) (lf 10268876947) (lf 10268876947)) (node (lf 16443187365) (lf 14966390792) (lf 16443187365) (lf 16443187365)) (node (lf 1630359) (lf 8560027917512914272268) (lf 1630359) (lf 1630359)) (node (lf 17248952545) (lf 140748897353770) (lf 17248952545) (lf 17248952545))) (node (node (lf 14765211788) (lf 7379454317788934766616) (lf 14765211788) (lf 14765211788)) (node (lf 1126002723126591642) (lf 15839420524) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 1153029266276384782) (lf 876645) (lf 876645)) (node (lf 3309875) (lf 140751447654460) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 97318121808009) (lf 837761894768394280) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 140752455188542) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250155) (lf 13959299132) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940485) (lf 94563100622883) (lf 9731940485) (lf 9731940485)) (node (lf 1062946280693858444) (lf 131955623329876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353743) (lf 8560081958509419560968) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 8781505953182282924068) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691241495) (lf 10604380190) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 1004392886252634124) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 8781442889593360089100) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 7231952435987167510576) (lf 3260681) (lf 3260681))) (node (node (lf 417827) (lf 131951596797976) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 1044957720103157796) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 97867541135396) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 1153035866970128452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 83572547674136) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 116559775957036) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769480) (lf 7231754255613330292744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307833233580) (lf 127557308317776) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113810124955783) (lf 13826023502) (lf 113810124955783) (lf 113810124955783)) (node (lf 132504104607917) (lf 7379562422871689527354) (lf 132504104607917) (lf 132504104607917)) (node (lf 1990867) (lf 8707745983091911983112) (lf 1990867) (lf 1990867)) (node (lf 2023667) (lf 6789194543922755797030) (lf 2023667) (lf 2023667))) (node (node (lf 10330573011789929414664) (lf 927836090902626348) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526455) (lf 1004392886386851854) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 1153029266142167052) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 8560226095687728234544) (lf 3424537) (lf 3424537))) (node (node (lf 8412490009117514285188) (lf 1008889885857775640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 1004399485335765034) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 114360350015526) (lf 15638241445) (lf 15638241445)) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 7379517371482252951582) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 1062965522348212272) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 11811651632) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793297612932) (lf 878301993096364056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124898317) (lf 113261912113206) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806735) (lf 6272631650169745866760) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856716849) (lf 6789167521225479897124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 936845489248256140) (lf 1080971125167358006) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308953267) (lf 1008916274136842312) (lf 16308953267) (lf 16308953267)) (node (lf 1777875) (lf 114358605185036) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 8707655929791062081578) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269899) (lf 1080973871396290632) (lf 1269899) (lf 1269899)) (node (lf 33539064487979) (lf 14161362986) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401323098192) (lf 8781388847497343172622) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195179) (lf 1153029269094957112) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 8855364983772758523934) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 129756532932668) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 17181327410) (lf 15638012073) (lf 15638012073))) (node (node (lf 7453250302387237781643) (lf 1080971123556745246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 131954281152576) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434573) (lf 1153012773199069192) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 7231952429390097743908) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876933) (lf 131954482479180) (lf 10268876933) (lf 10268876933)) (node (lf 134152768077988) (lf 1004399483054063624) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510288981) (lf 6494001588452941152268) (lf 6510288981) (lf 6510288981)) (node (lf 141303352131776) (lf 7674728333653995716650) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1288063580369010710) (lf 94568200896536) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362575917) (lf 2097235) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1153052356020912142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277113) (lf 1071986461069115452) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 7379562412976084877352) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 1071979320820219984) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194637) (lf 16375513148) (lf 7584194637) (lf 7584194637))) (node (node (lf 774698310208405636) (lf 1080958479508570156) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446957) (lf 837769591349788726) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 8560117987306438590472) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 8707745998485074772004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 900806796556959774) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 1004403881369075724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 1153022669072302092) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 882802288551755824) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 819738700165857304) (lf 1466531) (lf 1466531)) (node (lf 105015911309471) (lf 140752454975524) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 107763145932836) (lf 7315726437) (lf 7315726437)) (node (lf 3342661) (lf 1153055658179723332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152083657170950) (lf 92369916657704) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 129205167038635) (lf 837764093791649836) (lf 129205167038635) (lf 129205167038635)) (node (lf 7181279307) (lf 639585917903945736) (lf 7181279307) (lf 7181279307)) (node (lf 7584211023) (lf 129757942218856) (lf 7584211023) (lf 7584211023))) (node (node (lf 927828394321764490) (lf 15033720928) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132503030800529) (lf 8855301948771138011194) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762974726248130400632900) (lf 8707908112678497615880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 1153022670817132582) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560971784) (lf 12886081600) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719529) (lf 122605076447246) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056347) (lf 8781713105571002810380) (lf 2056347) (lf 2056347)) (node (lf 3473695) (lf 1153035865627951152) (lf 3473695) (lf 3473695))) (node (node (lf 10847144912192706764834) (lf 7379454321087469649950) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691389105) (lf 1004410480452206634) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547845) (lf 134151559610406) (lf 16443547845) (lf 16443547845)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p25181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44ee0d081b4a23b057c1bd911ca27306fc85283fa8b63165c39e85b08117022c0418024a15f1624857503f89e640fa3e0c85d0f8144de278841f09fd44d601e80de8f7321943dc50d18b2a4342899c17922621dca403c865100e1472898c86510c6433a897c1430aa2142a2d5c59709ba154c2d550e983420f923eac1a121a91f4e3ea87d29037206c1dd90e8a25b21ac3fbc84b0fed3ff61eb8ffca2570e2c0c351298e5e437c2d145b189c616c2893c3d9080d43e60cd90f88b3f1514266859ea24b185432040b7816e0092891c68d177543162cb90c4a24305240fb511f8aba1c5c29c911d8282062a889c6fb0e2d400e2cd90029ffb444c7fe511b8a6214e4801c3db20051e0e8668153103e06fc3ea87828f77214c3dd5119902e1dde4298776a22f1be437b85daa22b164c88551138762433a888c13d0049429e85381bea1d343a41fb485b90ba216c395477b8f961f44432881d0ef6206c0df85610b4543162aa90c4a1930f3486490d8a147428c431500da01a06fa256c4ad0d15443e2f986408f031e0487483f8a21b03cc258510b89e6142a884ce4307ea3882283c4f30a0d441e40e881aa01b40340bc510582a64302051c4410a750286050800d0145440e37486eb0bb5440618d83aea1ff0eec39450fd86360eca87dc55d031543e62cd83dd02ce072287bc5a3102643d6432877b10c642c2879c55d215940a60b29028a1e3069407581c6a1df164c0da50eda0020fdc875c81b21d320743e850e78ab218e438d50e582b2057401250bf8b2e155485f50e3a002438686790df902643764328862a1b70c6c1be8362a1b31bd41e6872ea1af204c80050d5828206d2869c40d0e12101a868c1430369433e37a83d70e5d0f7e1ef8167200543362a385a2a1971cbc864c86310ca1f2c1fb50b58b121ca485a885b0a22217440a85a2826f04fc09b8024a18f165c862c5930b5d430e42e885aa1830f1c0cc81bea17f164c39d85aea17b115c3fec7fd217721743f247ff90a61ffa85cc4f10a7e140c85bd017200142d6394872f10b6217443350b38ffa21743ba50b1a02206fa857c7290b46404e809885aa15b057c0c550ab8dc21ca2854c81d0f01429e1fb90a58ef6428e43287caa143056c80146798b2e19e20f3c03b03cd427e2a685950a11427633f8730a13702d481a509980f61e463c888550ea1186630d86190a75425e32a8688a03b076c30d901ca12b17542e580610421424e32880b5058a0a2a0ffc34d0c1607fa848c0bb0b01423e3288286a11b077c1ae8615049a083a845c64921111e7e30a824d20c916d602c81d10f3e08042da85bb03ca4204844479f83a21e443c9885510ae1e143cf81e50b6e42223e3c8410f8d42260558278a10f1af4201830aa10b1bec2ac863f0e3107fe0e8821b03fd420e05c8288a103411c3c247dd90221f720f5c1d103d541fe3048628a0fb0af405a8284a0f70af414550798882009283bc41309fa10a27fcc6491ff141d60e885ef03c91f1605380c487831f141e050738d2619ba80ec06d04251c76026901c8e2b1c54292871ca0e3192c338506f835606a401247c387ea0b923afc8570ebd1e763d087431fe51d063ce87410f860f02836c5d10d1141ae03382890b960852834c60720b31a7431242eba0b20baa3d8c8550f611de60be874f8e9e1de2833c031018910de20b8436a0c3183c320484f8fb621044274837a0c220da832c0670421418e3af906190ae1eaa82fc20d041e005c2e5828c907b0fd41e0474d8e9a20f23cac8550f211d0e3a18794905716fc3a6882aa0bb191c13b505b8c9a193c2c050598f2221543d450578bb6009410585db004a1bfc82ac16906cd414e3d482e6a0a3215c3cf50418482076482781f70b82170c820504f801a003c10885cb05111ed632882888e8f1d1c3da504d83420eca825c0a9053e0f0413a90470f854126823875c8ee3105c027860308651d2e3a58770a08f21543ce50458ca219ca821c6fb06ca149c38c50418422005c144483b90761d8e4088762a07f15342ca850a819b03343ce503d8ec21f6642887d8819b1d04066503b83b2013c30181f6a07320e43c4c8510f1140de32c80bd051503363ae80cc904b1d0c41285bea06b195414446798b22152c2d646758cea170c33c4ff383aa0164100410190ca1dea07fc0ff002e04027f8cff31fe13fd602a860904013fce7f986951fe940ce0f98149068940c605c8651051940be30b864b0d2140b617c80db023d40ae2cb855309be16b2814c0ef1835409e1128219195540962cb85550e6e16ba60dc19b038d12d62cc84b49833306c60c853a96c72d8c5b2853aa047195c1445021876e407e390871f0bb511e60d2802488e711e42918472a03b105c28285ff086d406e20b8603029a10da80cc19d033e009280bc8150c5b21743fe462b8c5a16d43155015834a02fa809c85d1029125e23e849684d707640ed826aa023146c39744b5887a12d2807ccb3199e08a466b468f8caa0a32346c68f0b961a32806c77b10ca1dca805c3870aba063a804c72f07631e0440e886c83230a1414481a10cae19642c041878322149c0c343af876215fc1d750078c0e1924342500581b619ca801c1a70391400629f85850b453ffe0cd81c89ffb055c0df4ffb8a8e167a05bc0b3016e16027fcc1d5073a09da7fbc1d103cd) (q (ReplayFast.packedGroup 6 0x4806861877ca2270e0488947ef8a821fba8ffc0b90049210605c8840a3fb02d414451fb808610da8fcc41b0b0147de39c90e6a3eb1bac38a51f38b0a16828f8c659017a0a228f7c7bb10d2433a8f6c19907aa43da8f5c5c3051147a640587dd084d479e81e8426a3cb07dc0068210a3c717ec21951e188fa10e433f912ca307055c8c151ad807a46b28efc8590e4d215642a849a8fe31fc443651dd8936159c3f5451d82ae433c37a851d10d1476e88385a2a3b30e3c0c351d782be063a8eac43d095d474e0498186a3a311f42b351cf8dee13da8e6c0490861472e29c818aa39310e483543978aba18ec1cb871aa333161429f84c7083e46628e3c0f1004947160488186a387056c8789029026d470631b85daa37f107c7ea51bd8c0610da8ddc7f7103146e625e906aa36b05048da517b82ba45ea8dbc43d09d546d61c98186a367018413351b18fee21ac39950bd883e162c85e8500a35f0124219480390061c9a3f0c1550dea1f84436872ca25b1294896872ca35b02c406f51ab8b2606da83dd07b0a0546a633f868d1d0d460e0cc9182a34f017404d518b90d2055428e4fdd89f6107c8ce8fdc8147019405149798dc225e237ec6fd063e13da0b1c1632315469605c9034a2e30f5c8b890cea34710f425851a18872129a8cfc625101220ba8cec043086116ce2aa87370b65466e2c9902a90cb05a4432517190da42a40e05017a02e13fa400c0950ab218fc8b847ef883e140424a87ef10014656814810901a2035c8ca51998a0218b440a85a08ffb162c20f87fd0a01465e06b81baa32b306c8c9c161004946460e381a707c5463e2938c1aa09f413c23a518d8c3e1c628c5c31d025546262ff8432a30f15548c2c5930b59460e1e89008a30311f4253517f8bca3fda85cc1610255423e3a4880aa11317d4219507ba16605da82ac20720a941ae23e84a4a0bf0cbc1238364a0bb0c6c1af504f8a6a1c62825c67f0949409e21e846e9ff70db47fd501b80c614ea7fac65f1cf121960b1802490bb12fc32f8857892a129442ac7f30fd5214e0ea904a832307740c848518b0a42e2425c04720351ed616d87b483cf17c40f3484383ba417a420c1dd20d520d60ee908e9053077483d482783a64222411c223204d20861158ff4903b075482e481183ba413a18bc1d7062d0c560eb83148633075c18c431383ae0c4a100c1d3040108160e9820484f3075413c427583aa09d213dc1d504f509de0ea8276884f104c2134429882610a2215c413085507960e881e48a0713c428144ff89e213fa0f4c1d103d1078e0e881e28fc320743f0443b90a210ea3aac8510ea9202642b88088faf215c3eb478790ae1e1a3f7c84b0fdd1476429851c8fc721743f147ed90ba1fb23d3c85d0f4d159e43285668f931f24421480f8f9220d23efc7c90fbd1d1640887448ed320443b4475990221d623dfc8410f7d1dbe420876e901b2154406476790aa1d9a2dfc8270b7d203641085be901720a42df4809904616fa2b3c80d0acd1f8e40785668a3b202428e47e19016147221dc7e108751d163f1843a80171d14005514183324502879c6090407074c10150a1870e43ca84fc59b2141426e279909ea1170754845508383ba420a842c385210941960ed9064a063077484d50298b3640a260dc59b1835408e0ee90308dbf0774811468f83ba1a3a217c417085d10d620b843489ef13dc36f412b89f204aa0fbc1d903ed084e0ed8212842b076c10a428583ba0a122d7c5970b5d16b62cb85ac8423076c108420f83b6083a106c1db04191436279850c8a1313cc28444838836120a218c417086110ce20b84328963166425845b38b2e16ca146c1dd05190a1e0ee828685170774145428983ba0a22259c599096512be2cc84ae896f166425b432783be0c9a805c15f201507362cd81cc838f166c0e341c98b3607220e5c59b0395424e0ee90928f3f076c3cf503783ba40da820c2bb208145f606b80d122f7009409b8159031145e62ac86390e313ffe2cd8ffe8a17153c2ca84f3029a142a8bbc43f0a7545d62cd902901a204140128161183545ce265865f1fd145c621e84d508ed142e376850a9ff705542a3817d22323fea8b7c547200245b63bc881ea2d743c401251698b2a035c0a581b2a2cf16540da81b7029604f48b2c0d10049458e2cc843d0a75458639f87290c721b8438c50f18b3643c285dc8610fe320743f848039006218224bc439092e114c85d87eca2bf17dc32047fd8ffa1142077c0eb01de00928aec153037d456e2609150a147428c1fd51598f960fe23f3c8530fcd05d688c8174a2af15240be497380ee25ca547c4bb151d0d8643283608f6721443d9515587a6454e37a872ea1ef43dc289c5130a224022886c59b087a1354886450189e214028a8c43908a9453e0ec833ea29b107c2285121867e44841a0514b8f6e1d2600588110e9140d60ee9034a293054c0bc5147843238724bcc4f1025a140a401c81d10051fce43287f28f6b0b844bc417f83ba1ed20bac17f0a2605d2424c84b1091451629385390e2d403e77c823f201d450e3e983faa223134c25a50a5878e054c1fb90a52181053e0a79110a25f14dc29a8362a25313cc2ca912e90c71624894436190c61cba1afc35f0a720d828a0c3d5201340240df513f8ade15c41d943df8b360f7a89ec3bb07ed) (ReplayFast.packedGroup 6 0x14cc10a834706f20d8c608831d07de0dc4012803d008a2cfc0b88b8e84ef16642cd860b0402014402c810316f507fe95f82e5051e16640ff8c1505a22fdc13b8785208e3fe4611868d0d62309a13bc1d10a5e14c4299852103ce078c83a8c19006e309438e8b8e83ff4afc14785990b3609dc62c87850f1e1e54823880f16b607fc7fc908b18d22dfc17880fe83ff17ac0ff8c030d2a181c31241ff98d209841268bf903fe2f82634c59b148a0f544fd4b5b851e31a47fc8b5b0596301262cc1d1051e079c0f181e5005a00dc2f285ef0bd64b345cb82cb16ce2cc45a9928d16e12e5e5a58b9718d63164946c505251909de95f92c925a209da969c05904014b462cc868d05f20bcc4b152cf8b321ad434652cd98c20b2c5b54c6998820b2c5b04277851e2dbc6038c6318860b2c2f2839d18d207943238276a597041c07f52c9a57e0a3c9648b6f180e310c165839d18d2191c2f581e504ef1e148238276a593166435c868ca58f182c10052c58b321abc34652b7a56e0f9a961c59b24494b06349928ea57f0b945cc52b58b32195495a52bd8b3219543078690a5770ddc1b352b981721a3a95bc5750ae64ada8f9c53f23e54ade18d83b6a56b185c34852b386620d8a958c627255f203c3cd40fb80ba03ea956c5750ad206d2952c599081e1ac434650518156414417152a382822c92172c28f16aa0b0416682c717422ee45d78ba5254a2eac1fa82e517762e945d78bab07ea4ab2172c6470d320b943d4904704ee0e7c5d3833125454ab6323828f0b32166c95582e50f52411c13c80ab16ea036c07f52ab8b324aa6349868ca54f185c83252a5975e2ee419b92a38e4a2ef2950c03303c54a7e2cc859b253b02e494dc06702054a6694c8c31182208c45e645578aae16ba94cd299183a08d45e55299845a08ec5eb5227a44e08d41198cf2a44f3b4c11f8ca6a07b060491340c7806a109c81e80c6a52f17f41618676a52b194415f9082a07317ac94990390cd112b632586170d6612b2949c0331fed4a462328770a0c719241739051a0a209e2595c2e720c60322592c0db0361129e21c84c1094d2c865928b2109822caa58ec4cb16392c7e25f84c3163d2c7626284cd16392c9625e84c716494a3e325866e81eb03d480a528d88ce17d40218434a09f1564827528b8a8a13042d051bb8a8a169a252c4c50cfe4a2439685110a3216848dd84a4a51321ac43687f7220e129428785a0a36319fc82586f5236145a60a185950aa2142488585ff22d206cc0688433012645ec0c452879aa23abc15a8f64a50b0a1c14680b505ad4a0e31b8718a503010c2fa8467086549fe32885fd058619ca93ece871c561a8c740526d82861422798c849103132ce180840c993b32cc1188225047a3272659d26d046e087c6594f1d9e3a3cc47b4526da4da3282798ceb90562356278ecf1d1da20a9c6b64f1d854a0aac69e4ea79d4e3cc476582911ec53a9e78e8293054a3a9a78eceb505323c7293ac03f013d353e93a8eab1a9e0ac479b5275a4ea0a7c14c8d3ca4eb49d4768527b868a04a419352799a4e0ac46f45271a4f249c46a4829d1a6149c61519270a4f335a4766829b1e6549de93b829f05623aa293bcd4d053234e27a5cfbd1e960a647774947928e49dc79c829f1add49de15082b71a95251e7d18f2b054635824a0c5fd03ed24e649b89411272132c4974941899a131c49f4937928e24dc2618940a4eb35b414d8f36a4e7345c14c8d12a4e30ad4750526f8caa0a1a936c22b1d2149ae2c385a0a4d3161c26585a081ef03dc07a8024a4cf076c0ec8268a4cb170c34552638b2a141a870d0e10b45487690e881483570ebc1d981ab051149863b78134a4bf06840db47f188fa19fc24d87f10e5949762b785710769496e270863d08ed496629b81650962120401252418a9a11da8cbc04500921422405c5950296465a403c19b036d03be92080ee88f317cc13441cda032459a077c0ef037749040e681cb02ca11e20d8c1b10ae206ea3a2c0b101f9015e2b1847d08fe201c40580570e89495e0799255823e04848bac0d722e9494e3139251901e1e3a927c4c506c1493670d8e1f073e380a925c1a703954926293853708e903c622280f1096148be04a922ea48f1bd4431516581ae4592922c6f506a1490e2708122a173068c85c524182c23ffa91fc19b036948f6313923b80f648e63ac8832a32705948c9504b899211f421c904aa46f197c3955235850a48a2919c6670e5548c6167902305ad48be31e84e108e548a69149231245e3c5c1588d44a4630a4415382a51a9148be14c829b1aa148a69148eaf1a5a0a7c74e5229a45234ac1558ea0a45b0a4415482a51e6548ae14c829d1ec948a614a82931a61489e093816aa44b489450483d5152d48961e983d7141540360a9900ca447013421b44698b16140a22ec46908ba14ea309c6130c2214ea910c5850a05487e29f85430a8227d290ec7ed0935486e14c82a51e410d861b085a0a433166c1f5521782aa05e2638cc6d0e4a31c290ac41f0a01484e28d8178a4230ecc36f83aea41f003c144520d858a05fa8f5c0b523d5482e17782d6a41309fc2ed509b889a39d2828d0510f5510b6216814b213547ee38a85350dd611dc8fd846ea40f0f6418d913ea40b0f5c535436186c2204a4b9c9731481480e2ac863908dd))) (q (q (ReplayFast.packedGroup 6 0x2cdc5f58bb498df2f0c2018ba498d74a646388c6f1822086c1198c6a98e34a6410b8bcb179a088411c8bc517d62ce2637c217043208b41178be517d62d02635c21725322f8c5f58b3e98cb01841084c5b97be30d410b8235043608cc5fa8c59841e083430a8061169130e610b8bdf043208bc5fa8b4f185701841064c2386ee0ca4604c3b707d52ffe1108be697c3085c6138c35047208ec1108b4f18ce2fac5fa4b97800a0b0c15d8b9717ea2f8419b8c27186a085c11c823b169e0184108861518cd2fb610b8c15185a08e411d8b43187a2fae030861504212f866388c48972f3124613822118e20cdc61a4b95972a0b4495e92b517252e562cc92c5205e2e4e5c98b95178a08c45f74b95844a08645eb4b939796307410f8be2800b00140608b6e949b19fc5264b8d80a601ea5c5c6f523052e2622384e48a0b141460a83ef18212e162cd83a907cd2e0e1f78baa96e719fc6374b6f8aea15a40db4b6b879e0f341e48a1a96bf2cc43c64b598b360fa25a9cbaf174a0fd45d54b51865e06e25a6c5750ae614c4299859b07660d941f44b47842200742ed4b318ec603123a6c20b06c916e62c291ec8b6b166c553834987aa283218ac055258d07fe125806103c7185c10840ad8b32166c08580fe804f0e8c1a48314800b0a3c0ff8005004e4afc01681e30f0e1eac056442980aa080a172c37d06c90b8e2cb873e815b165c17182e707da1a4c955873f18dd009e00281ff05b24afc17280ad05a20b3c147802717750dc62cc859b06e1009e2cc859b258a009c6018b4908520dc45c34429a58a16642da902f17dd009e2f281e50f0e1eac2cc8026815b001495f828f015a0b145b792c516d617940f287850f2a10a495a8b58885316642cd86090402014402c8b510172040a056c00503fe4afc1478b310f0e1eac05640fb8b32166c02e8102815b16641478bbb004f10a43464005851e4afc0ff874d16a6001416280270b7203ec0564b3183a2079c0f181e520ea00dc2f285eb166103ee08980fa815b0a3c0ff92bf0e9a2d4c00282c5004e02b42dccb4b0d320b9a056c2e70b32165c34986990d3a02b4276846d18c114161f883f31859009e1628b53051e009c07dc2e7015b1a7c34c8c5c804f0a3c01681e30f1a1d641628b53004e111c056810905ce01ec34c8053171102b62cc8597085213aa013c28f0b71001695f81ff0e9a2d4c16c82e5051e0b4400287850f1a1e5482387dd0eb2009c282803b015a03ec5a3844b0b7216642cd8c010c92422c13c8b85014a001c963929b17d92d1e2dc82e700f61a7c0038c01166b192413c45b98b32165c27284298d260b9a07dc0710b3214bc2cb8521088e11c423a86c309d6042403d805316e902b61478505007617c432e8b5301f6111c5b980ac81f70a3c07d828f05cd03ee2cc85970b361a4c34f84e518022d1c324908b04f22e14052810501f502b628284470852109c278858b0b72192413c80af015a0b9c34f91dc8b732cf4601846d16991416282864917fd009e00280490bf610cc22385b916e6009a002c1e3000a0792013c5fb009210cc5af8649086e1e143c590470ede09e40018027029a2cd22dcc44716e62d7c324802d0b7242040f14b738bca1a74303925303c916e6223802d03c61e343c78759101e16e42f28b718d3a2d9e30386268b7316e45afcc0308c62d36600869f05cd16e62238279000e01ea282c5990b362ffc84582791706029400392c725362faa013c049086e10cc27d8027167a119c601402784f2002409a40058bde17942f885b90b6e17740138003000a00b401b850504f21e843d98b4d18722e4c62d833318560e7c18c4b4d88662cd438e8c6525022d3259acb3508ce2e525a9c1d1051e1eb43d48789208e079c0f181e5000600b401b85dd0b6e17942f785eb16620b1413c850597fe2e34604850524452cc65cb8c608e9b07fc16c92bf05ca0a3c167874d0d260b9c3d6878903c62cc40f2474d96c214bc29885330b3614845a981e50e9a1e1c3d582e307da0fc41fa8b6316be0df41d483e496a717942f78b6b16e21c1c5b94b318bde2dc42f28b6b0be22d9c016803716624a345a9474d83ca1e3c4078b730e9a0cfc5b4c597071a1cfa3a6c70720d22daa0ffd2bf05ca0a3c29785310b2e14cc2cd852103fe2e9462c87850f1e1e543a68b8b057e0af45b68b630bd62f845ac92b516de19145b9840307d20d741ab833d067e1cfc5b686930da619a45b4848b0e3a2d9a5f0c2bd0b32166c5f08b5100b230645b792bd0d1a2dac17b90f3068e0fa260cc059258d2f8615e85990b3602e407f810305ea0be402883e90d1a0d1c5b7860b04052e2e95f8ba518b21e1482381ff051e16642cd8b8b16ca2ff45c78c5121164b2c5c04b8f8b321a3435e8c5697174afc62c8785208e16642cd8b5b05ea0bdc20180ff22460a3c605908b17152d6e2cd92b707d10dc608280fe863b01840124277897a0d820ffc2e50aea15cc1e181ff076a0ecc18d8ba5057e0af42cd827707ae27ec1e6831c84ef166c5218a0924160f3c54c41ff85ca07fc13b82bf057a2d6c1b883cf154e482c6344b5b86e2166c50543718b360f541e48c69063b482c506427783fe4afc1478b5d182a0b1461085eb03ca1e143c587950f7e02d40ee828d0d1e172c2e98c2304ee2f8c634831d040e4b0a18ec3c30a62) (ReplayFast.packedGroup 6 0x17dc12f8853808207da129c25310a52dee5bd82b5056231025e6c31b07d12d068c18bcd168208dc6184b9780f62df63ac878c96f72f4415b8bda96f31b241824b778a62165c290873f0d9e1c625b4c217173208641188b9d10a62ed2252c47d09492d7633f8c50968b00cc0538b3396be07aa429c6150e830184109440d8a6214cc1b38365170a2d6a172c617041d09d606d81b681f7100c5e140058e822e9400282750e820b9459980fb173a08845d540fb81f60b94429840d000a2da41bb8b5d187103ee00282750e82214c1728b33081a15d42b985b5168a03ec5bc822104324b0c5be8b7706520eca5a2c5b521fa2da462b40fb85ca001413a8741166616d42ba85730ad24b0c1d983b5017203ec629832f227516d6298853325750b96429840d0aea15cc2cb873f185e2f941728c57076a0fc42da48538e8209d40028b7f182a2dec5a282e506fa214a5bdcc1517da2ffc6164b458e82305413a8b7f000a085c1bb885316ba448c59fc0670419214e00285750ae630dc96183b3076a09f4194929f01f6314a206c74104ea00142ba857317d22ccc429840d16f2088410c8b7d16ee0ddc1948b5d17020ecc961440d90a6001413a874117d22ccc2ba8573081a2e4c59f8beb06ee0ca45ae83b325862d125aec32906ee15d42b9859b08020fac5cb83b6967f00145c981f503e607642cd859901fe085c2ba85730a5e14c4299837101f60174086801f01720b4c3358b3f080e4a9430e85db16f615cc298859b0dfa13dc19183ea967f14bc2b4852107160cdc19a809f221610dc237440d8b362fa43a085750ae62cfc1b880fb01720b3c16986c1081e308c2064b3f90a6001413a874117d22ccc59f8be10d822f8c5ae8bf10e4a088c5a54be3800a314c3a085750a6214cc2b4833106760d947fc85750ae60edc90c840697c300143a08be096f70cc41b28c0896bb30cc1108bf2967f001413a874117d22ccc4298c53066a4ab2429c00504ea1d045f48b3316f62f8c4298b5d167e08741138bcb18220cdc6138c250d821c946104b5d8e8209d45bd837101f602e416986c1184d214e5f183ed183a2e4c114822b18222cfc194837101f630346138b5d017210045fb8c170746214a599cba5042e30a46268b870c2a083c108837700c22df411c8b32989b085c11d823d16fa2ccc1bb8c2a9853085c0339065041a18541bb8bb504762eaa5f5d00723ba2d225f4cc2f05ca2fac5f48c28968b2d1411e8c4c985330a462b4be98aea15cc61782e517ca0ed45f58741000a40bc5f4822518b20dc416986c10a0a3132817c2170a6214cc290806720ca083430a837d25324acc38c5007847a08e46184be98aea15cc1da850517d12f965f58c2f000a4a7c05c80fb18a62e5c1618c5917e22cec384823917c931661108223044a2d043878b4897d730bc1728741000a31645f5929f01722f8c07d8b3f0456089c60e870f18212fae60b85750ae60ed4282c50517d531663a08c2685cb14c4299859b07d22d6c5c2929f05c9314e629821904462ce2629cb3b045e2f12617c74104ea00142cd8b7b185e0fa41f38b5b170a09fc6298b7d18d62d34840823b172e0d043838b8698a7166c1be83e8985f2dec5c08c2987e22fae2cd85b518de30a23a0c27517d6166c2cc82f90e812fae13a859717d61cfc5e14beb8b32166c17a8740908719fc509474181fe2dd213acbeb176209d45f5859b108631bc3a08c29972228345cac3cd14112e461e783d715311d0617a874116a30f5c4bd47418b320bdc346859b0e81210e2cc859b0a0a16d417a82f712fa1a341ea87419426286433f8bba8a0b166c196c3c9079e282a13acbeb051e15d42b98843076a0cb460b8c1517ee4b0c1ce80ab06fa09d42828740865b2fac42185750ae60ed419692c306fa141420385b4865b2fac0028c37065a2fa41108219044a30bc5e98c4d066e314c3928c57189e1b045b4432d97d6210c5fe8c370aea001414785310a6615a45ca8c5121161e843d287b30f920cb4629872518ae313c5c88b6918d643f41b182cd16a12e4634986c10d8e31346258339893e401a196c217205e31ac5e98339065a08c41178b9118523164092839f068e0c4a817c5310a660cdc198836321f92e5661b8005042e16642988533172a40bc30b8c4f041e1c9462983372565210e421837d17d6210c00285750a6214cc2b48c6b06c60b045a84843800a15d42b4884318d60b040db51dd847608f45a050fd842e305c6178221047208ec87e484390864ab287ecc5917d1210e87e8beb16d2001410b85750ae60cd419583390766210c5c991230d822fc49618c1704322f4a87ec005172e31ac1be8c39184d31be2ba857321f92fae2cd8c6f07d20df45f5512397a2305410c8be697d731bc5ad859b07ce0fa418d800517562fac19e8341172e0aec5d2870704762ed25f5c59b07d20f9c18d85330a620d945ad81dd04fe001410b852f0a424204635833f17d60b8c17c86d30d9e1bb437486eb24462d1c237820b2246460e8c1823f04662f5a8c1cb49046a2ce2891c03f01392fae002859b07d20f9c18d85330a620d9410b8bdf046a08cc5f5508183ba001410b85730a6214840fa833b0dfa31c438c4ff9858206e2598c031166131be5e1840117560014637823b0472088410b8beb17392fc65f8872517e531c630a8b4697d7)) (q (ReplayFast.packedGroup 6 0x47ca5a0c4170832024c2ad8470967b138404c4b39993a335c75a821d1df12cde20b841924052ace12c8c089087157427a84190df6057c29d482985520a7415a8f551e4e356c05a8828904307b419f48038b1a200c28144d389a6409a384c5910a1116d631991c08aaf198435542ed8b26155a056d0df22a9001638480ad104203ec20787390b6a2e645d28baf03d2001433a8bb90bd607943c387250f562ef417687070d462ed2410c0050b6a03ec1c48a410e1302b441045b5815a16d45cc8c27174916d607d85b506ee02b45b445b5815a31aa2b4c00d002e037a298cc150a620a941598c208a632f2c1568bda8a0b0124206c5fb086d03ee00281e914de02b45d28baf01f60a4c1568ba116762ee20d5cbaf055a2ee207dcba5175e0aac5aa40ad8aea15cc07d80ad07860ed428281ab05fa0bec20685990d1a166c4c4897d073a0f544218c42881b1664346859b180e26244be867f07aa284a0d5c0ad0aea15cc07d83c3076a141496183770b6a076c298853306c60c7c5a78c69035610345fc8bc704662ce411a8b3d180642545a3440d8aea15cc1e183b518d21c242068061042218542b48299073a0a7c4be811116ad15a66168c3d046a2f42206cb41081a0a645a18233185910362cc8bd117ba0a841ce8bdb155a1b1433f8ab2835702b42ba857301f60f0c1da850525860ddc298853306c615a419781b4815b03ec5d081ab01f62d845d88b5b015a10345ba40ad815a2d5414f8bae815b00142cc859b16ea2eac05680ff166e0bec520823f044e2ed43cf8b9c96c32ec407d83ff16b52d7635e868c835706ac07d870917762f0c5ae849f0cfe2d8436486d318ba30041508c3a96c306ac07d81e9000a15d42b9852f0a6214cc2908989157e0bec20183b517fa30dc14f8c2316c52d760f485991572100c5d847098b321a3496786bd181506ae0f480050b3229bc0d5840314ea25bc180868d16e629ea191c615048217dc8f241ab800a07a4537859914ea25bc1808b8f16ba29ea07dc0050ae603ec5b092950ca24b3c14381ab05120c8c007801f016a1c245b68bd3186e2e045b282b1259e31442cc8a75093e19fc62586cb14f52db65b080fb169e00149678651050e15cc0d583230512003c00f8709016a2fc2384c5fd0e1209640fb4b6181f615a42ba81b50ae600140db80b5050a0ecc1978bb117662d3e002859b140248141ea8c6f14d92d3619783b28e1319440ee852f0a6241042fe861d0bb50b8e1428287001e307207dc1e9000a0b8c82080fb169a100c5d98a6e81f70b8c820800501f607a441a86510512005c05a820d07b21c225a6c2e3208203ec0f4800517be2d345378a4107fe30d462d823307b22d3c84a8286969b0b8c8208bb285c70b8c5e14b4996f62d845ab82b316d90b8e2cd840307ce2e14171440d8b32166c96542e38b360fa41be8b4c81f70b8c12a80fb17e50b8e2cd82e301f60fa41bc840c85c714c42908249049a0b8c201871a85c707a40028a6f05c62dbc05a920d16912dbe00281e90e132fc453742e3800a07a453782e30d922eca0f4c0050b360fb45b78c1703d22e1c3848b7716f20fa45ad831b081a081c05a8289067a174c0228b83827600925bccb83175d2dde0f48bc316a60fb45bb870903d22d4c1208c1707da0cc45a6470983d22f0c5a98b6f07da00145bb8bd507da07a45a98bc3000a2dbc5bc8c290e122d025bcc1e917862d4c1f6800516f207a45a98b6f17860fb40028b77178a2f560238c24978b29045d9cbaf17720acc5cc4b878aea15cc5a5c1df03ba0eda59dc0b524192ce659c8bfb053a310259cc29905663012410cba5185e2eba1b8c1d3104107a660b81e906f20fb42ba85730b3615a41f483b3065606d20f4c37116de0fb400281e90e13044418141e998620dc45b783ed000a14bc2908305060604540838709167629045e2847717861b2435e8b4b03d22f5c59c8bf517a907a6297852108ee17ac5d98b37005a07a43c287951492113c5f78b871832318a5a5c52f0a4211dc6308c5d16962fd62278a48978b1b3c3628b4997be31b41598c4896772cec3678bf517be08745a74b3b96762f145eb822b16712cee6198b3b043e2d22619c21d046e2fba618cc1707da00142ba85730b360df41f4820f041a172c00b828907690dc61b88c1707da2e4c19592ac984f08bc59b4b6996d22e925c9c5750ae6166c5f683b28e13305c5b780050aea15cc023832903ee47ac1db4371800a0dc4613837106fa305c1f685750ae6166c3878b9306522fa21b8cc310e1e1c241b84be7a4a218921b8c3ed0b2e1cfc349837096ff1dec1fd4371800a29045b783bf17ce30f462281d30c121784312882d0f2a0804410805916860dc45bf4c31800a29041df8c48985f0a945cc4c2797ea309c10c8223044a2f7c5a78be118cd305e1f6859b07ce305a60acc41182a0aa45e84c298d9e0b8a605cc4918160a846364c258c0207da60bcc171761308e6118c4f21262ff414c8bd31283011c4a04c2385420acc5fe8bd3016a0a2c0238c1d8b8607da60bc3ed0a092e0e5c18bb098232df40f44c0d816a0a12604c5f717ff011c0fb4bf38b3641045f94bf788da027a5f9c40d07d12fc65aa8b9905622eba5f6c35707d12fae36d831897d30fa41d94b3380662cca5f2c01705112d1e30a85f3168d2f8e0cc915c97c3) (ReplayFast.packedGroup 6 0x1ca261dc1df1875404e2c491d320261caa952c76f0fb54a7e2c284fea5371f5c4174c6182763182318c63108e502de296815d016d4a661d881c2a52f0e7c708528d8c3e1aa28f0c4c923c111a60ef81d9067a0cfc0968468a51306845a55285853a382293dcde90432380289cd1391ca149b616f83f8a4c713349315139a27238ba931c81323751e6e3e4879aa37310e48dd88130fe646e2929d1db0fa104e664d8de9043a3802095c1390255490e212908ea46f1a7c72343f384460c521f7c3ef07e6387a605c0d7181548ce1f88e52a457077c0ee83ae871f05041c7521d85f20b5a90cc4d9230948560338212a41b17ec2fc8506a417036c0f682f105ad48161de92038cc2396a5bbc65f099616845bb88148afb15f40db47838b121e0a61ad079186930c617a840683531624618412b835204aa89cc3f51cc130761e5815722712136406884c92db011c05a82c1183a0a223dac7b5184625b2856c37b215947ae13e83b6a3cb17c40f551dd8b2644ea3c0c781037d472625d91c8a1ff163487f50eba1d6474e2c485a28aaf0b7c2ab43fd85c20ff28c0c4bd2301472e2c987d4a38f0b0463751c58bf610ba8b4c55b028610b40448551082e45a28e0c43d09aa2fc28b4d01922d146de2c783bf246546ce0d081b8a32f11ec3f151898e861d82600c2df1801460e096834489071964241517b863620828b8c59304e941e620c9078a2830de482a47098a96465c384475f8bf617cc23747538ebe1d4a899c7e30ef903c626c80f0a2570a44768408188fa020262dc58f18b542661b880552131448e56c82e1149d2f3616d83fc90b7216c3e64799876e2f341da47498e921e6288ac0db2061442e26a84b4a21318641094fe38b823f8a5b9c5d70ba6106c5b94b658b9e10642e9841b16c943f623a86c308e1437e12b8f46a17b024c92150b1809e46f284ac41f1ce142268f783d706a1420693d833ea0fb02c407c503f841a083c03586188e13152c88a91890e1140f60a681b0a07302f4146455f854a3bca24ec1d903ba0b3a24cc4990abe1272817c5250a4e0d92813c4031ca1405e2319088a00f17ec327866e9ff319443374fe38b9619ba7c9c5250a4e0d8a7c7c05d01313c967928e4a9e8f18041638bfe9e4b37340b88c969df30b2433a4c4184ce31041374e978bfe012421b450d8b2a0cdc28642cb859619d2290c5210b0132762e285d10cdd1cce944873288d31b842344c71897a49aa637c0b501bd03b607691c698db1b1c08f450da07e1432635cf371e420a947554c69a27e44ea633c5950b01026e04d826e98c719ac2ed409ba366026a630c19d02c531761bb9126801749840054c5b877a48ca62cc14d0b2a48fa48fc19b1ffe072c0588126923b247448f802498a711d48db847298a3156c88e4c4f828244aa125c55b049531362fd9222989710f45f8424b807a101c1b381110496018404e4c45898e107c80b85a0988712cc25b843d09dd310603082148a1b1dc42864c3d811245f261dc1d9067930e6263899e986f11045f84c35810e11da619c58721990dfe1bf82fb224d30c68a48c2fa232433213ac1a104e930b616f83fa9853054c8a04c27a39a302c2184c2587764292611c2e105be2902610c15522652e862c9854b1741305e75b8bc71e3d305606e8c0b829206c2603c19f01aa06da602cc051e723e4c1cf8fa2980b3014799839b1e4930161d1839d1f1d300e20c84f50a75300633186aa81b3161c2cf40d381a603640124bfd8a4e45ea095c32102b204aa5fdc51f0a5a062a5fcc525239506ce2b7857f03652fd60ef81db06c92fce2bf81b697e311dc23889a78bea10da458c19d03be0c9c2eb9018915f132c25f89a6810313c42c587e280ff01fc000808087070e0c0c7438f871e471236ec345067a1b741934189915e22c4012408982ba02240c44bef8b2a06840a681b497bf13548d14bdd8cbe199c50341658b164852093c165024e00925edc1db18e12f5e15a903897ab163c91b4bd382ae45c25e8c54121791ff62a087fc96432c745904b1f898a2c7a5e5c651252d2f1e148922a8877105421d4bc580be40f207ac48101e92ef605c828483cf07440f34bbb83ba41f25dcc2bf10691c262a58708976b0f3c87b48198b3e133440c88490d59215e23e885690bb11f42c7885c9763069c0e34ba1829a1422253c47d094d2e761dd923687e344241f783f11c392e665c5891a9287151c2a189429273005420d85d30bae008c20c85cf0b8e05040d8818723a647145928111020a044c0fb8677081e101c258833d217e428439c89390d0e0c9c5bd8fb31dca3f9c1d48f470532236a5c7c301170f1ce42074b85818206c25c0c54f24c52dee5bd865f0cce23825bdc93f0cc223625bcc14121412dde86187268fe312fc3f845518b2a15425bac41b0ba610642e784d916d1236e46d867f11c12dce391858096df05040d84b6d9fc23ddc34c8fe296d31a242574b658d1212da5b1c25703ed2d8633f8906967313845a04823993a2ce44118e97045e32ea5adc4170832156c23a4b5787aa42c22b3c2f5081d0e962bf856f03690e863dc856706a60d441d083a5043a3a825aac38905fa103a5a7c1e124e20acc93b43ab875616025a3d28505a124ee25c8b37126324ec25e84c7126124ee49d84c1125d15462a8926c9687161c25e847d243a)))) (q (q (ReplayFast.packedGroup 6 0xa4c68b529ba53618aa973c5d10ced4b863638e18a59f4b3c9708e130526396a970c2ad052e3822967ce031c520a8470f52a5a05245928efc3cf259d145e28b851520114306433877d20224302240c48117bd47666f68dd5043a322288fd11f02c947268c9853aa2b30f3c5ab83bb22b1458e0cc83bb0f0144f697091f284ef14fc13b50eb877643ac1fc511f8ff61fcc8e4511d8aba0e4c0c6511382b62ec287dc6ef25cd2ff60cc8782831f302c077408b8ab2458a041c55d01a2035c0c78083011604dc0ac90fa831f2ff40c74ff383be076c1af4f3f8bc644f2413c60b0c924a922ddc795208e3fcc2dd882684c309843204cc79e7e11346635037889a3b6a812c5f30cdd05d60ba85a29d9b41042034999a06e1944848828a92cf056c60d47b58f6a29bc4b382dd13310f460a091d882bb057480d43a3954e28341e88a98869f0e8c1a78a96816f056405b4a798da60c22538c5b114f11cee2c990248b6316c453d8a730cea197c5388a6f0e763a2a757c73705d929c6538896e978f3abc9168bc71e2d3abe7578ecd052e3a82125c15f071644746278b6f0a4a092a177d11f08060ffc14782ef130e0c0456c86750cc23e82177c3ff05de444c55883d923be293c55186e107860db44ea814125c6313c5b792f717f20574088803d15b247dc04e51dfa2262ac41ec8aa307b6285c17782fd23be2b6297bd1530cc2219c86187270b061f528efc6e10cc23ff4898856123bd444e8898a79077a4be288fca7922270bd44c3508d82822dbc62790df067906960d281c685df100c1ff82ef0e290046008832685df100c1ff82ef05ea29e472892f71cc1409e1ed83dd064d0bbe1778403204e096416486c5060d409e7478e610e4a3a2a177c40307fe0cfc81392f925ee29e417782f5149e1c54846911f13aa0db455191130ab2028409c52f988063982813c3ff204d4bde20183ff077a2ac41ec8aa3223e27541b68a4f05f6261a92ec5eb056a4a4a192c7f321ba0c94835491f8a8e218a0e4c15f06c5049e0d381c90396052448f8127036e02e492e52f584fa00928edc4cb0b4931560a4891e909b315481f8f0e8a2314448ed46e7909a1b9a039c073211d4bce96787caa1b71bec86d50c78e6e431a978c06d0421494e05685a2984716242a39253184543965b792e3182a035487252ef82b64b8e0a0839321f54b862548812a59b1f2c96690dd24ef1444397527182ce3ffa864c36b219148ce7e08ed1053a3cda289c51316ae204a8d4c4bd24d646a440951e9882647a21f8d23307e20fbc720479d8f3a209a930c48b0896109a339c28f0ce5213e27e9077109e1b9a267c697093e133a8c8ce0b1ca60e6c1d18e08a03b172c3204e0b87360e7c7054213a03a084c035853a9a5746441f44b7d802e003c04e442b802e003c04c40c3a4e249dc15b82a11a55002e27e81d10bda104c5be81eb0016030c215813496fb13f4930878a8ed300bc5be807a815702ac84580e90ed21e8a18bc34b062d4a96100800704f1308e1b58c22a42f0dac90b41a38346071a648c4fb083e309c6485089829203740dc4f858dea4222215d2a5085504ce09281329df708741178efa98a73e1462984ee9fcb33bc2268fae8bff17fc8d74f858ab215542774b7d96fa079a214d2e125c50c5e3ca87b1085216f418b4f7f9fca3e1434d8f7e9fcb1a7c34e8fe4a5db014c3ebc02900f5189e2ef8609089e1a8431347938bc60dc421387d70f254a1e05c828c9a634a1c69851ad82b62dbc6278c1b020a46b291fc593247d4bae32b828aa3f3166c0cd91f8827f04fc06b81b089531fcc86e84a887630f3c39883b122b9111625784b3088a03e2974d035002e0842973c55d0e2d4b960308245013d4b8e6ea8dd90476378a0e5c19b03954a1e9719287054a0a9c6b45287a5c635541589286a5c70acc15a82a91aa134c69718d311a5a0adc9434d31855a34c2971ceb71a720aac76652e1a5c208c41168e48a5c3389c11a8e1ca5bf1bd41a951d18cae0a1a8d4c58723a112a625483258a321cb20f7c32506aa00940f7826884870d5c121513d889a109a40ec2a11039090e121820c98470f1489e45b192de29c453785930b6129c653983ed25ba29ec33a865f235239e426484bf14e229d44008305184638a296ec4e30b6546a653d8a730cbe25bc26c91a914e94b6e87c8a00a5b3194484152d787320faa968c0f314e948861e79220a53f057c37d838717e9144e0cc85130b4d488686e810125a122c60d088b0a07314fc9104fdd8a7e4a7a0b2c54102c902262ad80888cb3196481c4bb5888e3f72405c5891769073640581cca4b3058492c507b8a8641ea24bc4bb092d2e762c78b9c96af066486e810116ad4b5630b9096a59744c496550f5879e43d2968d01103811c6e31d871aa59f437439852cd879e1f2c3bd90dd2021206631088189a630abc69852cb90261692964d11902ed16d638f87210b6a407c37c8718a58b18ec137526d877e49b282fc37d20bd45863b987770202205c8b052c3a20e42a48b0d0cd0ac24572892d0e70ab2458282fc6fb067e1c5438b85f70a4e15641b2905f22494afe31c84728353151c0d44ffb80ee3fea95ec15303814aee2a391d2a56f16242a390e0a56b038c341908ea38f011c8e351f989ea47e2959c5890e554ab61bd833ca5570f9c1b347298b12) (q (ReplayFast.packedGroup 6 0x73e0e783c3123d073e85f81ce8623132c4c1430fa5fa3482177c5410c46059213bcc8719160e7c64741cf8042261a02bd27723a5008601090bf05de015c39c827680af008485f8ad900420f6c85f8ab107ba2a8c8aa8867218618b4177838d120623fc81481cd18162b3456a865f0b1e316c3938a710dc22c9406d812d02760594012831115890086977819b2052015c0e780210dea0c3a010c2fb05ea0082187c38d061e103a188d0f101d6156429c92551c2e0462187c589039e0f0c8a9836110da12e48838739061e23d44798acf24ae1314564430f897249a425e8905120e495c56942738a8e491a138d14f2241073e2c492ef07ba271c2a38c0b153a073c47288e30b4231c425c90d7153d073e1ee8a9d18b22a846059029071a0f6c54b88e511c60f0c409881521ba430c3988c5b14d6159c5928739025a04ec5529199004a19fc54d80eb09022a7a07ac38b0fb9015e2a3853f113622648b389d280430f6c1e1827101ea172400988731182239c37a88f3235a316444c88f9086e0e342c5854309e20db40aa81dd03b2073c010834708d21b743fd8805025a1ee43a7835106a605ec18881fd00ee0e8410e805708463afa138c347205208340c785c7002a230c0fb83db11d246b444d80230bae409c62c88fb077a23d41b6801f050a23a4438841708222324187831110523a4c7508ec703fa07ec1398271084a108c847482986da007c14285d30b8e2aac41486771f352aae2e985c707fe19dc5e348c99e463aec7c6829107fe3d4207ad1ad181603d213bc38d081d03d60cd902922ce0f6c1e1818f04ee0ef44e48a4515562abc0aa836d0cce163c37a872f0a86219c434886d21861eec883872706a20e3485f86e1061a2ac41a0833f18e204ec1718aad22ca03d40124277833640a48b383c3119203cc0758025027606d40d885830b2645d47c889d113aa273c4e986f504ed3e467308401119739046e38171191d23261a39029041a066c1ed818f183605848c99165036e15b480a828705c620d42e88d31204e100c1ff8f0b1f220d2c7ce418fa35a23240c783c314e2232c4df86f50a8e302c2c48361097229cc25e8a7521af3cfc0799258831f2324465818ea16719fc1925087898a19fc89e471b8df60e1438d424b87b2092a83bd1df21ad3d1e0ab91ef25bd3cfe0798c1a8e37155439b871a9c2f11b438c4ca3897e197c395867f064a21622d5c5550b56137431c90e70b2247ea5ebc6fb0a752e166fc82351ba12df66678cb50432328a547c12d17092a261e98a6c909700bc79f47dd828230ea3c9c07722ad125e20f84968ed737441188df88c5308bc6e84627809a10c2311d0b302f509562478bd68407080c2608a8e84072a2425e8a848167446490b4027a50a009c32e930880fb17d48d7402784aa009c31482970542197414792fb1caa387c720860320762d8c10b82590482323c72c8df30c1201540598e57089e189c41688330f2a1d64101834b1c660cbc6e38171005601f2059c047022a46f406f884b0b2a02cc0da4255804e18a414b82a1250a197414793091caa387c12a903a8b7b14ec1ad910881d31a5c305849f01d21a143e4876a862f089c18b437184560dc2013c629052e0a84942865d2612387c013821704ae09641208c8f1cb237cc1b8c609089a00bc2f4879306e2198c95840278cba4a1498492fb008e18a415082971c3e0a3c6048f471cb2009c6e38e5f0b7a111c2268c8f02222df22dec0390bd2370c42787dd0cc216f4419862296fb0274050880d80be4b8a013c2a1052e387c7a38e5f051e011c0fb85c11812396419a832f1c8238cc0138447089a323c08881410141009e15082971c3e2df46478111004e1984315822918ca37ca013c6db0bd2104c32381d5105a1ec440680270c0e394c72e90871cc12df62f4802f047e2df4333842696fb1f7441986610c5518a6942865d1ba618a470392fb1c120ab47018255262118a632e92851ba618a4987828f0c0207dc02392fa8c5318a47068b7d088e4a146e982171c120ab470182570482321c6f5802f00aa4c5a6e1c03920ed18a69428dd3051e180c3148c8716c64c32314d0f31c0e4a146e9828f2076085c5be84470c52385c19d83311b863824702802b02e20ab40928e03048237ac02a9314a1e74a146e9828f207609549864629a50a374c147903b0c5237ac120930c8c53179c9428dd3051e40ec10b8b7d088e01543148dc3005605c403e875b101e38241568e0304b241fc70846298bce4a146e9828f2076085c5be8447065e382470282ad0696380c12c8e110c1218a48794b7da50a374c5be87711c192df698692851ba64c4c12c8e11048237ac5be8c8700aa09547038217005e113498bce090e4a385c19d83311b8638140b88125262b01f418b8750a6274a146e9930d0cba4bec988cf47261f385c3928e0896fb2df4986ce03055a38225bed2851ba60a3c020865d04ae4bec0888b7d01bd060e02f818301314c2e08a830897d704945f552fba5f6347468b82a11a454c266e98de50542376a983d307250b0acc94253079c260a6472d4b6380822d8a982c5350e254c0e9818dd305623822981c29f0536376a957c335036118a69578628a603095438a52ff9cfe113473952fd9c220a7c72c52fba5f6384c14f8e5aa5f70adc1518e08a5f30a5470452f79a3a) (ReplayFast.packedGroup 6 0x21648db4023802a01d443e4015802a07a447b802301c61cdc496888b082e06248cd892506a6249a071d0c503d1008e85f81e8802b038c0f4802311ee220c2cb8843002a007444d89070e6e11a438d84e311ea23c404f88c3097601dc67e40e3910607a42aa88f7000a008c2cb8843079e461425c867f0e62219c43590c31092155c07183b1114245c444b40e383d2164c2cb84f5032615840d38b72804707a400288f7002a008c00f801d01c6242c1e2891d079e19fc39888672186221c8b888cf236e244a1e2d2dd110d069e0f485550ba6173c2e39171230a138c3388b7b0d0e3a1c39583bf11b5038e0ab83ed03d201d4002801f11d20fa40d091cb11360dac7c2830d110645c4908407580ea038c44780e30aaa15cc00288f71112221c0d383c50e7622421e2c88d0cbe163c37a87f1018246aa071c07501c6137448140e380ea001447b80e303d2155496e83c522e2461425c8b61064a21144838c010b6107a603a890281c724f42aa92dd0ae6248c49f874710d621242c9867f0b5a12e42ab917111b101d603a800511d101d6441807511ea23dc25e858708fa038c0f486f50e661bd407184bd0b0e19fc208854706c110462088545097a161c2d088130fe6129c07091131135104644d8907167223c20f4c3df11c9038e1e184bd0b0e492c84f889b01c2151c2d088130fe612a4253867f0d2223c203ac8f500ea241c25288f680eb22b447b80051106146c49887a50f5e01d4441851b1262038c49789110b0e4b2a071c51b126246ec409913111c901d628d8693082207a42a3815311d6038c10b86830d020f3c2d392c322c2204c40a881710da488487a87ed0fce1cbc07284a3094215840ca86f111e221c447a84530f0601d422884212569038e0a9854708221a0c34083cf0b4e4b0c8b08813102a205c436922121ea1fb43f3872f01ca038c25184a10ac2065437887b9118e2314437878308a601d4847842108a11ee61b7817d00ee23c20f4c8eb03d2226a3d7c51b11e223a439c830111ea161c3d7840f072a226a3d7c73919662d541ec88c31ff623923d2c7a5237223d23d2c51b11e11e0e8cf85e30bbe12523a7c55908e91d1e86c8912894b161c25247238cfe1bd439646918a36241a2ebc62122a116963648e7c8acf205486645179e5e3c6c1528ea48a271d1c3ed44ed9e6e3da414b8fc0872f14fc622416b9ca6382c71a40c38cce396a002c16b11d6030c00288ad21f22392002c0c3000a0e5c44183d30dea151c47b84ed0a2600840e5890701c2131433f913d0a1623ea289c8bf0b12493a276c3d30dea13b445d84bd0b0e0d82276c739004232ca1cbc5131205030e002851312060f545fe4005800a226a04bcb4f0185001604b8005072e05041ca83990046175c1a383270362061c19e834121be1c1c2074397812e0e541cc80230bae00141a383270aba4b8c29c815b0e3242341f590d2812f145c0b5888a800b145c0b5888b0a2e144c47b85d30b9e001444388430df60e5c348809709da159c49b84c1098a267a04bc0970c7e2d6a2b3cc5f0cfe26221cbc739072d001628b8887072a173c00e815f10861bec850821106ca0cbc00245178a2605ac47b8567124e24ac20b8551125214fc27891a903324bbc45b451382d6137685f88ea83132e84494416b89ba145c0c4819902d623dc28985a51ffa227a2d2c8a50776163c2d28ca31151169643c83c703321e940a883bb002a007439b84690e36138c4518895013e12ec8b190a7047233f2289c4dd11ee144c1dd85971086105c17685510e6e245c552858d1946244a289c5171716062226ec4dd02d6229c28b818903d22e621e2c59b09ea164c0cd8b72831323dc26e88bd02d6224c75788bf003a007c00a80230b2e210c0c483c507da0e642e985cf0d0e0f9433f8e6889bb23dc28b84dd0b12144c1e3819921ed144e00a8023003e0074289881321ba45540f481888a27162494585a5117212e45a0887c89bb05ac28b8893078e1374289451782d64bbc44d44dd91ee131449d88a888d3137459b416b88d20f241dd90c902d6145c45681990f06240a28bc4f50732165c47b859316e6064c2aa846907761c8c23e858f1946145c86388be8a2f0f2486085170fc51c8e27a83990b2e23dc2c98b73032611a43a788bb184a0ec41b7867f0e46142c4a2416b802a008c00f801d02d606243778c288e9f163445d8c250e9e0dbc49f87238e36231a234c8f70bae0e642e9872323f2164c23489028a37138459b44698792175c1cc85d30e4647e42ca85931286160c1dd841123a6308c43190b51026205440f851b0de61bc486e90c30fa61cc484e872b07ee0fe434085e706de11a443a89131056316c336c7af05cd11a640f87d307ee205c3bb87e7082215cc2ac887111e223d42298171233223ea229c439098211a40be84530bc60dbc8cf416da1363a120b5c16d002a008c00f801d02d619b43dc8189184622f23dcc3bb078e0664852878306d6246a1fec36f07f91e9637d866c8e9f0eec5ab9159033221641d886990e5507a60f488428cdb165c2aa8c028c474c1c98445738df6166c0b38c028acf0e5449c44818aee15cc29d44698a8a456a212c66d18c5108e3e487a481d3191407443a18bc211346e143538cfe10e420f885c839f012c0fb402180420f744bd80210dea073c1a8d2ef1299))) (q (q (ReplayFast.packedGroup 6 0x2f32479c6fb06fa1c62478c04f08e523ae258800491d30de48bd48d9852e1caa3a6c8d9067d1bfe13f827d0bb6009437f874c91cf131c8a646f78df21bdc21248e5879e285a471c2b51a391c4e29385390e25134e31c855909a5236e1f683cd172228220e4c6fb0391233e4678364904307b441088d992f20cf2467c53b0c324bc2056c0ad2001186e837815f063604ac1b2802518ca09f430d8481076d23260b4886520de47aa463c20904cd231621c84bb0ff9230e6e38e5509fa397a460cded1c4e08ac64441e597ce07923f4c34b1c351de68cc8a0e8baf175c03b87790fd122fe370918c917b156c04991c091771a8c73b48b9988613aa45bc38d171d1cd60cc83d50e69179e1e483bb0bcd22d62fb86010e31225e78e8b3b112d22c625b8004872b0e545c746e78a72149c1c8863b0e3109961c882648bcf16242a390b523a6218c40988150de21bcc86e90c30e621cac2f386450dcd22b686c836b214520ae41589b6915722ac4568ecb056e34da456c2b3056a359a455cd7b1dd60ac47dc47e185ae0b3c9068ff8802b1dc400a4563a25a158c3f048a987aa42722ebc54900ee175a44dc045007e046a0bac54702e9145e2b883b68523145c44d82990521226e44d8ec8914f035c049855b22fa45a461b48a5967e30ac08c4791844a0bac3c848a380aa182491e48a199a20a64660470988361c2244fc56d0ae202fa44dc51705263aca148cf2f05223d8244cc89911360a641528e02913737541498dd29133376c70482911c3d225e635889722563da244bd21b05263ae244ac419083612bc0024893978e224c44a8293055a3aa244aceb705423a72449cbc7245a0acc60b425d84ba3022448c0b50515223e2919304911b483c0fb45cf8b16173a445c88b1d7a3c9c1488f549117222c78a82a51d3d222e14c82931d59080e1018a93151a131c54347098832221c00246918d22222c44682950e1122364458f3305563532445c2ad055e0a5c6a44889a4f638ba443c4db0961220e264841f093102ee1428bbd0176071a43cc6fb06cd21d6975858090e711f425448719cfe39cc2248e7890df0d2c71a46dd83420ed20c5c18b170a37c20c5c18b1c92086c6f1418b843e08a46ec41598316056436e485d9c9205c464a484f8e4a39aa3eec33d0dba06d400c88b0873b1734836416b82d646443ee839d1c09210e19581b0905726e420f89ba905315542d64735895e12c433d80e125321cd2402c4fd0e4d1f2e1fc87cb0fa21fee86e910700ad1fe62f48035084d03f605c80fc8fe30f3c50747ef8bca08dc7fb47e58052426222bc7e508ad1f768c88e328a23144465b47db8cbe2c6a1a7c34f1c011f2603b916e8a23144478344798bfa11e2288c2371d250fde1e483f7219614443e847b987224a0a3d9c39920451ebe232919c8f4b1a6432284930cd11e5e11291890f21181e3df87968bc3181c2f0823b20b11e862f781ea8c931e843d98bea84f3412483340cd8c92033413c47658fbe1d94067479b8af215ac0db47918c124b4a3c1c04308191d9e2f986c30c81147e2b5851f022a16b23a3c35718551cde2bc856b0371148628f8520899f122c26747338c16306438dc79b0d0901e63c880788e130a4c6b446918d221c246a282a11aa11c2615b82a31e2d1a466aa8f1f053e3d92343c5c10b861a222e9c1f505a9007e2798c66803b007400f80f88b9f150489b45b3817203e22abd2f307f5135e37d83e887570eb41d544cf8ce2112c3ec87f9099d036600280d909ae136c44144d789ae240c06c855701b2135c48185b311d6001420c841b095e19ec25880e1166e23c48dd881321ba488486c8731115a23941e183c902ce436c47445b381b2135c48185b3000a106c20c84b1110603cc4568301095e19ec59b873911e246ec40990dd219e1cc447283c3070210222d9c0d909ae240c2abcb3711e2131c47a44d781b2001426b85b281b303642ab888281b3241c002841b0ba610642e789031106036447586890ae612bc07080f309aa22b4478922124c51a0e2268cfa81b3220c2e785d3000a106c20c80d909aa2da206cc5cf0ba6241c48188f1000a220c20c841b0d1212bc47a80d9102643742c38573021e1a0c45690cf23da239462e88e88d07220c00280f30ae50e8e1e792cc806f2dac1d1400b806e002a2d5c7370b5519c62f492608b8f1ce45aa43978b0e0e5a2d8c04125c915ce5b280048aaf2dd4002451b858e2aca241c2cd128102f605e84828a1b41942e590828a131a0495a4507a3ee449227acff320ad13760ab8f848953162c3f744a78a8e4522251c09524b512862c8870888d30534286445d9ca238bc11c845304a6326a229ce2f1ca2088470044518b2a10da210c0490a0a49048f14417a3b2108420b8dd08843088c1108b7c882f08b46f844118bda213a1e2c3c50822403c11d8239197510461e28cb51dee08f477e43c5878a1044111822519bd10461e28ccf04563d621e2c2210452089c66b435399c208747614325897a26a20f4d27d03d21a6434e8e7e83d338a434a8e26834f047c5fb811881cf016406280e70ece1d720c4c70108b9038e7338e3b1c260d3c6fd40759d1a39f434b8e8a80470f6c079924a802b141c19d8508800b07a485f8075000a005445a81e90aaa23dc45b873b117e19fc011918522e212e445d88ab064a) (ReplayFast.packedGroup 6 0x305480185370a5a149c88d83db2456049c57f80d50361129e61784a68ae70894642422f8ffe08c41178c94803b00742b94bf7991e32643928c9697cf151c0a9916d219909fe16782d704fe19ba5f2c54702a64b248664bcd8dc21c94946871886ef0c6c1ec837720ba4404766874c96cf077c0ec874c963b077c8a74b0f8d2a3dea37cc6f922ed241e3b88906927f1b848c1493d897e42ca288c93f1279094610f85108307093c0c1421384a2084a475c047161d033614a80cc8833106492c4145897605122c8c8eb163900562c8801496830bec5b345bd847a16f2543c5df150d07261c381c88fbb044c082841901ae034449646ff83ba1bfa2d5d13b0fb9141e2d585068baf15242eb4159a15a0562451c22b1145229e5a088a68fcb08ac3f2418f85ea063a047c55b011d2f1e0138e66974308441af4b9d82be436a3fdc8590ff621821a4c3c906912e3660d8b8d039502ee0b380bb004d215e28589848dfb13f471146e98dd21bf22c5c4f10b1a1f8a0c6c0271d15051620f858b10ad023e1bd815f028a023c0c6479da176126a2a0c02b0f39125e2a084969733087c65f48578872215a5cbc6fb02be0e1c1b24b7d8b1a2df218ecbf5063a033a057c0af20c5217e571836d14c102060cc808090b705c464442ef80ee0bba3ffcc891c4e08dc6ea478182ca1ffc42f91b68ac3198416f926d0f02158442d493f879e24fa5c7d2ff192d2e360b383e297171c1c13643c782a60f1a24bc58b092d2e1e07092bc970b3224711844d1c4d2e0e37a918b21b1236646c83a68707057c1c14b7d8b1e2b2a5bdc593231e16b25a3c58d21552cbe0138c968fdf00b411b844f172e1fba4a2cb4712892cb62fe82cd0ced0c9619289aa964f194416185fd11192c6606d86749237246c58c4b21814e2a5a58ecb21164e2cb425d8b2e962707740dd8d2b16260f8a4a2cfb119ce11347d448eb963a25120d1c1610345106e0cd90e88833106420d88ea850f0f641434b75816a44d241bc61d22050a6e7628f2b053635823d2d3031a390ba62f48699055e1e9441b82e8856b0ad46b64b738c2e4ba2211c5c10b862f94108433988460ce25b8c28f05110fce32284c10c150bae17583f29097113494d884a96d7017c80d4201800208025b4c0550fad2d9e2fb82f5181607da344d25f0d112d9619d871496c317dc38a468fa27e497a344cc070d1d194e307868d0d121a1c32991a320c12d6e7938f9b053a3af25abc30501b60c2a5a7cecf053a3cd25a3cb471f56113c6724b478892112c6744b3986fa1c5259bcca519d60a746614b2996523b2c652823f1d792ca65948233046a33a2594cf99046e3372288c6090bca1894928929281ff03fc2884b239b5e343415a8d98963f0ad46b047458b86114207fc0ff043e08ac65240a381461d1207fcecb19d2087478340f9a3e22ef405c80f900ca01a4257900301fd03f67d98ec9056a359207cc0fd01f212bc29b9002802b152c00a4b1b8c1e425a007c017001e027a589c27d23252c3e60481f7071a47d257fc59b239124b68c98c1a88d324b413740cf90ca0d92065c0cb0006033a0aec4692161027604e80a10aba0572569c6450e652ace3a192c6904f411c41342138c2a1c441094aab85523ee20c1c061007a044c0c148758552396a219c447086516f622685bc8e370eac43a460b8c161c6c18a479d82e204ca323c64705461e7254fc655153b0af48fe40cd8152033254bc02d16be1fba549c4630ee12696608807a8b7b00bc2f18b8d24722dc20c1c183013a117c23585bc864b0c944d24a878d2a2d9a3a9c7c50ea62e3251cc5fd05922d8a063c0a7018d28c601a848d23ce033a3b2c035055e124c3b287f893f3183c12f915e937726ec2658c388afb15b42be4185830a06c2063c449018d13be08b84ee818f12342f180c693772694266899a937317ec8d742138e0a084a0f2c5e503c926a68918abc93231e5482940df851e037a4bccfe51f7925766058b82928b2c7c59184c91651250e26489a2878f06641e346598ca21964848828c92832e749009104927f0f244ad493d92ba0f544c8493b8cbe28ca49cc93914720f245184939879e0f5457f48a9833244ca3edc7db162102060408867115124de0138e5a854f0a9c6ed49319ab63af414d8f2691c7396c4718dda86130a3c184492f9ab63af415a8f9a925b00f404d492b8cc2199c596492984463a6a493c67f15a1245e1478916924b171497349238cc2199c4fc491d8cc2199c589491b961e107c58949179a6248a49069044922719fc55c43b5a03e0ed22b1c66f168d102626185490dea19fc21c856285ef0bdc39c840892230bdc5c3490b86362082189d14b06251c2600280f30e1215ca483d1e305ad0ed690483b4920b163c65143d787ae3d1a208c03908211ee637587b8899f00bc26743398d360ce23f7c02d0fdd1fe624987f88ce300bc338424380ce090a426c049202d07be93381ee8a130394284453398ae2132093d22b024d03a62238c9080b3016407440b78a6602da481c3d521810826104835e8e67127c39948ff864242e2255c4ab0a7523ee23e88fa9163106420d88b0878f0f1c3c048f782d2081c1b246ed81da442a0a3c3930aba1bb40a38551030e2fe447b48fb8976468247cc07706de3232135c70704d522b61e688ac91ef4a0438c48f586de)) (q (ReplayFast.packedGroup 6 0x148c2ac902f096e16c45968bf7005e142453a41d58dc20df418d833f034229bc538859d05b20fe40ea87990ade15ec39281b70a361c54479873f0a46156436486d3096e080c73c41d586fa0c6c19f8a710b3a41041b2902f228a23cc367873e83a70fc4880904120b90746538853f0b0a008c53790e103a2074c0ea81d7119a0df418d8e311bde375c7028e3307ea410470d4039804629bc1e78a710a7e16142d1881321ba1cbc37886f30a3243d40ca81970342205c3f38815218618b491090e120ee40e427f812d00721c9c0d881b50ade092c0e881d7119a235c18d841f0916055c1db8dd71c6e235446e84e1238d092e32285e9082614fc84785091012014c41f86850d2e1a540ab845523d1063e0af837b028215742b1911c827f0f3413940ad86de0eec1fb409d86de1f22011ca710a7e161404e8023015a04fc3068a7d06ee092c3168567138504fe0118c51027d055e29f858516ed04fe01180ad14e214fc2c289bf23da433440a862d06ee29b2056d2db004702b453586f5027e204c86e896f219e454c39683c3004629d433f8a7b0e7232ca011c023140104fe8008a70815b04fc0568a6b14e214fc2c286f502ae22dc54183d306c212f45484157813a29c429f858502ae168440990dd22aa2a0c53e830109c20dfa0abc09d14e2161427884b9116e237c4708a8b15062a548aa843d10ce055c503818f24ad055e37a815686ff29c446988d114fa2a0492b8a05256e270445390bc815b25c40568a6a82af055c0cc91970e6902b60568a70827f29ac09f86f514e214fc2c28a8906c2132c53f413f8dea0274538853f0b0a45541e9886d06c2441c26584c512ea2a34538858509f62a1486689c5027e22f204ec96f14e2161404e839507020dfc87c8a710b0a29b48f68a0086ff29c4893837f05b2290440c865f14e50e565388585013a167c40990dd072a29ac8678a00872b29ac010872325a2072a04ec44714f602741ca87390b8e02844a5897319350e5645b8a7a813b29ec1ca809d12ee2dbc62780c100e2125c4ba409d888e16640a08b6f189e0e2c5fd8bf9007a171c04e460da3da29c22dfcc0b2052059c630916a8b170e1c2ae815f0282142c88e8a770ac61b8487f4563868a2f8447943a78a1629da02dc54309e20dac1eb8b8318423ff45e9805b0c1a04bc09881970e924b4a057c3cf0b1a13c40cc890322b20eec31b83b10f8202bc1d344a1829a12840d8438d85b20e341e0451d89da0a4c1568f4e894b48cc2528ef305423aaa252c29905663d3a242c1dd241111ee681821d1e2510ee7bf8f8b1fde1a9c7f543dd87b63ddc7c086971f050f6e1ed86a10d363e1a1edcb0f1ef10f065b6869f0d4a3fb21c6c69d0d4e3f9a1b6c22b1a510c4663d8d3d046e35f217ac2f51a160adc6ce42f585660ac4687427f84fe0acc1588d2284ff344c15b8de483fb07f415282b31c5107f66ea82ad1bc907ee15b8f888387346468e82a51a25069e70e823d191905a605c91f10dbe1602040d30324e61e92002c87d0009007619988f6800b007417a838d000a30c406d8709164a0f6c04091c30afa40a41ee8c0b12ba43c407590150a4e14dc29c828102d2482c3dc866e82d3046438488a524ea069c88687190d1a20da040c5c903b217542b140058a1605a41c6801d05ea101c1f58311000a0f0c59290bf07da27546058ad516fa2b6409d812d01b61274040890701b612740408543068e2b3432f88030dc61b940e188670c5a059456241c38e5e1cc448088fd158a1464379867d0992107c3fe85bf0c421a743df83731ead020650b85590a861bec0a98ab103322b3432f8081100607ec433886b10da18b4861858b109242a42808bd508f612140e18bcd01c22f7c49341fb8e6221145684169803a09d42ca831105ea0e348938399000a101c1e18b25025a42fc14783ed13aa1bb443388690c5a430c3bb87bb02d22b3450b8ad915aa13c42a1816517aa0f0455181530cbe1474527836d25be05ec0fe81fb04561aa421d416981b6482c0f6827e800b007417a838d080e2c9409680db093a0c44605850b027616241e188950a8e1de450c8a11094a49a440990dd0e6219ec0b48005142522564eb89cf13a61294265919923e6204c86e873113a22734422c67b00091de62a39161219a054c0bb881300e204045c381188d5312fc49e867f108a1aa2376d15315450016376800509aa2252188d2a300390bde4dd899d128626aa00ed0bf003a0c4487c895682d328443bc8a14803b261c2c4850b130a14fc1c68911219a20543168b67003a47b44be401d8622318487c838d07b2068417b90db240e440400e816892230c445bc894c82d305a484492f4862342fc188488391062a3c0b24311862225ea43ec38d122109fe7f1827e8623261c454887d25de0e34488894d127e151c37a858912fa0f4c1b08311131124fe06c8c0090fb21f42a3893e90fb252443d887d21c9022604490d0927f2d4492345cf8b9e24fc8cc48a98a16438c4c242339dfe32fc1198e9a8c6f22a45f1427f988218dc13f4b5196a2255a37cc5590df11ffe10d8cb0885b161c2c28aca8113050c2168089203108be3ff822f190608f46f14443896212cc2219096920f01344834c119b8208946e54929982e304477d8928982f30446588219197d304666d8efb1d71300e2a185029803) (ReplayFast.packedGroup 6 0xa3c5ff40f9851e03e241bc83700451a26344802291ab0a3c47543b5876a008a469c90b00451bfe37f80228c37186c01146f78dee008a468c8e900451ffe3ff802282ff0a3c0bf488d851e223212ec28f04b92336147899891930a3c60645d38ba6008a286c28f0a191ed614787b4884b109401148bd851e4b6245bc28f20e122c61478b62915f482c01148a7851e29e2452d2a30045220e14791d083df07bc0114841851e47c241ac28f242120868b8802290230a3c41a47e1851e31ba13ac27500451f0660a802281a7034c0114323851e0c8a3cec28f17c11df61478c0885c70a3c1714773851e49ba3a4c28f23491c6e14790348dbf0a3c5de4677851e210233ac28f210519ae14790308aa340b40114509851e40ea243c28f10210f5e8198022878f0a3c36f42cd859a008a164c2c9004507ce0f9802285830b0401142c7858e008a162c2c50045037606e802285870b0c01142bb8576008a15fc2bf00450af615e802285030a0401140d581aa008a0f6c1ed004507de14781f686070a3c1814305851e0c12183c28f060d0a16147828485f319ac01142f385f2008a178c2f300450bb6147867485af0a3c33b428b851e0a2a167c2d7004507d60fa802284fb0b3c0114191851e0642125c2f1004506fe13e80228333208401140db922e1f8401140af8aa22b640cc8abf13ae26240578555230a036c1ca8a1881b7136425c80c101b6045401185090e9228fc51e8bdd0b1e46dc23e879c815f15548c284d92336164c2cb83cf1816142c21880af036e036c58c80d1022a008c96783bf017a2eb438d8e52815f2df40a983cf032606840df90090efa145486187e304960eec0578e550e56121c565424b961611f4584419995b215440cc81df83be07640a083930679016e0a9854306d644c41eb88ad00b61dcc125419991060bb2057c58d07760f240cc9105214a0f1c3be836f0f82430c46c80ae8a1307640ee8509112522563a483948aa342fc56c424b844605f20a1c3cd2489020e5b7839301050226894855102860224125488396de050439f859321de4b8c8da857f007a02da0d2c1a5004921f63fe871890db0c6c19f486b9a320ab4691486599de333414f8c7a90930a8478c48278f2a209a422cfb31d920aa47b041fd83fa396c6ed82a91c3d0d9e32a85da86c31bec3dc836681b303641b045bf81b216fa41fc0d92549022606c8088890b036424240f781b203da18ec0d9063920de06c8b12819f0364067481b81b22bfa401c0d912590ed606c83b48dff036437f461b81b2186a37bc0d90ded1ffe06c88c88ffb036488b442581b21092076c0d901d9020e06c8082816f036405b412781b2049a0f7c0d903dd1fc606c91648f93036462a40d381b2034a3dcc0d910c91e9606c906e839b03640e640ef81b203ba0ddc0d903751d2606c91948e6b0364881413781b204da0a7c0d9029d13d606c84f48e5b036480c472381b2407a390c0d92041176e06c85da804b036401247098fda18b4441438b8992198c7f040f5871603645b780f501051bb624192ce839f22d40e7459f846e376207ec0fd0b3e0acc15b8d348d231a447658aab1ec51a4634882a505663e02348ceeb055a3ad2342c293193d0a2604b921d051119f615982b71a5d19b6552865f15c518960028623004518362238640869f39b41a78e3e8bff03648c98ffe86a71fc455a423384660d4c11387fe8b4300142e38022856b0ad47688d3d056e3bca15ac5a1056a3f022d0c2b30b4116d62da827e8b8f39846f482991c3116d65dc80808b430ac46c0459f9dca0ac46bc427f84fe238a2c5ce57056e347a262c66115490c9619288af0b1613144d1458b915e26822b3c0271cf1148637d83e28a3b0e54083811516f514262ea85c9200912760ee81d9093a48a401142d185a2224c01144f1980e008a276c0db0045125e2e0926488ab03640ee91fe84e32c940114011a10209c400881f687a70ef485743a7898e46fa1cac19b23550e062248cf286ff0acc75c42d38d220b4c01143778a3a13b479082a11f110c9e193834085ab2bf457b841f15f1025e16a809700450d9650583cf154d0d862ad8093187909ce37588b50689092e2ff81b08407206c8e941d589c24afa0c7d0b11d2e0d1201cc8050931008e1d3818f004629bc538853f0b0a168c40990dd21b200e41ef8a6a807300e4500418f8072008c5378a710a7e16142d18813102a43748618a6d22aa063c977858b1405063e536818f14e2008c537859d0776074639f8e60831f063c5208a710b0a008c53780ad137d063e349802314de0f24538853f0b0a168c40990dd0e5e1bcc40f87d3102a430c10b863b077643fc1fc8e590dca1894407866c807329c42c291ed14da00e4538853f0b0a4384535403980721b840118a6f079e29c429f85850b46204c86e872f0dde068483b867b244203841d181bd06fa063c18d8341067e074c0ea81d1075a47c410185590a4240bc2d881af023225ba101c37d06360cfc538859d11e61c5c45a82710c761cfa0e8ca71004629bc83b867b0a7e16142d188132442038445883cf21ba1cbc37780390dc20df418d8341102a18b409685010bda0cfc5b3818f03a21bc487a8195034206f43cc856f0af61c840db820311e622d42da8c088407104c0118a6f14e214fc2c285a31026488407090770cf6))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c18343a7800a03e40e18295810219444d180048103020400283a708060a7c14a8e1e8807020407c8d1901f200141d382931a390e9e07c8d170102001470182ab1c11020600280810bfa273c17e82ec810303e4040434d85360a7c19243458baa0b5a192c29b1a960a646994307867e0ea48404301800a0e240fb41cb88e6141421084410399063e45082a50d0a328207cc00505da1ce459d85a116aa120a013c005004e03e425a862281f303e4180800505da009c002827f01f242fc17d8301004e100c0028111022a041c54e85c30b96063c320870d016a232406b81a1106a06841e3884103ba2ecc00f8bf1064241e20c7c005016a0f1c42084431192035c0d0818f1766007a0c7c43708e6164429440f981f20d34013800503960bf40c741cb81f2009c00284cd060d063e165862281f30c942cc83a7069a009c2018405000a077442080b5153e23241e381a1003e11140e587c901f223640c783450da61c1c6294445800a0d3405a832510822a7c1d384450da6310c2b4907c899b1b2431143258e7212d41d38027000a13ac1928528896b0d3436482ca874f1cf41a680270b26001416588eb0c4902060408004871726846ad434d871600141a682ec87170014013827e86e73b546b782b11f450d36013800505ef1b2413f42358cfa22ac11a823f18e62ca415b8cac804f1ce401342059f360a8c6ad40279df20e2c120825704b2085c17b8403080a00141f680271c962f1c5978dfb1cfe0d3402a860906e6181c102438b85ee100c2028005060e142407a90bf168227444e7860117024bec284830705b2044408a8473096a0e2c2668a510cc23c9419783af180a295452b83a714b113362668ac700ee2cba266c4cd0cc23c9419783af180a2aa2266c4cd00ee324a1c5c50908e624ac56c8f25065e0ebc6028a5b160a0e2c58344b593ae248c25a89f713ea26f41c5c621071512d621689cd099a20644158fd485ef100c00282f705f625b417181b1065e1a3a17bcbcb080600148e3828503622104197868f0ee61b7c45c82f70b160a1436f88410ee60bdc45c8e78850b164c8d5925f033e0a1217bc4b9064a12d417b49d18bfa273e4e181f6938b383c72b82991bc117465b5809880230a2c2e185d10021270e0258047036121be1a6886e8a5b3b8c1598fe08a53378473c82b31cad01be296852909f201ba4e0cc9f054232b2497c5fd009607da33ec67d125d26fe74f8d4705623c9a4ddcf4d1f7e0a6477848eb9192068447549ab9afe3efc1588ef0875721041d58882934717f416b467d8cfa35741588ec09343351c14c8d2e91072104441909105092666328861a85eb0bd4591498993120a8414c8ed493133a8c1598f3892ef00f4022818683f73da40fd8d588b8f1b242e346d18da21b0c16740b38a8e02cc95d49759cc23a2c1598de892e71b8483d497186de1e4a475c1b5036e01143f048e78ca219ca46ac7fb236d231e2c391da8a8b151447343619fe60d8243ecb1d10f9073e19a81ce8c6718cc46348d3805e23aa439c4bb10e520de46a80048c9f00145ac403b807647921b3c1dd06cd0a1e14380048c372dc400245d7a45209f2251c1d9008e0b344dc80df0a0a153424182ed0946110429785950bfa0b5c32784f30c9a1cb42c0437b86f6186a07cc0f90009159600288368ac30de446944dd877e15821dad22b0769130e26185d681770f7c05d4415a38a42c48e682ce80b7150c2b2836b09ba10540eb805a885f17f42fb86d48513471485891cd085e170c14445659ffa15945c1496f879e255a167cd31059d25762e481d903ba175416b86229287250c13e45178ade145a449c5c903b2175416b889291432284650494b973e252c14982a1183d252e6098297187d252610f8cb892871b2404b406f80de009249fca550776297a496cb5b125a3a7c1598f28925b0a641508ec0924f249c5e48bd9055a2f3a493c927054a0acc60f4927987e0aa4609445580ba1152222c8410e36111248bc9171ef124960a4813b00490a9e4928927054e3282493c2a9055a3292492ccd9195a0a94675491785663aca153c2b319a1070e48b81c305560a9a48bc1c31c3e0ac46ea49118276052422a490b9cc6372427e8e6a920f3214644821919050ede3d283b686cf183c1b348f5877e23d23fbc31b25591dfe72b8d1f05623782287c10110261dfc3fb8c710a1e4602299c1f90a65231e1c288c684a33b641288fce9207111c04f49019dc2113465742519e1e09446b948fd96be3fda1a7c34f1c31212601f8b3d24e9206e82d85fb05ad053e27682f30245052e0a584f3029e200c034881a8a4314e42908ffe8d5b13b44b145a78b4e1ab47b582931e711ab615688488b4f3e8c79582971eb90f762fe88b687831ab479885a682c723fc0b183e2871b0f741c686a3078123ae2f1844d11451ffe075889e8dff42dc7ee46e9825a09c21b1c6fb06fa0d8c18d83ad0dd21ffc37f48b5916a1bac19f436386360d8c88081bf0f71050e43487bb028522462ce80ae83930f9c0e4428f851e2242474c28f2615004614780108ac70a3c2b148e3851e24920e7c28f039d05a61478168890b0a3c91a4023890a008a470c9070045237e9188022800b001401140bb851e02ea46ec28f16e5108e14784228ad30a3c2b44287851e0a1a46cc28f16e9214e147885291af) (q (ReplayFast.packedGroup 6 0x2040fe91c701ca101c30d85c311ae01e409086df07520f641a08677171501e62218005088a23240138443088a00840d58081000a07f40728079238e042402380b5080e186c2e1865501ea44ec1d4845106821ce438389d701e20ab479240e5800a100407285c3051e44ec194913e80f3001416e81fd016a186c2e1865511ae07a4549824709563a1c7398c971e4a37ec18a802f00f112ae15686991cb906ae22181af088a02d4002899907da06ac0c843ed976e0ab45d64021888a110c0138005081611142218027000a008420080e506520cd42e18c69051d008659d80050f3a02d41f684070c36170c32a88d703d2091425a82ad1cfe37ec01084ab0f22364225ac005016a101c30d85c311ae09143ce8b3b0caa07a41f68e591be6008425587911b1912ae082805d0b651116013800501024b3a155c44509560aac14f8e0289574be470f4445a5ee3462221c005004e0204157c2af1cb638a41558d22855f0abc15b886a855f387c1578d1c87d7066c0d083ea88172cec0fe44098b3212aa202c7e51959028e3338aca8117156404580a2869b0d34350869b1de10d3677286951dcd0b56814819b1006068c3f8889f036d0a6e07b880284fb17a424986691076032a03cc05500f1098613082af05563f02130cd81055a35b20a7c65f0d5103c672a8e5d191e396470f85bd1b19038e23e867f097e2154835406b8b26165c2768275036e15e42bf806b00da270c2c9827509da0e540db857900d615f424e872d01e2053c071811900d2019c0328593205602dc2cb859d0aaa43141f380af0a761bec380870304da0f141f889b514be298c2048a5281c713b4035849d0b2606dc396814f0b2e09d42bc857f00da038c2be80f104e240ac470839509e202dc2ce85b1002a0cbc19a83e7015e1a341b083f1006e244c7318f3b1f4a0b547ca414f89c6053c02e855081c74b742c984f104ea0a342e585c30b2e13b40db85790afe01ac03682c32056038c457864081c7164c13a859709da06dc2bc857f00d601b434482c30b3a07a4057406d84fa1964167406b89da0bcc605806b0b9207640ee85d50cde025a035c4ed00da164c0db872d01c613b42be80f105e60e542c9827504e20cd412581b70af240ac4148fe3022e043c3b3868d0b3a02bc1f3859700d5038e276857d01e20bcc346859d015e0e542c9827507ce09c419a824b036e15e4278902b0b2e025c14688290b86172c08b810f04c201ae2aa837d00d600dc1a68a4d053501b62c982f3049613b4278827504e201b416482bb067607d41978829022e043c2c981b70afe15f439680f10d1a196c4148579072a43141f385970b521ff48e7806b019e176c01b860501c63e5c7d18d611e56338c6d48f01044e191a071c03707ce213c071406d8b2640ac27682f3049613c413a806d0b82170c2e2828d012e443c2fc9081218a20a42d488f280db43140368117230d067624f8ac880db164c815827509e213b41ca81b7033a092c179806d0afa1cb4078859d07ce02bc34684051cd229349138e42880b0d241b2406d8e0e19042e585cd07ce13d4840406b80da01ac5eb903e85373b5c7e68d7119ea2c846d840f981f20a6a1c3c1d903ba0b421a6c387069902de2c98393028243545b792e3187615fc4bb80b68807211448b82ad054a3b921ffc92511fd0fde02088f08517170c14543a786fa21e21cbcb3713820acc14c8cca81fb1b4c36480fc86e33f047de8faf1e160dc4677438b9f420adc6af4387870e3c3410e8cf2870f08dc4a44373846e087c65e434d9da63a541158ca686032d3c4dd42a39a8235ac5698d68850f0dcc14382b7056634ca143cb1f1d890a06143893084e73bbc74d822b1961072674c8eeb045632b20dcc1c90371081601388a68393072415182b71e4d07266a382a1040906e67948d5d053e3e6a0afc44d10661d645b440e5808e0c0206ac29f1c31023e1a6894d011e03541c5895881ab0fb41e7880b032a065c454850b130a400483b88132442263428589852002205c3f388150c5a14fc43186f30de2146437783930aba1fec2c480d501ca262c1cb88bf0a890396070867b110a22048bc91110dc2263c39384ff0d020394332924281ab167439f80d511522a9206ac7fb0b12197c463872710261b8486e872f072643ea047c3870aba25bc3fd815f0282142c88e8985011e0efc5a38562811f05041bd850b130a400440a862d070e25bc3fd80d507ae023c0f986e121fe264c2e7899481ab05041bd896f0a162614800881321ba1cc433d815f223a15741c386fb04e631841f680fb253e1fec0e4831f25561624030872d004a03540dc81b30ad615b430c85db0502227c32d80e10cba488439583bb12b507260a081c906f715741c386fb04e6057c88e929f06361fdc5cb82450082214c030837a869b0d34977894f07170f34923853f10ad0d361ef86fb068e162444092ef12a221dc1dd83c907ee142c1be90b50ff61f2c4c286e30dca4acc29f900110c6204c40b85190de643743f387310c8a1a64404882513ae1ef441788390a0e0dd42f0895305b61514334432584b20c1216ac39f05a90c1e11d87c2852b0354012428787160a7c4df40f9869a3a8c1588324810302043288005052a03e418388e305ae17e41434307874e009c20580f98102001440883a701f20ffc421868e850f) (ReplayFast.packedGroup 6 0x5e400a802480370014814890d15b62b8c62d8271025a24940bc801582a243c2009c0050a8e142c21685a3103e1f4c40b877706d2004447a890d01de0ffc1e181b110c604b49094011981640a4276827105e609d4421813b093a145c0df8024801b142c002800d0466020c5218011143a2ba44ed8ae70b1a054c0098c0b219a205440b87ed0c5a430c3bb801515c21564571801b099612f45528ae50c72134c8e08c2b2162062a00dc0050106276c2a3858d15c6290c00d81770a0201c411c823f083a0754552866d0781006e002858d025a06c413880c103d200e200ac0050106276c2c690cd102a1fb4521807717ca04b40d88271018207a4571841f098e1262009c00515d200145738c0b0b1a129c5f3812d00e201dc0d8827115c203042ac8ae32382199c5a18ae48023003411980831486004c0388011144a288c4d7858d0a8e4aec1b780771ca2205440b8ba91756390450f862d0eee0efc2768a210362346c096850302f214043708151083a123482781891c8d004600889c70b1a0dbc72083bf09da06c409684a71545004657a89e10b120dbc25380111c81004e00682330106290c009801515ea27842c4836f17cd00661b7916e802b290c0418233001a004c4e380050b1a00340418a4306de054c2a18c8d1c8205f41df87750eee13b431688170362346c95d812d0a022bc472882ef091a2bb4723808710921cfa009ca25135e16241b78e4102ea00461df86e8801b020c5218593233600340388011002600148c3811702260fc420d91aa802700148cd8ae113b61524573873b000a2b8c20f8aa50cda1884264870908ad004633c854b002a138c08b811301b500368cd8083001a12840028a4315c2276c03b8ae301d22b9a006c0130032164c00881b1036a09c40d0800d11ae17143008326801b0044009800d0b2616aa008c013002e466c2c98597025a128400d91ab24be1e6c2bf806b05f6004414088cd0cf901ae002806a80230cec49780110371006e8cd8a430026128409684ed05b60bec00d8483230e138c08a84c51eb50bee8cd808314860dbc4ef89e10f02277200dc4ed002e164c2cb801b05f6147c0c8892c80370b6c1d140138106466c009801b18161cb200dd19b0106004c2c991ab0a9a06d2009c0051486006c009890d113a243c04f88f88467020c52190290466076c009889d18762c742858b7d025a1b8448a8c030c5a205495d89192336431428e809f0e0e0f12119c2330fba201c2c1840f01060e54096855f0b6601c44e38175154516ce521836f138d157e0028a98846b0e545514233800a103c8148a430abe0e542d9811b0232171c11a820d0e7e08ca182c005060908d617986d10d9608d22e3c5b3183614e4293840f0abe04644e182d5039e0aea2d9c40f0b3340a4010455fa05215360688924881f290c0d8827101ae03443ee8803167e041c1e2877d082d0eae002904d006d0e8e7aa83f116a6303c1d5888b13a216ca1c4c3cf07460fea1bbd23b150d0d1606884150b2a064209ec54d02790bee17d8b1885fb17241a242fb9676171a14fc00507c102062b78bf2804303ac4924005853e0bf417d8081004200141bb81b1056a012c19d81cc86ef0bf414f82fb00420204002883712e90bf60408021000a103c17e81fb06ee0e244b64519912e0bf214fc021000a0a7c28c437f8b86407217ec2fd06fe21d4768437f86fe157a17ecf6906fe3e2214fc5cd05fa008414f85988b9b4abc17ec2fd004220da2bac99d248e262a17ec021000a0bf402380810fc2063217ec57500420a7e73080051a4e0adc14f8e8b05fa38622cfc86518f649fc15b8d0687170e2c7ce42fd8bfa49fc32882fd0b3d16f628b925e8aeb0e242cc4287928e0b8c143428f8aea13d2013c027051d16ce2d982a105263d6a1bfc2ad06fd16ce78a82ad1e5116c642e8dca8b530f0c1d780368b43179410f907e840318243c48743040245fa0a2ca5f14c229940a28a62893f35dc14f8f42853305fc44b82990d8a3d2c227844919f109567498f091e0a35043228254815702dc4eb4001a1161e8c3b180a7093e031400080aa8b3f223415d45998042103a2b6c77d0581158e59582e7000e2acc3d645459b8a216c70e42999dd23edc14c8f4887ff034481483ff107d14ce252866b05691466040897489ff397c74482ad1c5907360fb833516c104f60e6813d002e30d2041c1df010513d62b885790342220a275c50904fd133636782b4897f2abc55d89d31542308c56a44b59c92167c64644ab82220c0a19cc33921151116053840688871a947174407806623f218fc37d0e6a0c7c19f4325864a0b2207cc81101f110062e485d50cde0e1a0fdc26103f50f6612c9300870340dc64942518a660942077cc0b01dd0c561de892085bb0b746498fc5089a3f2a16ec2dd19e2113c7e342dd88960e02122c1dd112507a6333885e835726d44fe8a67256e294a07ac25b10a501e66fd82ad1bd9009e2e188d68043009c03c802117462e942218445016a0014072c1af032101e62228443004e01e407a80e5080d03d639c8005088601e422280b50c36170c46b80270042100470e8b3b1c5203d41228ded11920ea41ec87e9098903d62228443004e00842008e1d167638a46e2800510b6313c4914079804e110c222840b000900860108443088a02d401380050356))) (q (q (ReplayFast.packedGroup 6 0xa460028a26850300145064275800a0fa2138c0050f31035606a8d26839300141df831481ff22ac07f81c905660dca0e4c0ff1156072415b836d18e508d637d831b06fa1ee4467420b8d82225a101c63b072221f20f4cb3b0385079637090850035034e01287a501a606fc05f41d190e6447c34a88c4807300e406cc473003500de0138483259e00140138141008e1df428481d9060612ac08a810701b2402c16a801b006e0f8416e418f9d0a39f42248e7482f3475400d417798da0b3a0acc1ed04dd030e4bc86c7128902ae2fe866e81370bb41df80c280af4adc552401b803605e402b80ab016e026c2c988290aaa16bc0978821129901ce37d831b06fa22d40bb401b80ae155404d81a12356164c0398179003607940ac86fb06360df445a81d105b2063c200817683a300140ac86fb00ae155404d831b06fa22d40398593105206848d5817911de05dc1df88e91c3d05de0d081b502760114278837d06361bec0d080dd06c6033c105872082b3056403980570aaa006c0f2898a82b301cc02b85550036079404d8bef0342164c0da812d02ee05e200dc09b0342015c2c981b502762fbc2aa85af025a46ac0228073105205e41ef801b02b205de86c8869130a1ddc2a1921682b305e44878aa5025e13c414d84e8825f19841df80771cb5015e04d8bef025e2b140bc81591026437402b90d91535015e0028ac5025e026c5f78159102643740bc80730e7e39841df837d00ae39420acd001257627ca02bc00501360f7c1a98bef02f2015c40a89cd158618b40dc836f149101ce04d807302f104be04d812f02f101ce39d80728137026c0ac8593105215540bb81d103ca267c2aa81d103ca257c0bc89931282266a0f2c59d02f248640578ac1141e19fc1e78153076213740c984ed2355074605b8179015627944f883bb120a2b0426c895282ef026c0ac85931052260400dc39500360454200415982f205641dd8aa882b300140e8809b955205e41e4873b158a026c16c83bb0f9502b600283e2813700140bc809b25de2de41c983e507e1026e0bc873b158a026c2858693015a487c0ac89e51c3e22b41df8add06fa0fc470e83c306de218c52a86f30c7607b471381e51ba905660bc873b158a0f2490f90ea815b05e458189351266179c4f9409b82f21cec2858ac501362c0c49a89330b12179c8f689f325de28ea04dc73b158a14fc0568b6f013605644b48179132625341e4817682b312745b7873b158a056455489cd02f20f2429f817786de080a0acc00502f21cec5628a55127e26dc2dc90c913fe16fc521409b815a06c40a48b6f0a1605e410b863b072244e40ac81ed059e250c04d82f90d8e4a1c2a8415982f20fc41e1873b158a1a4c20a8177158a09c40bc40ad82f21cec562850b0d2602b410b863b07220fc41e1815903d20344144823504e32354580423582f20fc41e1817782f20ee429f85852002494c7208e551cb2204c40b862b21ba1ddc41890110e5e1efc378837507a62354208884b02ed07a6562853f02f2264c1df85b9202615d405d895e82b30e440f684ed08d215740a08158815b05e439d8ac50b0a07a42768969132602b404741e982f20b6c52441b98a8616342b040ab8e7602aa0bcc005156904c600280f303722e32097cac5025e14fc800881321ba4bbc86c8233143e0f3c0418574825f06848688083130901ce562850b03d208cc4e68ac3000a4aec40b8777102a18b440990dd0b12151c1be831b07be1a4c03986e106820d4c09690110a0205dc0bc836f149218ec2b083bf11aa212c72c4073800a4aec40a90c30c5a204c86e85890a8e1ca442886ff0e4e0efc0978131082617a42b0835310c6404439886f30de21914507880b032e29241b7916f11da01ca119c14106f507a656281e915361bd41e6891f139907a6041850b130a400440990dd21b2262a0dcc0f309b63cfc29b8c0b110e10642bd928883330e440cc4143a1b20dac0aa814281bb037414a418f85be267a0c5c005061106261df920282eb38b437e8dc480271b043618012824f3d84668844b1ebd03a6672849318e9036e01e8041059d01de36382ec80730a44753844f031e251200ac7350e29000e2f29069105a20bc8238787166a000c8bf40139f5e33bc2258fb68023001452283bb148d00360028a430106003400889c70a160da40098aa30b12433440f87d3002a23d454c40158dd206a2009c3692336431439d9187184e1c3c55284d900262bcc57586211ce2107c5774013800a466c0098ae105c20f3c33f85568027054c2614011800a020c00989af13be003444e80ef0786142c4f089db06d2290c0088aa505c2197c1fd87cd0fa21c2488389dd2002466c4f14011800a020c0068013135e227407783c30a1627844ed8369007214fc8768203077e00444ec4013801a290c009801500734b7455140158a162a9400a8a23144a466c8628a1f184e288438786212129006e44a9186802b00e400a801a8073246428e8400803748fc5514015827620fc11a4013801a290c2a3850b06d2004c5528015085a168c40f87d3000a2a6417088f507fa0fec13883bb078603bc0938908802b00145528369143a4aec170881f0fa62e541fd401394120da42a3850b085a168c40b8777002a207c3e988152186004c47a801a802b302c81484ed04e20bcc096813b093a) (ReplayFast.packedGroup 6 0x35c06884ed098a2ebc5d686c90d9e24dc0c880bd0e8a2a72099c15b00b504be0a08187006e25b419485170fa9041620182a901bf112c76340c38cbe0ec2051ce571caa112472c40138026030a03fc1b1138602d414781b501be1654858814b0732028c0ab81051ce601fc27f84fd02660ea419483f1030e04bc1f1413382ae42c41a0825d02a901fe64b90b11ce600bc72d8157066e0cc40c3812f1c9638ec09983f504721dbc1f183b10eae107c03f41058146055c85882ad1caa323c0178105066e0cc43008187025e390471989cf124604cc092922f0eda006c18b844d1be6091c72c4105a16204120abcdcd055a371a0aac1051ce6325c73f8e3b0742144c5f54105855a0412051ce1f1c52028c19b872509fd028e7148c891b8a387c85881870a8a387449180a302ea0cc43008e1b139e1504092922f0eda006c18b8b85048e01e20a5c8c90361050e1568b8e825f3c9415688ca820b230c051410399da3eb42268fba819f32dc781844d1e0d02be082808b01a213b40818067015e033c0d68143169a23240974143878e04be2d3832f066a0d7c28e40cf874a0304067904d0dba2fbc8ee83290e3625b40c383f1042e04bc792854508d20ab43498e5d1be60bac647412f87d20ec41f183a30cce2d0a067c8c9259d02f62398945003502be068808b0206019c06b8353034202bc0da856f04ea0d4c0ec831b04e225b41bc8457019d02be0458353034209d427680d1020606bc05780bd06a60eb496740bd825e02f4138412f81f61602057c52b129625b41d4837911ed02861f68ba28117034406b9029014217fc045883e81432574276408f89c2006a045c19b124a058a039c4d51e7e443429381610afa13b406b883f18960444122405b8346069201ec03d060614246908115022211cc00d805b00e6112c7384073807a0c0c69081151ced016e01e83031a42044464a403d858e348200ec01d12f600f4281836b01160f3486c86f50286432c4568867123e0c341df862d00b6258439d850b015e2614170858d0a8606644aa405b807a140c02d8856807b140c047894d016e261a015c2cf1ff2175a00ec01d0056261a00ec50b130a16345bc894d06fa140c045873b112201cc038801d10f630ec58e8153025a25ca00ec03d0aaa461c2c98b7906fa1bec00e80a1025e385a01ec149007a06c2097c42b18c203ec2e887b90af20c7419981b4803b43141be801d0e0e097c131886d02cd00768628555230e164c1be8c610df60072039c5030e7622448628555230e164c1be8c610df6022c0a5815502ae0076479801d025e01cc06e8353228100760db81b1033e0074492415786fa055437d8707025e31843e088d109e20d4c82a802482ab09ac58e414b8a06431439d8b79129a0df40aa814b03b22c7443f870706de12d20aac3bf09c60c0c70f414b8a061cec1be808b00e60c2c0b340738aaa164c039925e8057022c4ab850301162de428589852002204c080894d06fa4414015815502ae052c4cb82f102cf0d4c1f841578116144428188d513290556015858906fa142c4c2853f0a062de480088150c5a253418d81b90e9a074c1e188d5130500ae5bc894d0a06142c4c290011026040488288150c5a14fc1be8589068e22040aa831b0e9a074c1e1915d257a06540cb802b06de258a015c15322de06a4718802b00a6075c189415582a6140c80088170eee1674045852106de25c48b783891ca206a400d8071047a0db409686390b61052e0f6850b130a400440a862d06fa26540ab85cf03c9022e281835102960efc04588ad10ae0dac0aa83cd21b221a43dd92df03f21ddc16c86f5123e150c90b817d025a01c4111923f12d607b4132414ba192022e045897a81770db4730408b82ce0f7c60d85030a0202ec4be83bb175a3984045873b130d022e0b3859b06da461c1ca85550116102427440bb87be25f4281816718360f7c28083b3029626148008815218614fc2c4859d24e20f0c1dd8e6106da43b480990af25de0da432e86e10176141c63087c10036309c07b91a71caa139c5fb854d8896395a0a5c19b0b2a153c0da81b70162052a1d9c37d17e908261d982090e45152e1c892c48a47054c2a3836f16fd10f621e801a8a4325ac4b285b912a912be2a9801a86870fd41108308850b4614142806b0a462104257432186420d0a142c06b222a0a12255c6d70e920b4a002c005095505160028144897f001425f451f800a246a28ec0050b510c960028324835700140d54511800a1442281c00512fd058e00281628a03001429044e3800a1ed21a4c00506910d96002836489bb00145c644d7800a244a269c00517d913160028b568987001449c44bd800a24ea250c0050fb5126600289a888d3001448e4457800a135a20dc0051a5510660028be881f7001407d4415800a2e42209c005172510460028a6686070014181430b800a0c2a207c00514c110060028a3287ff001458843fd800a2c521fdc00515710fa600289ea87cf001453143e5800a2bea1f1c00513d90f860028b1687a7001453443c1800a27f21dcc00514c90ec600289e8874700144f7437b800a26d21bac00515b50dce0028af886db001439f4353800a0f9a193c005154d0c560028ab68613001452342fb800a2aea17cc00515790bbe0028abe85b700144e5429b800a28da14ac0051469)) (q (ReplayFast.packedGroup 6 0x323c72c844d1ca9033e03186c71cb61aec36982cf01ee007434984e10ee2006c06781030246334463a8ce501d200d42b1412380aa048c7b188d31ebd048e4c892c681fb358c4698d6681ef018c36386d3055d03b608e88bd0955018e031801d024601dc136826902ba02f2031c06300390196032801b1f7a33bc2278fb681cf3ef4677822b1e15019622380bd0d26007417982ff0a123ef47688cef00ca3c2a036c06d003902ae223877112f101b600a82f305fe01b436981150d96138415a801b0a1225e2036c2ff05e6005434980bd0a12018c7de8cef1e163edc768844f00cb179401688a280c70bfc17980bd0a121a4c03b86bd0d92025c07e88ab169213d40318675036206dc2e1804d08a1018e72d82550bbe017c17a844f054600a4451405f996e33b46738ad318fd00563678e6080230b3c2fc802a801b00440d88065007e02040be812d093a04ec0a0800d00ba11547c7872d124a027c2eb81f9036e03ac19d832f0b06017c89c85590e2e0d4c37d83ab0029017e03281b1007e04ec00684550bae053402e90b102823e3c086809f0ab2017c29a870108dd017e03281b1028200fc006805d013e04ec22a85d7067600440be917906d9005617c82810ef20b6a006c01d015601940d8803f093a003439680610342047c0738011002a05dc366833b065e410c1f58198802b06c408f814d001a067c032803f093a1cb40438163051206842bc857101f6020402f806c801b01940d8811f028202ac424806300c205343d78011093a06e4006814b00be0b3c36886b30ca21bdc30e801480bf06c40a58011227206e403281411092017c03080e701020cec19782c303ea1c548e783670c5e008c1a98d27074e0eac7e98f6d1f920ba47e8400d8362004408f80ab00ca0504424806101ce02040bb86cd06760cbc821800d04ea2d340cb40ab823e06c40a0801100ca00fc0be857d015603b41b6871481db11b41bf809f09ca409403184b713f20b3a073c1b102820044032803f093a066c40181c70856003c2938539023e11b4270871901571bac19d802a8133047c00e4069968a17742f785f1086a3f7a008c065036200fc09d83350bae1154008801700be0b3c328832b051a1a3c1be841a802315f403281b1007e04ec19a85d708aa061404f809917be047c27082cf0ca212741768fe30d16034c39681b70ad611b422f846b01f60df40088c1b0a760a7c91287031f9e3db47e9869d04a100462be8065036200fc09d83350bae11540c2809f0132047c27082cf093a24941768fe30422034c01585dd08da12e4052814d0f060da4038817d025a05445e281bd00d202ac6a88d3f1a5a354c10f801081572ccc7588d971d2200d40734069893212fc29f91f3102e1ddc0bd89d713660b8416d406580ca046424e81b10b320072032c0ab0342019404081b1065601a2055c065023206c419a81ac80d30df420c406580d206c407681f900ca0b3c19d8e4b1c9e1c947204069815601a41b480ed86a60692055c06901ee06c41b48149028204ec0a681a5023205f424e81f900ca0b3c858801d01da0b3c19d811917ee0f0c070823901560fd472d8d1d1caa124c52540ab88220dec20783e7078205bc28781c080cb046445e82c300c901a60d8811900d202ac0fc4069823206c403480ab922240a400e406981ee04640d883690156071411c81a9028205f4169865d00d2126400889b302e6404a055c11903620694033906503ca24442e581a905a6175c03480aa81ef32241b481b102921e6c07d81a50232127407b81e51bda089c0fc80b90752386c1a58a43205e08d20fcc1b10bae0cbc2de41e58362019c106891106ba16f207bc1b106d204640d480f700ce419448882d300d23f8a07bc0f71911075e3928e28838b32246478343190906a636f82d3125e175a07bce1f1bda089c0084069810206c4032832f058616f40d2811902fa127403481d3029204ec1a981c501ee139c81490f1124901a60d8814d02921034032832f0676127403484f7084a18c40a2c4e1003901a6292853521f901960d881490f3604ec0a681a50232175c488806700d201942eb811920460ea419f85f90056194432e80fb093a0d8c39a87fd04ea18bc37c861d01ee0f1433d86b1227205120d2c1a505a6175c0eb927f03620cbc34781a902fa04647f1921506da0d3a0d4c1b103ae046493881a912220b4c2eb8fe3065e2e820ebc1b1034a06e40e9c123003906960d8814902820fc408c817d093a02e448885ff00ce0694197841706c206aa0dcc2d30bae1b1c3618b6483532dbc0d283f10362046403381a9065e41740d6c2cf2046175a0d4c17d0232019c0d8832f06da24a40d541a5803a0464033835f0d1e06660068197a44a390c4378df4832b0ee41e98411210e0f9a08cc1190039061e6c18dbf088a3bd20bed1ab02c601ae035801c82c706840cf81b1090a270c49781f705160b4a0a5cf1d125e07ea03bc14b09da01dc0b3816303ba102c0898e5709da034406b848303ee142472d86011caa028c5c0848b00362b2c04389251185059e376889880ef052c27680771132120c49b40778296058c03b896d02cd01de0ee84ed00ee02f40e589b882cf07f4276416389da1df444c81fd0d8217cc473415582aa1a9434b8f6682ab05547b041619e5a133c6d141558d323ed20a5c1150222) (ReplayFast.packedGroup 6 0x33da073c0cf05663b747768cab099e366a067ccff08963f62055c44f089233dc1508cc4813f035c0d091af086e114409e81b4813b018c17982ff01560d4c0328fa7013e001408a88c9019e2624284877d0139033e17f82f30156018c1a98065013e04540028fa703921b140e5801b13720b7204fc2870d6a1b1436580f9085e027a055c0ab019e063417940cf81560bcc17f80cf12da25d2072cc77056e33da067c0ab05e60bfc06789cf181606c430081cc819f0ad417940ab85e602ac17f8b3b164e02f693c8e608157068403182f305fe02ac4978483036609c2055c0630d961b140d082f305fe03ec138856f0aee353c068800505fa206c0e582990035027e2848853013b0b7406c406586920d92031d029011606c403180eb00ca01ee0ec892480cb0194031808b036240a4037c911012d019603180eb011606c481480491249018e17982ff00ca2744031406585fe306c29c8527011606c417980650da6073c15a406585e6022c17f8c1b0236259c81481b11136027c13f85370a4e14243ce846e80c7022c365811b0216044436586c905e60bfc03185270a6e056c6a7865102fe003c3af82d680c72ec42da405f82ee225a024c5c90baa127417e82f30cdd00661be83c31fe6142c37d831b173a068488090db20ba41348978f9311ca054432b871f116a08245ed88f30dc20f3c50a89ad13f6006437f809d083a1d3c00d401980e20f3c4728b9513f6436c1198151003226b2022c1ed001900be7b7844d1eed005670f8c8f047a3962009c049002600bc00a851b017a04540c58013002a00bc024851b017a04540328302802b004c0178015153e011435c89370be622da022c013005e005402480bd022a1afc0c5401580be004c0178049002a02f408a830300f6092454e88c90b961f842b48045042a0c6c19e405f802600bc0248015017a04540c58013005e012405e81150606085c037806306e10056009805f002a062a02fc013005e041c08a807b019e085c1268b3b1cb602ac02f8ced0d2e339a055c07b002600bc08a80cf153a190c59d8e5b049a085c08380491cba02ac7d48dab1e061a5c39940cf80ee3982055ce5b020e045472b84cf1b1901ee03d806f0026062c0378b19005d01ee6ed802f0026396c180829d1e6e01ec08a820480f7396c14e8013009200bc1cb8f37017a3cbc3678161020e062a017c02f00f60bb2017c02f04fd01ee017801300de01ec36982b480f700bc03780130092133405e406f809201bc009402f8092004c055802f00df1b2c36280bc805f02ac024801301ca00bc05e825913a100be25c801305b20784055865d019e0ae43d38847191e01bc6a080550092358c017810f1a1a039c6b380fd089a08ac03d87510f2a306435540cf991e01bc06780ed01d237cc3f2830e81d3012407440ed8156039e1928012819f49fc055cc8f00de012406780131cb602f40558e6101d2039c6b18f031f56062c11580550052006c26a837716ba3eb2073c01b0316043c26a80e70ff21f7c3ad80ed1b5a36841158b6881db1fe43ef875b25da085c18240e7805e34346b38d4100a608ac1bb8b5d1ad502ae02480cf017a004c35f86d31cb601bc64780e701563ebc7de8d6d1e163f0c0af8a86819f004c00a806d002501be0099041126e004c1208049060a0c8c36580bc80db09641824065842e09040364049803a0194009806f05fe14240678049022a01dc6238c490a66129436a80b50bea11440c840cf802601bc17f850900ca025c15a86cf01e203b407f80ce81e301bc00982ff0a12019404b8841169213d4040801e81db121c211843680df01bc024804d036101be2858431233602ea032c06f00ca40f2072c18b002502be9128e5280df019462681b080cb004c03282ed0d961b1421040659372004c220843f08b6116417686c900ca084417f801c802701bc07680130a0a13cc4dc804905da091405780e508421b0431e877d0a310396076806f002605144dc40af8bf6114429784410e5a206a03ec4750035004e03780ed003a2c6400e806f0026075400d406f803a02bc072807d0ee202f40378e60815f03b473080771002039407680f703f901f600d80ed054e100c057844f00fa1a42072c0ed01ca138408189270a620b4428c834501e1040e07284e10ee203c473040e58176039426f801b020607f2072ce6101da213403b863f00de07f2057c2a71cb60414093406f81da01dc07880af191e04241c3825d008e091c09180d1071e01bc4eb8e411cb603b470f829701f605c40ab80e51c11048e70f8e5b05be037e3318314815f03c400d8e5b024e02bc6728ce709161a9456740af9cb6006c09382a9015e037c20140af81da006c72d8127052e048c057866b02a902be076801b1cb6049c14b81230cd603b403b80f1048e006c72d8127052e085c0578ad90a9a3ea47d683f31e05048e796844b1e5d02be0768121015e0a1470440f18e7603c207bc0af024103c6349801b01da01dc10b8e5b01e21b3435b81270552323c2a68fa91f5a3b1c32282471e06182c25d84c1159903c607680bd02121aec07840ed855e0aac17680f7003a03b409184e1003614643b88012824704743a486d881db03dc00e86c701d903de00e88bd023a194436185f30ce5018e03180cf003a1b4c270807704d21dc407b41038ee203a207bc01b01d3)))) (q (q (ReplayFast.packedGroup 6 0x14f42a48149819a16b209fc13f1561026e09f8021145e006404d81b1025a28a432f9187027a03345158873207a28b204dc021028a026c514401b80d210f400d40198042006208dc43d0961007608d801c8243048400e40ff81fe0072047c08f0039025604a801c810f021c00e414589da00720a0c4db003904f626c801c821f043c00e4115822a0072086c10d0039045e08b801c8223044400e411382260072046c08d003904ee125801c810b021400e40d781ae0072068c0d10039042e085801c8043008400e4005800a007203bc0771cb101be0378e5681cb039467240d581aa3982098c49f1f5d049e2ec831e8247059c155411f843e0802013c0270581047622384348213111c218401b88ee006a083c47100350416231801a8207119400d40ff89aa006a07ec459003503e631e801a81ef18e400d4095812a006a079c467003503c6236801a81df118400d4087810e006a034c5590035017e1ea863680af0efc00940199122286456c808313ae015c04189d70a162b6400c84c300be2ff4586405f95b2020c4eb801909860bbc80088130202441402f88d51611017e56c808313ae151c1be82ef20022054316858506da142c00c84c310260404077874d257a1bec00e84ed01e21b8438b83d70ab2017c03440f1803a1ba442840efa002204c08091050b0a4b0c43091610a8e054c00e90b1161246dc27681ed14ba0dbc3c9852322923e7c6af876510090066630837d0df62b6404189d70a8e054c00e82ef0a160db418d842d003243343bd88150c5a03bc3a68b6701e20d0437086eb10a203cc06b84ed0fe223dc0fb40f386fa0c6c07883410dd631848d9851724fe03cc0fd8261071622c41fc81710b3d03ce0f9836281e30cec82f40ef8a162b5a076cc7b168a3202075c02d134a0c4411b8b451b7501a66b980691db103a6139847b046e2e62073c4d306b20d6c240904c81a718fc00d40cd8036137c00e409181220072041c083003902ae452801c813f047400e4039967600e204eccc70892113c662408b9e8a3d042258cc8805f11cc00d808b013a00bc66a409d8892113c669408b88e6006c7bb8cd708963dc203dc2a51bbd01de6f182a51c4d01ce2248e2280df37841528e2480db0c0c002830480bf09d418d83528097134400d4049806a123406640218092022c0108005093a066c0d881b72052052449285bf067603ac3ff82cf00be1592024c08b0042001424e8077036240a449286e721e10086010819b011606dc2ca91ab03620db402480f30d1a012c073806d049600ac167809f0be6313404a810d0b2210ec28f8fd680db03cc070819b011646ac1b68021036e16540d89029032a01bc045800d02163f8c832813880970124075808b036240a403d40498336022c8d5836d036202042be9029034613745a580490096034c176809d03f501260cd808b010213745a581a323560db40d8857d205203a2010c19b011606dc2ca91ab036215f40108f3f01e604c40398537096212dc1b6801b0c4e1a1c947804909de02ac036809681570084098808b033646ac2be8f3f0a6e03cc25881b70b2a01cc1b684b70d0e0124277808109ba2d2c0d886270036012c16a806d963600f2024c08b00ee046489c825b00550086010808b093a06c40368599023d00860cd808b235606c4002836d0042012415d809d86760f641824049811606c40cd81b703b240a43ff89248043022c01081dd0092025a010c08b0042137407581b120522492010c08b033646ac002836d01ce01b40d880810afa40a45a580210346226c069406d8336022c0db8595235606c4040857d2052027400d84e106da02ac08b810f09ba306c0d18b4b00da03a6073814901a5039e17682b480db012c85880d300da4922055c08b013a006c0d8902900ee127404a80210231027e045811900ee40a416785d700563f8c811847907be085204ec19b011606dc8d581b10afa40a422384e5000a01dc24e813b0292249407785bf01d61ffc87880ad01a6149c141809d02ee146204ec1f10676080a049cb3b02cd01de045800c80c7156c00d4059849e1d1a01ec16d1935000e7128e7b1cee383c0018de0801f39f42218e8a800b0bcc04e86c9000a4bec002809d0d921b4c35e82f305fe027c820800f0026396c08588530b862dc40528e5d0b1637cc02c8d8c801f0bcc002809d0da61b24007858b1cf1003e04f904105fe0bcc03b8005013a1b4c36786bd0d92003c00d83f708e607dc08585c316e20294031803d1a461234739403d856e00f2031c077013a1b4c3678473012601c417f82f3013e0b8c1fb81dd010e1e94055800500c6497c0d88583025a0efc20083ff019f2f941d840ab800a46aa01ecd151a120164692400f813e0bcc420809d0d9201dc36986cf0d7a0bfc007803d056e3fb47ec80cf091a042c259819d1b71003e22382f305fe027c002809d0d9201dc227844901ca214c2e18b7116de003a04fc2f3000a0bdc04e4077813a0bcc364800505fe13aa002c09d0da61b3c35e86c905e60bfc0838077000a02ac0ee8bbb153a170c04f40ab813a1b2417982ff0d7a1b3c369810700ee00142848622800b00140608473003603a4073896d015600f2074c00508e6006c06080ed12da00f466382a101d103b6239801b0a5a03a4159838081d31a0c7ea40e781ce113c2248ca90566) (q (ReplayFast.packedGroup 6 0x184a024c01501b601842eb805b042e0cd439b928101ee1c44024807901e1012600a870f009103de24e85f30c1e192c1ce85da81b7085c02c80db020e049202dc21700b203dc02d80db191e322464281d30442120c6468c97066e1c9464c405b802a016c360812580c20b4c10b80ad8246051202dc0f700b2222410b801500b6120c3579281009301847178e191a4e39f474680491ce9016e7308e8b015a0cdc02d40f780c2005436186cd05a6044c64d40db920e02fe05f821d0446375205fc0590c5237b205ac145059d01860308015017e036c38780b481eb0b1468c40b5816a451c6ec40db80c2016444440bf80c201644448061016a01646f8870f002902d602c80b51bda08b46e840b58442086c6ea40af84422ea2056c05908a5026e02c80150e1a114a049c015042e240c5b586fb0e021172007c0f70e1e003c00c407981f60104382839316d6240a030c015042e15b4006405b8e4a3a3a02cc01500b6005430a821720ca005408c8059042e17dc46b814480b7185410b8c6480b3085c0068059012607f202cc217006305140064015842e02b40188015045e01e43b5805b00b202bc09f80db00c2076c16882cf016a009427c809b03c6057202dc05b002a08bc01880790ed602b402c8015006201e43b5813f01a501e611282191bc5016e02d82c50269016e0f48015815a085c0af8079002a120c2fe805b0246143407a811880b7085c16180d306ae090c05f805a802b049403c815f015a005409a82c100b2034a09ac2170019005601880ad002a0cdc5fb823d1cfe1c94741412580f202b410b8335024623741578101022601fa03cc15f006202b409a812502a60ab403c82251cfd054e056803102be049419b815b026a085c19a8c1102a608943928dfa82a739fc71c800d058238441cf8649103904960a9833702b604d410b84830bfa0cd407a8c11058605841128d211c22049471c41619bde34546f581258db60494054839f06322cc43db415f865202b20adcdff044a3a0a0a9c153047a15ca0a9cdf90446325209acdf3044a3962018c0ad1c4e054c4608ded043e375419b8e2d042e056c0af84831a320cd41948dc51c364934092803117d61edc3a5813509f61e0c0ba415f843e375419b8e2d03ae387a0a9cba3174a02b410b813f02a60d5c069815b045e01840f1815d03d20b14006415d859e060c080415b92da00320a0c1410031054e70f80ad042e30ac59f822f0232120c19b8e2902931c94716413f815a085c1aa8329185608ba056c217085202b4083c483001902b60568e271c3a08fc6448217045237b403081e30202044c00640ad8852085c0568107027e0ab411d82250d46069c6f8806103c6040472681130c8a346c948827d1c8904fe0568107085239241fa8239044232546fc80610422185c0808e810226348494882e91ce1041e725823b1cfd02fe0ed82cd023201843a08041076e1e942bd80bf004a04ac4818099011e3f8a080c38d020102b6720823b1cb1016e59f80ad00ca016c6c6839f1b0d016e05680d30246193c032924d00b609dc11c823d020e38445cf82131c0d041e1cf8e41175a084c72c405b80ca094c02d92971cb1016e032823b0462016c703839f1c81016e129806105ca048c0ed806500b6041c1cf8bad1cba060c19c8e56820f374c5cf8e150906060c34e81018dae006202dc5d705a6010419b805b1c2a1a7400c92e10131016e032839f1cba1a7404c8019053e1b1c389805a81a705ac1d78064815b034c7028e1b00ca05ac0808d8b024602b4632820f191604641ab8e3104721ab2056ce330c2e185471e8e3921161a7482387a9015a0c1c1ab8e30820338cc03390650c2a083471c83571c620fd411d830881a70034013909303fa0512057ce651bba08c4710409b88262ebc5d3839b00c9020e21e80ff020d0196057809b042e003416c850b0042020c032832715620dbc0698a2d2002207c196914281a7020c04d836f015e06c4096850b094e161455740af828a04040a2809b042e04440919093004e07f204dca450042026c069814501a2035c05782911166286c630813f00ad02be06980d701a205140328ab1010602bc2a4850b085a168c40a90c30722026c0a4812d1876054c042802518c20dd48db8ade82a7034c08081448293019455880830a1610b45f280710203015c19340d380ca2ac404180af0a92142c21685a3102a18b44098101036204b406984a717ca01c4193814900ae04ea0a4c11901c20fbc95e40d3804228b40b28a28815f034c04a8391064e015c0a9409b804202bc148808302921cec04d40af81361cec057409b82ba056c041809b02934adc558409b837a00641a380830b26489409e814901360f948d8837282bb026c041415b80420a420acc1450361055e2c9814882ab010c0844149895e0522041c08313910196010873b027a006403283530d1a39a433f8aac827b164c2aa813d0b59054e09d815882a3023c06c4127811e0062059c73b003102be2858ab1004202bc1df814516de06c409680b31362438c4f340af80420d1c14f80ae81bb07b43198c61072218ec133820701ba175c1678651024e10920a5c3850aba02448eb413f810a009204dc36b0032026c1e5813f0b26052c09681b1036a05140c982df1839052e2c9814b201a45240c9877723561f3c61681448297) (ReplayFast.packedGroup 6 0xda07ec20b0031009e1cc802681f71a4c24b40658d1e019207cc69305d9008e011806481ef1a4c96a40f38d261282078c3b500c903be92f806481db1a4c34340eb87324892074c3992571039e0f7806481b74a2403240d587321b7a069c27100c903363498fe281931a4c80340c58d26327205fc12b00c902f65f7806481630e6484940af8e420192056c6cd0031028e3638018814318ec00c409d87320a3204dc6c30031025e360801881270684032408f8d260db2045c39906a5021e2f88b4480f300a412b850880eb027c45e801e80e72cec38d8100803f004c0178293003d01860398e2680a706fc032401780f2033400b402d87be019200bc02d00f205140d8871d004203f40778029207a488c62685c10b86174c167813b0422083c00b828d0636039c436402d80f204140148103010e03a4030808f028a06c438e807b021e006407f903d2446177424b81871fe201d483a80ed0f1a03ac0168763000e014c0628d10810f01e4047836c80eb051404380751a72101474c408780321a546f14061828a018203dc269001901e601481450362013403c809700fe13c492f828d0b8601ea03fc595021101ee0a281b1009a40f408e40798bf610ca03acd7b1dd62d146dc4031810a074a014d0b1029a056200fc0d9013a022a00ac0471c3d001668286a11a0100060008e2f006200545e18145036202042be849d03a6026401f805d012a1cb400f8155031e097c48885d6800300140008c9b00ea01e4693801d00524a5470c80d5015204ec16480c51bd21d843ae8a970eaa3a142f9879f1c0204e441380550fae3a34307860c80f300141654075800a006403a8079028901d6001800500323a2c3508e850002326c7308d2703620adc24780cb0ec21f643388e75009a40f44d34001800a006473080030222042c693800100ea3a2c35082b71d0a04ec32940018222349c0858d95014e28e46f480bd00660afc0628e190ec21d7400087891d1a1e840ff8e8f1c02047c2dd8e8504361c2c728407980ea2a7c0c64015808e38ba001ce7d0006461c1b64003802a016c4e28005001e0b4403c8e7d0d62000a03cc01500b6001416886c11cf901862fd903d244606c200ac05b00c200542b385a51df1005603082c700b6395c0d8832f002a01de2de806480c33894018804703d9016e03b806100b61dfc03c82bf1c4a00c41c8807700c2016c3bf8079057e38946f0800f0132237c1cc8d1f25421e2c3e38e57107a391a03cc06100b6378403b8d1f1cf20b3c03c8c9300f6363c043925d0f1a1d8c030805b00ee347c3bf807f0195021e10e82371bee1e7c73b407f9fea018203dc0e1003901e6030805b00ee0b3c73c8d1f1bc200cc3bf810b1b1e029c5af806100b637842f580771a3e00cc3bf81ea80b71a4c03b807905760b0c71281d31cf200c412f805a80f301dc2c5927f1cf1018600c8061000a3892030c06100ee0b64023803103da0b6400c82cf0d6239f2030c07705b2074c0078047006201e46f082cf00c239bc0f387870f560b9a03cc2c304be040203bc0771c4a011c0a24077953e39ec15e8b3b1cf214a428d8e770d2a01be002801880c317ec01881d3012a0234219405b8d4a22ea024c0f90031011e023803100b2012415792cf014203ec04a8121051e01fc0d78168809300c4023805900de2f2c02482ab01f2025409081510162128a02cc899038607f432882ed05ae03e42fd80950071011e018806f008e22640fe865105da0b5c31a805a808f01bc0188061055e016402381f1086501860378bcb0bfa0aac023843300ee0a4c03040779c1a11242258e110f3a321a037ce5700de0ab41498e791796383a02cc059055a0186051879d002501664388e730f3a112c64b40498bfa006447383dd0d3e39741498e1480630124018889903fa194416b8049006201bc0fe80590be6016e2fd80770146112403d4059809200340a280d101ae091444c81fd05da424c328820b05ae17e42fd80d9010e00944928320809300340a2896d024501062c984af0b590056707839f1c6d003e00780bf002a0cd40308041009201941948517227501260308015001e02fc194924c8083003c05f821700b2088c02081071bf5010602c800f017e00546f983370e4a37fa00ac00f00b2005411182391be1005600780591bda089c70e400f80c2036c02082d30226024c007801500b6006402c804900f21c1c7174093801e010402c8dfb1c520884725407980b6006400780590092052470f40498d4a37dc1108e46801f0054387804101b60054388804901e2003a024c01500c2010416880db042e2f0403c40418082085c03080ac8083010468c80610bae00542f980db0092026c07880931c49026e0308e031a3202a45d180db00b6085c09180150c1a026c30781251c56371413c8b348127018470180a9002a085c09180f31c46123401a80c90ec21d743ec9047084e16dc2f6827b1c5a0cc49264041802a17cc02d804901ee0164057805b00320b8400a80db00c2175c07d8041093a085c09a810d01e204cc04d860d01a606ec0498281024a0cc4856814725020bec20a890a826b04d41108dfd0d3e37da09ad2371c9904ce00a80db00c2175c07d8041093a016c10b810d01e2026c306861101262dac09290ad026609d2057c0af1735049600a80610bae03ec02080930302))) (q (q (ReplayFast.packedGroup 6 0x11fc8288f428013030c04c8be5012d001e0a28113015a023c7f44005800a002400380ad058a022405685e5168a01246924005800e0124002800b021a02246c9400b815a0b1415f8119015a0b1415f861f001a02b41628bcb057e09a43d9806704de02e403a821506ae039c0324005800a016a004c00500b6001c0248bcb1bce194406b8bcb1bbe026c00380ad058a2f2c0048dd10022344a004cbcb001204346c24009800e012405682c517960afc30f80090016005c4808119095a01ea005c009179619440028c93089a035c76d40098ca2187c00480d701b1002600380ad058a2f2c30f801701fe0024029800a802300d43cb87c4801701247708caf1b3e34ec01a823d0ea5002605682c517960afc0084007815a0afc0038bcb1ba9001e05682bf01ea02b432882bf0c3e002400d80ad0016029405682bf0012005c0538019000e388a00ccbcb0ca202b415f861f042e08dc00c882318fa03fc59f929d013a00b2003c0a7000e187c05682bf001200742268c88803b02b41628bcb057e03fc3b48c7d002300341348021253900265e580ad058a0afc00880088017179459940098bca02b45a28005015a0afc32880d7003a17946c48033015a0b145e582bf03ba043405c8f7d0f422ccc3c2800700121ec402e800b1b9e00fc01281291ea61b6c0818318803b3dbc0868da4800b00dc0638005015a0afc32880d71c45006e06b802e800b00dc0638031000a3dcc00e802901690016063801d057a0aec0028031003635d476f85e5004e042c0ff8db51e22029c10f8406804f00c425c861f00f233da00dc01d02760af415d80050062006c69c802718f21fbc028805503c6350a013c01d05760af400284b90086042c344857d0b2a1144084811b0161006e00e801b004e17945a24027803a0aec0188de48037007415e82bb000a00c425c861f004e367408580e9195a113c0d880ef009a114400d80b0804f00cc2f2801d02760af415d8005006207ac599878d0f1e001c3b1880f0fde032c01c8d910062042c95385a11979001601380310972187c6bf80c50bca2d145998dbd000e042c3f78004803b00c4013804f003a2a7c743401d8062009c063801d01aa1d244d58fdb017a42c200ec04f0062396c06384b90c3e01b400e8d7505623b7c12b80e500f3113c06c401d8972007403c827e809f031c01b8031097202ac7b987490cd60b3c301804f0a12027c2198094818f00dc01884b901ba037c07080ab0e92369c063866b1aa9038630f841d0972112406c80df012a01b206fc0dd0c3e107425c844901b2178c01380311462037c15e82bb1afe34e40ff8d43043e079c3c7880f0b41037e06e8031006e178c2248a31028a355206ec4490bc600dc01380ad057e0b145188d5701131944044804481af17ec02240738b26051407740618bf601cc0308178801f481400740d1820a003a066c0dd001d0016002800e80230044007402b8056003a061c0c3001d02ee05d800e8193074400740c5869a003a05fc14f001d02ce071800e816303ec00740ad81f2003a055c3db001d028e49e800e8143135c007409b81ee003a04cc4bd001d025e079800e811f037c007408981da003a043d1e1001d01d6066800e80e70324007406f818a003a031d173001d0186960800e80af412c0074053a552003a024c69d001d011e32f800e808b41cc00740398992003a01bc6a7001d00c6350800e804f1a6c007401f8996003a00cc621001d0056047800e8027003c07c8188801f01bc0078015028a004c02b4015804201bc083800d001e043c00c839104ea0fc2009c113077e0052007c01f00de0084083800f028a06c400982cf0bae1f0481e840d004e24944888053013203ac96b80a31db23f246b980871b65009e03782cf001a00c4042809b00f6019c08c4013801e05140378044801f009c0078013077a02f2013c027001e01bc85880370072011c09380ad0026050c5c24047801e009c858806f03a6034403980a10ef900e60378048806f42c40378bcb012e0122013c00f002601bc28c83bd017a07f40588101014600e4282800c801f02cc037800f0226043a007c037004e008400f806f077a02f40078003008e06ac037809501420554030403780de0052013c06f020e02ac5b780d101ae00dc0318091101a009401380be80c701bc083808916de1414031851901fa028c01c406387a2274201bc0ab16de035c068806f020e018c048880d004a07f401b80be80c702ac5b7806f07a204bc0fe40598a3201267308e2f05260ab470c8bcb1d15007e037810700420a0400f8145001a06c4096804905b602cc18a806f05f2161c6198be5102601c43f981d30232050409380e111f60fea024c315011202dc048838305f60be48cc8062803f01bc03a811101820c54333858f00de0b6c05982f9219a003c40a83090fda007c25c8141093611f41fd401f80de000c02384c71c52012402c8b3b003d0446037810f855e0aac5e581c2803f035c4e88c61020e03442518025010a007a069c09301a5041e1228145093901d60ef900b02964284406800d01a204da01cc03900e9025e0518097003d01ce039801e816303f40fe4027824602c401381fc8117022c72941058d26183206ec6931711006606e801880231a4c0084103873206b2015c693005504062a5801881771a4c05d40378732) (ReplayFast.packedGroup 4 0x416d4009800202dc16d40038006014c0508157002a3a32001c157001e005417c801f000e0042000c0210006055c0018001002a002c25c83fb000e003c2c7804700d211f405f80a30c3e1fac42c84950e4e1074370888f00f9000e00780010072002406680028013000400780470b1e00340968009002e142c1fe4017801e11f421c8057010e02cc3fa851501821f8c0c991aa8013003c06483fa8003002409e800f0b1e026414d801f0a8e49ac40a90c300021c9a008c00f00d203fc041806100c5000600786e1002a000400c80171cea2e0414a841f01fd00260048011002a03fc0004009827a003c01c8015000e000c5df8009010206c46938019002e39d401e849309221224745805f00ea01bc2f9809301b6008c05780d1065e04ec0154019815a023c745401180960102007c00f002a0c540098145062a004c00080171cea39841dd81b11a4e032c3b08789007637a4197807705760cd489c400f862a003c1dd80210792022a007c315002601ca006c59302b206d4056800f0125002e00a80008013051408a8058800f000c00380710042045c0868107001a06c410b809501220234042812d0e5a46ac0db858300fe1654004800b1cea004420f80cf080100461f18be50529002e03883e107fe2f4420f84a9176a00147ba8db70262)) (q (ReplayFast.packedGroup 2 0xc009806a800702ec00a800100060014022864d00260eec03a806f004600840694005800a001c001c003001d001e2f985f916710016007800107760084009804704ea236c7e8807500de024c0a280f11ae617742f985fd1f9e3b640028b3301523cf2001c0471d15000600780030072002400a8007236a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25181 : (runProg 6 (evenMask 217) (s25181,get4 s25181 0) p25181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h62 h63 h64 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s25181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u23 23),(R (R Z5208 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1658,Z6428,Z1658,Z1658⟩,⟨(R u113 Z2557 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z167 u8 8),(R (R (R Z3995 u8 8) u23 23) u87 87),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1078,Z5457,Z1078,Z1078⟩,⟨(R u109 Z1931 109),(R Z6747 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u63 Z2801 63),(R (R Z7389 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4403 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1247,(R Z5717 u102 102),Z1247,Z1247⟩,⟨Z2177,Z6875,Z2177,Z2177⟩,⟨(R u124 Z3083 124),(R Z7531 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z593,(R (R (R Z4817 u8 8) u23 23) u87 87),Z593,Z593⟩,⟨(R u124 Z1446 124),Z6140,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2328 109),(R Z7033 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z7678,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,(R Z5250 u102 102),Z994,Z994⟩,⟨Z1743,Z6480,Z1743,Z1743⟩,⟨Z2647,(R (R Z7335 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z192,Z4080,Z192,Z192⟩,⟨Z1104,(R (R Z5526 u23 23) u87 87),Z1104,Z1104⟩,⟨Z2012,Z6781,Z2012,Z2012⟩,⟨Z2852,(R Z7414 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z404 u80 80),Z4514,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1286 90),(R Z5792 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2227 107),(R (R Z6927 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),(R Z7577 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4876 u8 8) u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1472,(R (R Z6244 u16 16) u80 80),Z1472,Z1472⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7086 u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3521,(R Z7765 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,(R (R Z5313 u23 23) u87 87),Z1016,Z1016⟩,⟨(R u107 Z1819 107),(R Z6588 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2677,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z247,(R (R Z4258 u23 23) u87 87),Z247,Z247⟩,⟨Z1127,(R (R Z5552 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2054,Z6806,Z2054,Z2054⟩,⟨Z2877,Z7449,Z2877,Z2877⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4656,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5992,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2244 43),(R Z6950 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3318,Z7613,Z3318,Z3318⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4955,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (R Z6290 u16 16) u64 64) u80 80),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2506 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R (R Z7793 u64 64) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1033,(R Z5374 u102 102),Z1033,Z1033⟩,⟨Z1874,Z6676,Z1874,Z1874⟩,⟨(R u62 Z2749 62),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z300,Z4356,Z300,Z300⟩,⟨Z1219,Z5663,Z1219,Z1219⟩,⟨Z2094,(R Z6847 u64 64),Z2094,Z2094⟩,⟨Z2946,Z7471,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),(R Z4779 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1408,(R Z6068 u94 94),Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R Z7001 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,(R Z7654 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z883,Z4996,Z883,Z883⟩,⟨(R Z1619 u87 87),Z6352,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2524 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3645,Z7833,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R (R Z5223 u23 23) u87 87),Z971,Z971⟩,⟨(R Z1673 u94 94),Z6444,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2579 49),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z176,(R Z4008 u8 8),Z176,Z176⟩,⟨(R Z1091 u87 87),Z5476,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1950,(R (R Z6767 u16 16) u80 80),Z1950,Z1950⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7393 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z383,Z4470,Z383,Z383⟩,⟨(R Z1251 u87 87),(R Z5728 u102 102),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2203,(R (R Z6885 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u124 Z3091 124),(R Z7536 u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4822 u8 8) u23 23) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1450 90),Z6156,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7056 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3491,(R Z7684 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R Z5260 u102 102),Z998,Z998⟩,⟨Z1755,Z6504,Z1755,Z1755⟩,⟨(R Z2652 u60 60),(R (R Z7339 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4108,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,(R (R Z5533 u23 23) u87 87),Z1108,Z1108⟩,⟨(R Z2021 u47 47),Z6786,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2861 u64 64),Z7419,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4568,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1335 90),(R Z5818 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2232 107),Z6932,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7593,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4885 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1503,(R (R Z6254 u16 16) u80 80),Z1503,Z1503⟩,⟨Z2478,(R Z7137 u94 94),Z2478,Z2478⟩,⟨Z3545,(R Z7776 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1020,(R (R Z5331 u23 23) u87 87),Z1020,Z1020⟩,⟨Z1849,(R (R Z6600 u64 64) u94 94),Z1849,Z1849⟩,⟨(R u49 Z2694 49),(R (R Z7357 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4314 u23 23) u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1134,(R (R (R Z5559 u23 23) u87 87) u102 102),Z1134,Z1134⟩,⟨Z2061,Z6813,Z2061,Z2061⟩,⟨Z2881,(R Z7455 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4734 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1361,Z6012,Z1361,Z1361⟩,⟨(R u43 Z2251 43),(R Z6962 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3325,(R Z7622 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4968 u23 23) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 Z1576 63),Z6302,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2510 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,(R Z7802 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,Z5378,Z1038,Z1038⟩,⟨Z1880,Z6692,Z1880,Z1880⟩,⟨Z2757,(R (R Z7374 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4380 u23 23) u87 87),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5667,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R Z2098 u102 102),(R Z6851 u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7478 u64 64),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4790 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R Z7005 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3388,(R (R Z7659 u64 64) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R Z907 u26 26),(R Z5013 u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6372,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2528 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3660,(R Z7839 u64 64),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z985 u87 87),(R (R (R Z5227 u23 23) u87 87) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1678,Z6456,Z1678,Z1678⟩,⟨(R u113 Z2603 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z184,(R Z4036 u8 8),Z184,Z184⟩,⟨Z1096,(R Z5484 u102 102),Z1096,Z1096⟩,⟨Z1961,(R (R Z6772 u16 16) u80 80),Z1961,Z1961⟩,⟨(R (R Z2839 u87 87) u127 127),Z7399,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z391,Z4480,Z391,Z391⟩,⟨Z1267,(R Z5763 u102 102),Z1267,Z1267⟩,⟨(R u43 Z2213 43),(R Z6900 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3098 124),Z7548,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4849 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 (R u90 Z1454 90) 124),Z6204,(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R u109 Z2356 109),(R (R Z7064 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,(R (R Z7704 u64 64) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,Z5264,Z1002,Z1002⟩,⟨(R Z1779 u102 102),Z6552,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2660,(R (R Z7343 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z4208,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1112,(R (R Z5537 u23 23) u87 87),Z1112,Z1112⟩,⟨Z2044,(R Z6792 u64 64),Z2044,Z2044⟩,⟨Z2868,Z7427,Z2868,Z2868⟩⟩,⟨⟨Z474,Z4596,Z474,Z474⟩,⟨(R u90 Z1342 90),Z5956,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2236 107),(R Z6937 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7600 u94 94),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4926,(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R Z1514 u94 94),(R (R Z6264 u16 16) u80 80),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2485 u80 80),Z7149,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3553,(R Z7782 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1024,(R (R Z5336 u23 23) u87 87),Z1024,Z1024⟩,⟨Z1858,Z6620,Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4326,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1143 u94 94),(R (R Z5567 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2080,(R Z6820 u94 94),Z2080,Z2080⟩,⟨Z2885,(R (R Z7460 u64 64) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z512,(R Z4740 u8 8),Z512,Z512⟩,⟨Z1383,Z6032,Z1383,Z1383⟩,⟨(R u107 Z2272 107),(R Z6973 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3351,(R Z7634 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4972 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1584,(R Z6316 u94 94),Z1584,Z1584⟩,⟨(R u113 Z2515 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,(R Z7814 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3918 u23 23) u87 87),Z141,Z141⟩,⟨Z1050,(R (R Z5422 u23 23) u87 87),Z1050,Z1050⟩,⟨Z1885,(R Z6712 u64 64),Z1885,Z1885⟩,⟨(R Z2782 u126 126),(R (R Z7378 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z333,(R (R Z4388 u23 23) u87 87),Z333,Z333⟩,⟨Z1239,(R Z5682 u102 102),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6856,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7483,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z579,(R Z4802 u8 8),Z579,Z579⟩,⟨(R Z1434 u26 26),Z6096,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2317 109),Z7013,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3418,Z7668,Z3418,Z3418⟩⟩,⟨⟨(R u90 Z924 90),(R Z5021 u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1627,Z6388,Z1627,Z1627⟩,⟨(R u49 Z2532 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3677,(R Z7848 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R (R Z5231 u23 23) u87 87),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6466,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z188,(R (R Z4066 u23 23) u87 87),Z188,Z188⟩,⟨Z1100,(R (R Z5522 u23 23) u87 87),Z1100,Z1100⟩,⟨Z1966,(R (R Z6777 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2844,Z7407,Z2844,Z2844⟩⟩,⟨⟨(R Z400 u80 80),Z4494,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1279 u26 26),Z5775,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2222 43),(R (R Z6920 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3102 124),Z7570,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4864 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,(R (R Z6236 u16 16) u80 80),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7073 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3505,(R Z7736 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,Z5273,Z1006,Z1006⟩,⟨(R u43 Z1789 43),(R Z6576 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2671 124),(R (R Z7348 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4220,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1121,(R (R Z5544 u23 23) u87 87),Z1121,Z1121⟩,⟨Z2049,Z6798,Z2049,Z2049⟩,⟨Z2873,(R Z7433 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u90 Z488 90),Z4608,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1349 90),Z5972,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2240 107),Z6942,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3308 124),Z7608,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4944 u102 102),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1521,(R (R Z6280 u16 16) u80 80),Z1521,Z1521⟩,⟨(R u49 Z2492 49),Z7163,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3572,(R Z7787 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1028,Z5367,Z1028,Z1028⟩,⟨Z1864,Z6640,Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,(R Z4340 u102 102),Z285,Z285⟩,⟨Z1201,(R (R Z5577 u23 23) u87 87),Z1201,Z1201⟩,⟨Z2084,Z6825,Z2084,Z2084⟩,⟨Z2891,(R Z7467 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z542 107),(R Z4772 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1394,Z6048,Z1394,Z1394⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6981 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3357,Z7647,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1599,Z6334,Z1599,Z1599⟩,⟨(R u113 Z2519 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,Z7823,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3976 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1065 u23 23),(R (R Z5426 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1889,Z6727,Z1889,Z1889⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7384 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4398 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1243,(R Z5709 u102 102),Z1243,Z1243⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6868 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7507,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4809 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1441 90),Z6116,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2324 109),Z7023,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,Z7674,Z3439,Z3439⟩⟩,⟨⟨Z936,(R Z5032 u102 102),Z936,Z936⟩,⟨(R (R Z1649 u16 16) u64 64),Z6412,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,Z5210,Z960,Z960⟩,⟨Z1660,Z6432,Z1660,Z1660⟩,⟨(R u113 Z2558 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,(R (R (R Z3996 u8 8) u23 23) u87 87),Z172,Z172⟩,⟨Z1088,Z5460,Z1088,Z1088⟩,⟨(R Z1939 u102 102),(R (R Z6764 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u63 Z2804 63),(R (R Z7390 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4404 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1248 u87 87),Z5719,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2178,(R Z6877 u64 64),Z2178,Z2178⟩,⟨(R u124 Z3085 124),(R Z7532 u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z599,(R (R (R (R Z4818 u8 8) u23 23) u87 87) u102 102),Z599,Z599⟩,⟨Z1447,Z6144,Z1447,Z1447⟩,⟨Z2329,(R Z7035 u64 64),Z2329,Z2329⟩,⟨Z3467,Z7679,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z5252,Z995,Z995⟩,⟨Z1748,Z6484,Z1748,Z1748⟩,⟨(R Z2649 u60 60),(R (R Z7336 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z193,Z4088,Z193,Z193⟩,⟨Z1105,(R (R Z5527 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2015,Z6783,Z2015,Z2015⟩,⟨Z2853,Z7415,Z2853,Z2853⟩⟩,⟨⟨(R Z405 u80 80),(R Z4524 u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1287 90),Z5797,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2228 107),(R (R Z6928 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7579 u94 94),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4878 u8 8) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1477,(R (R Z6246 u16 16) u80 80),Z1477,Z1477⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7098 u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3524,(R Z7772 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z5328 u23 23) u87 87),Z1017,Z1017⟩,⟨(R u107 Z1827 107),(R Z6592 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,(R (R Z7354 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z257,(R (R Z4260 u23 23) u87 87),Z257,Z257⟩,⟨Z1128,(R (R Z5553 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2055,(R Z6809 u94 94),Z2055,Z2055⟩,⟨Z2878,(R Z7452 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z498 78),Z4676,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5996 u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2246 43),Z6955,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,(R Z7617 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R Z750 u47 47),Z4957,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1572,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3598,(R (R Z7795 u64 64) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1034,Z5375,Z1034,Z1034⟩,⟨Z1875,Z6680,Z1875,Z1875⟩,⟨Z2750,(R (R Z7370 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z315,(R (R Z4374 u23 23) u87 87),Z315,Z315⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z5664 u102 102),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2095,(R Z6848 u94 94),Z2095,Z2095⟩,⟨(R u62 Z2952 62),Z7474,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4785 u8 8) u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1409,Z6070,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z7002 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3378,(R Z7655 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z904 u26 26),Z4997,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6356,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2525 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3649,Z7834,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R Z5224 u23 23) u87 87),Z982,Z982⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z6448 u64 64),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2588 49),(R (R Z7324 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z178,(R Z4012 u8 8),Z178,Z178⟩,⟨Z1093,Z5477,Z1093,Z1093⟩,⟨Z1955,(R (R Z6768 u16 16) u80 80),Z1955,Z1955⟩,⟨(R Z2836 u87 87),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z385,Z4472,Z385,Z385⟩,⟨(R Z1252 u87 87),Z5734,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2204,Z6886,Z2204,Z2204⟩,⟨(R u124 Z3093 124),(R (R Z7538 u64 64) u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4840 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1451 90),(R Z6168 u64 64),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2334 45),(R (R Z7057 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3493,(R Z7686 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5261,Z999,Z999⟩,⟨Z1756,Z6508,Z1756,Z1756⟩,⟨(R Z2653 u60 60),(R (R Z7340 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4196,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1109,(R (R (R Z5534 u23 23) u87 87) u102 102),Z1109,Z1109⟩,⟨Z2029,Z6788,Z2029,Z2029⟩,⟨(R Z2864 u64 64),(R Z7422 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z455,Z4572,Z455,Z455⟩,⟨(R u90 Z1336 90),(R Z5819 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2233 107),Z6933,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7597 u94 94),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4894 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,(R (R Z6256 u16 16) u80 80),Z1506,Z1506⟩,⟨Z2482,(R Z7138 u94 94),Z2482,Z2482⟩,⟨Z3546,(R Z7777 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,(R (R (R Z5332 u23 23) u87 87) u102 102),Z1021,Z1021⟩,⟨Z1850,Z6608,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4316 u23 23) u87 87),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1137,(R (R (R Z5560 u23 23) u87 87) u102 102),Z1137,Z1137⟩,⟨Z2063,Z6814,Z2063,Z2063⟩,⟨Z2882,(R Z7456 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z503 78),(R Z4736 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1362,Z6016,Z1362,Z1362⟩,⟨(R u107 Z2269 107),Z6963,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3326,(R Z7626 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4969 u23 23) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1578,Z6304,Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,Z7803,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1039,(R (R Z5419 u23 23) u87 87),Z1039,Z1039⟩,⟨Z1881,Z6696,Z1881,Z1881⟩,⟨Z2764,(R (R Z7375 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z328,(R (R Z4384 u23 23) u87 87),Z328,Z328⟩,⟨(R (R Z1226 u8 8) u23 23),Z5673,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R Z2099 u102 102),(R Z6852 u94 94),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z7479,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨Z559,(R Z4794 u8 8),Z559,Z559⟩,⟨Z1419,Z6084,Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R Z7006 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3390,Z7663,Z3390,Z3390⟩⟩,⟨⟨(R Z908 u26 26),Z5014,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6376,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),(R (R Z7307 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3671,(R Z7841 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R (R Z5228 u23 23) u87 87),Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6458 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z185,Z4056,Z185,Z185⟩,⟨Z1097,Z5489,Z1097,Z1097⟩,⟨Z1962,(R (R Z6773 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2840,(R Z7402 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z392,(R Z4484 u102 102),Z392,Z392⟩,⟨(R Z1275 u26 26),(R Z5764 u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2214 43),(R (R Z6917 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3099 124),(R Z7560 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z618,(R Z4850 u8 8),Z618,Z618⟩,⟨(R u124 (R u90 Z1455 90) 124),Z6208,(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7065 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3500,Z7708,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R Z5269 u102 102),Z1003,Z1003⟩,⟨(R Z1780 u102 102),Z6564,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u124 Z2663 124),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z225 65),Z4210,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1113,(R (R Z5538 u23 23) u87 87),Z1113,Z1113⟩,⟨Z2046,Z6794,Z2046,Z2046⟩,⟨Z2869,Z7428,Z2869,Z2869⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4597,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),Z5960,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2237 107),Z6938,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7601 u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (R Z4938 u23 23) u87 87),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1515 u94 94),(R (R Z6272 u16 16) u80 80),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2486 u80 80),(R Z7151 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3557,(R Z7783 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z5353,Z1025,Z1025⟩,⟨Z1859,Z6624,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z4328,Z276,Z276⟩,⟨(R Z1145 u94 94),(R (R Z5568 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2081,Z6822,Z2081,Z2081⟩,⟨Z2886,Z7463,Z2886,Z2886⟩⟩,⟨⟨(R u43 Z519 43),(R Z4742 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,Z6036,Z1385,Z1385⟩,⟨(R u107 Z2273 107),Z6977,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3352,Z7637,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4973 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 Z1585 63),Z6320,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2516 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,(R Z7816 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z149,(R (R Z3919 u23 23) u87 87),Z149,Z149⟩,⟨Z1051,(R (R (R Z5423 u23 23) u87 87) u102 102),Z1051,Z1051⟩,⟨Z1886,Z6716,Z1886,Z1886⟩,⟨(R Z2783 u102 102),(R (R Z7379 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z335,(R (R (R Z4390 u23 23) u87 87) u102 102),Z335,Z335⟩,⟨Z1240,Z5687,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6858,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7485 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z585,(R Z4804 u8 8),Z585,Z585⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z6100 u64 64),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u109 Z2320 109),(R Z7015 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,Z7669,Z3432,Z3432⟩⟩,⟨⟨(R u90 Z926 90),Z5023,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1630,Z6396,Z1630,Z1630⟩,⟨(R u113 Z2549 113),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3680,(R Z7851 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z5247,Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6468,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,(R (R Z4068 u23 23) u87 87),Z189,Z189⟩,⟨Z1101,(R (R Z5523 u23 23) u87 87),Z1101,Z1101⟩,⟨Z1967,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1967,Z1967⟩,⟨Z2846,(R Z7410 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z401 u80 80),Z4496,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 Z1281 90),Z5779,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2224 43),(R (R Z6922 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3103 124),Z7572,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4868 u8 8) u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1467,(R (R Z6238 u16 16) u80 80),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7077,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3506,(R Z7737 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,Z5279,Z1007,Z1007⟩,⟨Z1807,(R Z6580 u94 94),Z1807,Z1807⟩,⟨(R u124 Z2672 124),(R (R Z7349 u16 16) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4224 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1122,(R (R Z5545 u23 23) u87 87),Z1122,Z1122⟩,⟨Z2050,Z6801,Z2050,Z2050⟩,⟨Z2874,(R Z7435 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4624 u102 102),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1353 90),Z5976,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2241 107),Z6943,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3309 124),Z7609,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4946,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u62 Z1523 62),(R (R Z6284 u16 16) u80 80),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u49 Z2495 49),(R Z7166 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3575,(R Z7788 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,Z5368,Z1029,Z1029⟩,⟨Z1866,Z6648,Z1866,Z1866⟩,⟨Z2731,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z287 78),Z4344,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1212,Z5653,Z1212,Z1212⟩,⟨Z2085,(R Z6828 u64 64),Z2085,Z2085⟩,⟨(R u49 Z2902 49),Z7468,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4773 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1395,Z6052,Z1395,Z1395⟩,⟨(R u107 Z2277 107),(R Z6992 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3359,Z7648,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1601,Z6336,Z1601,Z1601⟩,⟨(R u113 Z2521 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3637,Z7827,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3982 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1067,(R (R Z5427 u23 23) u87 87),Z1067,Z1067⟩,⟨Z1890,(R Z6730 u64 64),Z1890,Z1890⟩,⟨Z2787,(R (R Z7385 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z348,(R (R Z4400 u23 23) u87 87),Z348,Z348⟩,⟨Z1244,Z5710,Z1244,Z1244⟩,⟨Z2155,Z6870,Z2155,Z2155⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7511 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z589,(R (R (R Z4814 u8 8) u23 23) u87 87),Z589,Z589⟩,⟨(R u90 Z1442 90),Z6124,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2325 109),Z7027,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,Z7675,Z3460,Z3460⟩⟩,⟨⟨Z944,(R (R Z5194 u23 23) u87 87),Z944,Z944⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6416 u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z962 u23 23),Z5211,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1669,Z6436,Z1669,Z1669⟩,⟨Z2575,(R (R Z7321 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z173,(R Z4001 u8 8),Z173,Z173⟩,⟨(R Z1089 u87 87),(R Z5473 u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1944,(R (R Z6765 u16 16) u80 80),Z1944,Z1944⟩,⟨(R Z2810 u23 23),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z380,(R (R Z4406 u23 23) u87 87),Z380,Z380⟩,⟨(R Z1249 u87 87),Z5720,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2201,Z6878,Z2201,Z2201⟩,⟨(R u124 Z3087 124),(R Z7533 u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z605,(R (R (R Z4820 u8 8) u23 23) u87 87),Z605,Z605⟩,⟨(R u124 Z1448 124),Z6148,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2330 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3488,(R Z7681 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,Z5253,Z996,Z996⟩,⟨Z1749,Z6488,Z1749,Z1749⟩,⟨(R Z2650 u60 60),(R (R Z7337 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z194,(R Z4092 u102 102),Z194,Z194⟩,⟨Z1106,(R (R Z5528 u23 23) u87 87),Z1106,Z1106⟩,⟨(R Z2017 u47 47),(R Z6784 u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2856,Z7417,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z414 1),Z4556,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1292,Z5798,Z1292,Z1292⟩,⟨(R u107 Z2229 107),(R (R Z6929 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z3176 62),Z7584,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4879 u8 8) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1483,(R (R Z6248 u16 16) u80 80),Z1483,Z1483⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7111,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3525,(R Z7773 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,(R (R Z5329 u23 23) u87 87),Z1018,Z1018⟩,⟨(R u107 Z1828 107),(R Z6596 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),(R (R Z7355 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4280,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1131,(R (R Z5554 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2057,Z6811,Z2057,Z2057⟩,⟨Z2879,(R Z7453 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u90 Z499 90),Z4680,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z6000,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2247 43),Z6959,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3323,Z7618,Z3323,Z3323⟩⟩,⟨⟨Z767,(R Z4958 u102 102),Z767,Z767⟩,⟨Z1573,Z6296,Z1573,Z1573⟩,⟨(R u113 Z2508 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3601,Z7797,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,Z5376,Z1036,Z1036⟩,⟨Z1876,Z6684,Z1876,Z1876⟩,⟨(R u62 Z2751 62),(R (R Z7372 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z318,(R (R Z4376 u23 23) u87 87),Z318,Z318⟩,⟨(R Z1223 u23 23),Z5665,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z2096 u102 102),(R Z6849 u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u62 Z2963 62),Z7475,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4788 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1410,Z6072,Z1410,Z1410⟩,⟨(R u45 Z2308 45),(R Z7003 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3380,(R Z7656 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z905 u26 26),Z5003,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1621 u127 127),Z6364,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2526 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3653,(R Z7836 u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u87 87),(R (R Z5225 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6452,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2591 49),(R (R Z7325 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z179,(R (R Z4020 u8 8) u102 102),Z179,Z179⟩,⟨(R Z1094 u87 87),(R Z5481 u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1956,(R (R Z6769 u16 16) u80 80),Z1956,Z1956⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z386,Z4474,Z386,Z386⟩,⟨Z1254,Z5739,Z1254,Z1254⟩,⟨Z2206,(R Z6892 u94 94),Z2206,Z2206⟩,⟨(R u124 Z3095 124),Z7541,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z615,(R (R Z4841 u8 8) u102 102),Z615,Z615⟩,⟨(R u124 (R u90 Z1452 90) 124),Z6184,(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3495,(R Z7688 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,Z5262,Z1000,Z1000⟩,⟨Z1772,(R Z6536 u94 94),Z1772,Z1772⟩,⟨(R Z2654 u60 60),(R (R Z7341 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4200 u23 23) u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1110,(R (R Z5535 u23 23) u87 87),Z1110,Z1110⟩,⟨Z2032,Z6789,Z2032,Z2032⟩,⟨(R Z2866 u64 64),Z7424,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨(R u90 Z1337 90),(R Z5828 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2234 107),Z6934,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7598 u94 94),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4923 u23 23) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1507,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1507,Z1507⟩,⟨(R Z2483 u80 80),(R Z7140 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3547,(R Z7779 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1022,(R (R Z5333 u23 23) u87 87),Z1022,Z1022⟩,⟨Z1853,Z6612,Z1853,Z1853⟩,⟨(R u113 Z2712 113),(R (R Z7359 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4321,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1140,(R (R (R Z5561 u23 23) u87 87) u102 102),Z1140,Z1140⟩,⟨Z2066,(R Z6817 u64 64),Z2066,Z2066⟩,⟨Z2883,(R Z7457 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z4737 u8 8) u23 23) u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1365,Z6024,Z1365,Z1365⟩,⟨(R u107 Z2270 107),Z6967,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3328,Z7627,Z3328,Z3328⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4970 u23 23) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u63 Z1579 63),Z6312,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2512 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,Z7809,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1040,(R (R Z5420 u23 23) u87 87),Z1040,Z1040⟩,⟨Z1882,(R Z6700 u64 64),Z1882,Z1882⟩,⟨Z2773,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z330,(R (R Z4385 u23 23) u87 87),Z330,Z330⟩,⟨(R Z1227 u8 8),Z5675,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2100,(R Z6853 u94 94),Z2100,Z2100⟩,⟨(R u124 (R u90 Z2988 90) 124),Z7480,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨Z565,(R Z4795 u8 8),Z565,Z565⟩,⟨Z1421,Z6088,Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R Z7008 u64 64) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3412,(R Z7666 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z920 90),Z5015,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1625,Z6380,Z1625,Z1625⟩,⟨(R u49 Z2530 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3672,Z7843,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z988 u87 87),(R (R Z5229 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6460 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z186,Z4060,Z186,Z186⟩,⟨Z1098,Z5490,Z1098,Z1098⟩,⟨Z1964,(R (R Z6774 u16 16) u80 80),Z1964,Z1964⟩,⟨Z2841,Z7403,Z2841,Z2841⟩⟩,⟨⟨Z395,Z4490,Z395,Z395⟩,⟨(R Z1276 u26 26),Z5768,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2217 43),(R (R Z6918 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3100 124),Z7568,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4851 u8 8) u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u124 Z1458 124),Z6216,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3501,Z7709,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z5271,Z1004,Z1004⟩,⟨Z1781,(R Z6568 u64 64),Z1781,Z1781⟩,⟨Z2667,(R (R Z7345 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z4212,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R (R Z5542 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2047,Z6796,Z2047,Z2047⟩,⟨Z2870,Z7429,Z2870,Z2870⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4599,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1347 90),Z5964,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2238 107),Z6940,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7602 u94 94),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4942,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1516 u94 94),(R (R Z6276 u16 16) u80 80),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2490 49),Z7154,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3559,(R Z7784 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1026,Z5364,Z1026,Z1026⟩,⟨Z1862,(R Z6626 u64 64),Z1862,Z1862⟩,⟨(R u113 Z2720 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4333,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1146 u94 94),(R (R Z5572 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2082,Z6823,Z2082,Z2082⟩,⟨Z2887,Z7464,Z2887,Z2887⟩⟩,⟨⟨(R u43 Z522 43),(R Z4768 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1388,(R (R Z6040 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6978,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3353,(R Z7643 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4974 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1588 63),Z6328,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2517 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z156,Z3926,Z156,Z156⟩,⟨(R Z1063 u23 23),(R (R Z5424 u23 23) u87 87),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1887,(R Z6722 u94 94),Z1887,Z1887⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z341,(R (R (R Z4392 u23 23) u87 87) u102 102),Z341,Z341⟩,⟨Z1241,Z5693,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6860,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7487 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4805 u8 8) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1437 u26 26) u60 60),(R (R Z6108 u16 16) u80 80),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u109 Z2321 109),Z7018,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,(R Z7672 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u90 Z927 90),Z5024,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1636,(R Z6400 u64 64),Z1636,Z1636⟩,⟨(R u113 Z2551 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3682,(R Z7852 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5248,Z992,Z992⟩,⟨Z1731,Z6476,Z1731,Z1731⟩,⟨Z2626,(R (R Z7333 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z190,Z4074,Z190,Z190⟩,⟨Z1102,(R (R (R Z5524 u23 23) u87 87) u102 102),Z1102,Z1102⟩,⟨Z1969,Z6779,Z1969,Z1969⟩,⟨Z2847,Z7411,Z2847,Z2847⟩⟩,⟨⟨Z402,Z4498,Z402,Z402⟩,⟨(R u90 Z1283 90),(R Z5789 u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (R Z6923 u16 16) u80 80) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u124 Z3104 124),Z7573,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4871 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1468,(R (R Z6240 u16 16) u80 80),Z1468,Z1468⟩,⟨Z2435,Z7078,Z2435,Z2435⟩,⟨Z3517,(R (R Z7740 u64 64) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z5288 u102 102),Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R Z6584 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2673,(R (R Z7350 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z4236,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1124,(R (R Z5546 u23 23) u87 87),Z1124,Z1124⟩,⟨Z2051,Z6802,Z2051,Z2051⟩,⟨Z2875,(R Z7444 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z492 78),(R Z4632 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5980,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2242,(R Z6945 u64 64),Z2242,Z2242⟩,⟨Z3310,(R Z7611 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z724,Z4947,Z724,Z724⟩,⟨(R u62 Z1528 62),(R (R Z6288 u16 16) u80 80),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2496 49),Z7167,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3582,(R (R Z7790 u64 64) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,Z5369,Z1030,Z1030⟩,⟨Z1869,Z6660,Z1869,Z1869⟩,⟨Z2734,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z290 78),Z4353,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1214,Z5654,Z1214,Z1214⟩,⟨Z2092,(R Z6839 u94 94),Z2092,Z2092⟩,⟨(R u113 Z2928 113),Z7469,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4774 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,Z6056,Z1397,Z1397⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6997,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3372,(R Z7652 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4993,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z6340,Z1604,Z1604⟩,⟨Z2522,(R (R Z7299 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3639,(R Z7829 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z165,(R Z3984 u8 8),Z165,Z165⟩,⟨Z1076,Z5455,Z1076,Z1076⟩,⟨(R u45 Z1892 45),Z6736,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u63 Z2789 63),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4401 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1245,Z5711,Z1245,Z1245⟩,⟨Z2175,(R Z6873 u64 64),Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z7526,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4815 u8 8) u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 (R u90 Z1443 90) 124),Z6132,(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨(R u109 Z2326 109),(R Z7030 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7676,Z3462,Z3462⟩⟩,⟨⟨Z945,Z5198,Z945,Z945⟩,⟨(R (R Z1651 u16 16) u64 64),Z6420,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z5218,Z970,Z970⟩,⟨(R (R Z1672 u80 80) u94 94),Z6440,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2576 49),(R (R Z7322 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,(R Z4004 u8 8),Z174,Z174⟩,⟨(R Z1090 u87 87),Z5474,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1949,(R (R Z6766 u16 16) u80 80),Z1949,Z1949⟩,⟨(R Z2834 u127 127),(R (R Z7392 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z382,(R (R Z4408 u23 23) u87 87),Z382,Z382⟩,⟨(R Z1250 u87 87),(R Z5727 u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2202,(R Z6880 u64 64),Z2202,Z2202⟩,⟨(R u124 Z3089 124),(R Z7534 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4821 u8 8) u23 23) u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),Z6152,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2331 45),(R (R Z7055 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,Z7682,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨Z997,Z5258,Z997,Z997⟩,⟨Z1754,(R Z6492 u64 64),Z1754,Z1754⟩,⟨Z2651,(R (R Z7338 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z4104,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R (R Z5532 u23 23) u87 87),Z1107,Z1107⟩,⟨(R Z2018 u47 47),Z6785,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2859,Z7418,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),(R Z4560 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1306,Z5807,Z1306,Z1306⟩,⟨(R u107 Z2230 107),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7588 u94 94),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4884 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1490 u61 61),(R (R Z6252 u16 16) u80 80),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7114,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3528,(R (R Z7775 u64 64) u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R (R Z5330 u23 23) u87 87),Z1019,Z1019⟩,⟨Z1837,(R (R Z6598 u64 64) u94 94),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R (R Z7356 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4284 u102 102),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1133,(R (R Z5555 u23 23) u87 87),Z1133,Z1133⟩,⟨Z2060,Z6812,Z2060,Z2060⟩,⟨Z2880,(R Z7454 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u90 Z501 90),Z4696,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1360,Z6008,Z1360,Z1360⟩,⟨(R u43 Z2249 43),Z6961,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3324,Z7619,Z3324,Z3324⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4967 u23 23) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1575,Z6300,Z1575,Z1575⟩,⟨(R u113 Z2509 113),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3602,Z7798,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z5377,Z1037,Z1037⟩,⟨Z1879,(R Z6688 u64 64),Z1879,Z1879⟩,⟨(R u62 Z2754 62),(R (R Z7373 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z4378 u23 23) u87 87),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5666,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R Z2097 u102 102),(R Z6850 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R (R Z2970 u26 26) u60 60),Z7476,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4789 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1411,Z6076,Z1411,Z1411⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7004 u94 94),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3382,(R Z7657 u94 94),Z3382,Z3382⟩⟩,⟨⟨Z906,Z5006,Z906,Z906⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6368 u94 94),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2527 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3654,Z7837,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z984 u87 87),(R (R Z5226 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1677 u80 80) u94 94),Z6454,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,(R Z4032 u8 8),Z182,Z182⟩,⟨Z1095,(R Z5483 u102 102),Z1095,Z1095⟩,⟨Z1959,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1959,Z1959⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z389,Z4478,Z389,Z389⟩,⟨Z1266,Z5757,Z1266,Z1266⟩,⟨(R u43 Z2212 43),Z6897,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3096 124),(R Z7545 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4842 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1453 90),Z6188,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7062 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3496,(R Z7701 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,Z5263,Z1001,Z1001⟩,⟨(R Z1778 u102 102),Z6540,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u124 Z2659 124),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4206,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1111,(R (R Z5536 u23 23) u87 87),Z1111,Z1111⟩,⟨Z2043,Z6790,Z2043,Z2043⟩,⟨Z2867,(R Z7425 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z463,(R Z4592 u102 102),Z463,Z463⟩,⟨(R u90 Z1341 90),Z5843,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2235 107),Z6936,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7599 u94 94),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),Z4925,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1513 u94 94),(R (R (R Z6260 u16 16) u80 80) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2484 u80 80),(R Z7141 u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3551,(R (R Z7781 u64 64) u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5335 u23 23) u87 87),Z1023,Z1023⟩,⟨Z1856,Z6616,Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4324,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1142 u94 94),(R (R (R Z5562 u23 23) u87 87) u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2072 u8 8),Z6819,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2884,(R Z7458 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u90 Z505 90),(R Z4739 u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1371,(R Z6028 u64 64),Z1371,Z1371⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6970 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3339,(R Z7629 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z830,(R (R (R Z4971 u23 23) u87 87) u102 102),Z830,Z830⟩,⟨(R u63 Z1582 63),(R Z6314 u94 94),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2513 113),Z7232,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3616,(R Z7811 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z3910,Z139,Z139⟩,⟨Z1041,(R (R Z5421 u23 23) u87 87),Z1041,Z1041⟩,⟨Z1884,(R Z6708 u64 64),Z1884,Z1884⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7377 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z331,(R (R Z4386 u23 23) u87 87),Z331,Z331⟩,⟨Z1238,(R Z5680 u102 102),Z1238,Z1238⟩,⟨(R Z2101 u102 102),(R (R Z6855 u64 64) u94 94),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2999,(R Z7482 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z573,(R (R (R Z4799 u8 8) u23 23) u87 87),Z573,Z573⟩,⟨Z1430,Z6092,Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z7012,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,Z7667,Z3417,Z3417⟩⟩,⟨⟨Z921,Z5016,Z921,Z921⟩,⟨Z1626,Z6384,Z1626,Z1626⟩,⟨(R u49 Z2531 49),(R (R Z7309 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3675,(R Z7847 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5230 u23 23) u87 87),Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6464,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z187,Z4064,Z187,Z187⟩,⟨Z1099,(R (R Z5521 u23 23) u87 87),Z1099,Z1099⟩,⟨Z1965,(R (R Z6775 u16 16) u80 80),Z1965,Z1965⟩,⟨Z2843,Z7406,Z2843,Z2843⟩⟩,⟨⟨Z398,Z4492,Z398,Z398⟩,⟨(R Z1278 u26 26),Z5774,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2218 43),(R (R Z6919 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3101 124),(R Z7569 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4855 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u124 Z1459 124),Z6220,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7070,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3503,(R Z7733 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z5272,Z1005,Z1005⟩,⟨(R Z1782 u102 102),(R Z6572 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u124 Z2669 124),(R (R Z7347 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4216,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1115,(R (R (R Z5543 u23 23) u87 87) u102 102),Z1115,Z1115⟩,⟨Z2048,(R Z6797 u94 94),Z2048,Z2048⟩,⟨Z2871,Z7430,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z486 78),Z4604,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1348 90),(R (R Z5968 u16 16) u80 80),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2239 107),Z6941,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3307 124),(R (R Z7604 u64 64) u94 94),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4943,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R Z1517 u94 94),(R (R Z6278 u16 16) u80 80),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2491 49),(R Z7157 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3560,(R (R Z7786 u64 64) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,(R Z5365 u102 102),Z1027,Z1027⟩,⟨Z1863,(R Z6628 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2725 113),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4337 u102 102),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1147 u94 94),(R (R Z5573 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2083,Z6824,Z2083,Z2083⟩,⟨Z2889,Z7465,Z2889,Z2889⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4770 u8 8) u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1391,Z6044,Z1391,Z1391⟩,⟨(R u107 Z2275 107),Z6979,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3355,Z7645,Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4975 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 Z1591 63),Z6332,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2518 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R Z7822 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,(R Z3973 u8 8),Z161,Z161⟩,⟨(R Z1064 u23 23),(R (R Z5425 u23 23) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1888,Z6724,Z1888,Z1888⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7383 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z344,(R (R Z4396 u23 23) u87 87),Z344,Z344⟩,⟨Z1242,Z5708,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6865,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7502,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4806 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1440 90),Z6112,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2323 109),(R Z7021 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,Z7673,Z3434,Z3434⟩⟩,⟨⟨Z932,(R Z5031 u102 102),Z932,Z932⟩,⟨(R (R Z1648 u16 16) u64 64),Z6404,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z5249,Z993,Z993⟩,⟨Z1742,Z6478,Z1742,Z1742⟩,⟨Z2628,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z191,Z4076,Z191,Z191⟩,⟨Z1103,(R (R Z5525 u23 23) u87 87),Z1103,Z1103⟩,⟨Z2006,Z6780,Z2006,Z2006⟩,⟨Z2850,Z7413,Z2850,Z2850⟩⟩,⟨⟨(R Z403 u80 80),Z4500,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1284 90),(R Z5791 u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2226 107),(R (R Z6926 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),Z7574,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4872 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1471,(R (R Z6242 u16 16) u80 80),Z1471,Z1471⟩,⟨(R (R Z2456 u47 47) u64 64),Z7079,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3519,(R Z7753 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z5294,Z1009,Z1009⟩,⟨(R u107 Z1818 107),(R Z6586 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2674 124),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z244,Z4240,Z244,Z244⟩,⟨Z1125,(R (R Z5547 u23 23) u87 87),Z1125,Z1125⟩,⟨Z2052,(R Z6805 u64 64),Z2052,Z2052⟩,⟨Z2876,Z7446,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z496 78),(R Z4636 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5984,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2243 43),Z6947,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7612,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4952 u23 23) u87 87),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u62 Z1534 62),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2505 49),(R Z7171 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3585,(R Z7791 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5373,Z1031,Z1031⟩,⟨Z1870,Z6664,Z1870,Z1870⟩,⟨(R u62 Z2748 62),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z296 u102 102),Z4354,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1216,(R Z5655 u102 102),Z1216,Z1216⟩,⟨Z2093,Z6843,Z2093,Z2093⟩,⟨Z2942,Z7470,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z548 107),(R Z4775 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1407,Z6064,Z1407,Z1407⟩,⟨(R u45 Z2299 45),(R Z7000 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R Z7653 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4994 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1610,(R Z6348 u64 64),Z1610,Z1610⟩,⟨(R u49 Z2523 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3641,(R Z7832 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3986 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1077,(R Z5456 u102 102),Z1077,Z1077⟩,⟨(R u45 Z1898 45),(R Z6739 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u63 Z2795 63),(R (R Z7388 u16 16) u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4402 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1246,Z5713,Z1246,Z1246⟩,⟨Z2176,Z6874,Z2176,Z2176⟩,⟨(R u107 Z3045 107),(R Z7530 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4816 u8 8) u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1444,(R Z6136 u94 94),Z1444,Z1444⟩,⟨(R u109 Z2327 109),Z7031,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3464,(R Z7677 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R Z958 u23 23),Z5199,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1656,Z6424,Z1656,Z1656⟩,⟨(R u113 Z2556 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25181 ok25181)
