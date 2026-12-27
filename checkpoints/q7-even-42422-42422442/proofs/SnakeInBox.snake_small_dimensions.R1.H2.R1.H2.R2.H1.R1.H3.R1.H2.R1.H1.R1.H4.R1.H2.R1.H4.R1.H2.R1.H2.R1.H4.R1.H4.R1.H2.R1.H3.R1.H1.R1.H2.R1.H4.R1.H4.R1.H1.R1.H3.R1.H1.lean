import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s27647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 101716705222823) (lf 8265069192104676802624) (lf 101716705222823) (lf 101716705222823)) (node (lf 15772262603) (lf 855760899175579660) (lf 15772262603) (lf 15772262603)) (lf 16040960235)) (node (node (lf 110511187370117) (lf 927825091356901400) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282388627) (lf 950360685840629772) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 828755800662409258) (lf 7583965257) (lf 7583965257)) (lf 7852679219)) (node (node (lf 1253525) (lf 9150485867354883948574) (lf 1253525) (lf 1253525)) (node (lf 136901614297257) (lf 1044951124375568440) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272265) (lf 828752495416639524) (lf 15101272265) (lf 15101272265)) (lf 3195139)) (node (node (lf 1302559) (lf 1117002666804314158) (lf 1302559) (lf 1302559)) (node (lf 12953460897) (lf 8560117987306438590472) (lf 12953460897) (lf 12953460897)) (node (lf 7852564517) (lf 107763951239228) (lf 7852564517) (lf 7852564517)) (lf 3522881))) (node (node (node (lf 1597587) (lf 109964249595950) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 113263120072776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 1071944681774759950) (lf 114912724082829) (lf 114912724082829)) (lf 131957302051044)) (node (node (lf 13624270987) (lf 9150449835259330035736) (lf 13624270987) (lf 13624270987)) (node (lf 101167016476820) (lf 116009483894820) (lf 101167016476820) (lf 101167016476820)) (node (lf 1745107) (lf 129754184548460) (lf 1745107) (lf 1745107)) (lf 16443547861)) (node (node (lf 10671546515) (lf 9150404808059149271080) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610995) (lf 1099009165123027054) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056347) (lf 765703200144965670) (lf 2056347) (lf 2056347)) (lf 3440913)) (node (node (lf 12953329823) (lf 102266795671606) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853765) (lf 8707908112678497615880) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1071986465498316908) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 11074117765) (lf 13423108168) (lf 11074117765) (lf 11074117765)) (node (lf 4093992973) (lf 116562057658446) (lf 4093992973) (lf 4093992973)) (node (lf 100949364644900102929465358) (lf 936826793187835918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192058063)) (node (node (lf 113810124955783) (lf 9150666008041444212760) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407757334) (lf 116009617293350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 130852622024764) (lf 729159) (lf 729159)) (lf 13872496543862660726840)) (node (node (lf 88520954912905) (lf 8265069178910537269288) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244511) (lf 1044923083607834632) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101206689) (lf 882802295396925482) (lf 15101206689) (lf 15101206689)) (lf 3522847)) (node (node (lf 11342749829) (lf 136351656640566) (lf 11342749829) (lf 11342749829)) (node (lf 1646665) (lf 936836692819181580) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1071986461069115452) (lf 66527500509225) (lf 66527500509225)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 7379409281792660979736) (lf 11208351879) (lf 11208351879)) (node (lf 11142328842320922066958) (lf 950352988990685192) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843434573) (lf 936845489449074708) (lf 62127843434573) (lf 62127843434573)) (lf 132507192107185)) (node (node (lf 3422724115) (lf 7084369466302363254814) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 116010826203192) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108004269683425430) (lf 792727003911766052) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2056383)) (node (node (lf 1269899) (lf 12214255662) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 8560036922513145774088) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 8707718980185845383210) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 1035927981061849222) (lf 8265096210403906191418) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 765688906493804556) (lf 114912455598217) (lf 114912455598217)) (lf 136904835899561) (lf 3178869)))) (node (node (node (node (lf 1106053) (lf 107212987285534) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 116561118134336) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 1071933684510588940) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846282987)) (node (node (lf 900803497552822404) (lf 7084369463003828371480) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16308920467) (lf 1044951121422778380) (lf 16308920467) (lf 16308920467)) (node (lf 132505178595533) (lf 936842191719497770) (lf 132505178595533) (lf 132505178595533)) (lf 9224480056519836713138)) (node (node (lf 1220741) (lf 113260301500446) (lf 1220741) (lf 1220741)) (node (lf 12416524441) (lf 127557509644348) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 936838887815741476) (lf 14564270233) (lf 14564270233)) (lf 3318163)) (node (node (lf 10551960982613777367054) (lf 1008919572671741998) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 1062924286098374664) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 130853695766588) (lf 15638241477) (lf 15638241477)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 1597486) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 123158724870216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323589) (lf 8707601871202370748430) (lf 130306155323589) (lf 130306155323589)) (lf 131957302001868)) (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (node (lf 134152365310100) (lf 14161281084) (lf 134152365310100) (lf 134152365310100)) (node (lf 1744981) (lf 97867272781874) (lf 1744981) (lf 1744981)) (lf 2040055)) (node (node (lf 12282159239) (lf 8264979106917989695528) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 7674476113383164837896) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 1062946280223637542) (lf 6241820749) (lf 6241820749)) (lf 3195157)) (node (node (lf 15101075617) (lf 105565330604086) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 639588116927201292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 8781587025672157134898) (lf 16577798375) (lf 16577798375)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 13826023502) (lf 13221798021) (lf 13221798021)) (node (lf 7315365925) (lf 131955220676686) (lf 7315365925) (lf 7315365925)) (node (lf 131405666967751) (lf 7674701296663068655630) (lf 131405666967751) (lf 131405666967751)) (lf 1080995317913796814)) (node (node (lf 113260302033034) (lf 6862945487022662680606) (lf 113260302033034) (lf 113260302033034)) (node (lf 135802102669479) (lf 116010289283114) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 1062953976402378814) (lf 974871) (lf 974871)) (lf 16712114409)) (node (node (lf 101715631349897) (lf 9150539916047970631720) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576148527) (lf 6272631650169745866760) (lf 34638576148527) (lf 34638576148527)) (node (lf 942183) (lf 1071953479746830378) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 56628540203047) (lf 105565599039546) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745221) (lf 6272631652368769122316) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 8560226103384309628990) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 8264852997332330070040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12886352040) (lf 116007604027400) (lf 12886352040) (lf 12886352040)) (node (lf 5436465225) (lf 96768030408740) (lf 5436465225) (lf 5436465225)) (lf 16175177961)) (node (node (lf 7748434236364146507923) (lf 7084387480700872769566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 116012436815952) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 7674611236765148987428) (lf 8120901717) (lf 8120901717)) (lf 137455464202430)) (node (node (lf 12550660251) (lf 954865381221548078) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047702584) (lf 7674611221371986198536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 8707800044979138199594) (lf 1990851) (lf 1990851)) (lf 3211577)) (node (node (lf 57727112241189) (lf 123157785346106) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 828759097855115276) (lf 119311039013001) (lf 119311039013001)) (lf 132506789159081) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 13087522846) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 131954281152576) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 8707908114877520871436) (lf 59928820162573) (lf 59928820162573)) (lf 15772246187)) (node (node (lf 1138699) (lf 7084387477402337886232) (lf 1138699) (lf 1138699)) (node (lf 12416606357) (lf 950352989393338382) (lf 12416606357) (lf 12416606357)) (node (lf 132505178579145) (lf 1098971778305130538) (lf 132505178579145) (lf 132505178579145)) (lf 13724918087124272316500)) (node (node (lf 1237015) (lf 131951999451166) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 950373883738456132) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 8707718976887310499876) (lf 761883) (lf 761883)) (lf 3514795)) (node (node (lf 105014166282383) (lf 14227767342) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412161093) (lf 8560145008904202862600) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 936856486444400708) (lf 15906676901) (lf 15906676901)) (lf 3408201))) (node (node (node (lf 2483200005) (lf 864793393975787578) (lf 2483200005) (lf 2483200005)) (node (lf 102266058326154) (lf 8265069198701746569292) (lf 102266058326154) (lf 102266058326154)) (node (lf 1062963875027697860) (lf 765690006005432334) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 13503521126143666995246)) (node (node (lf 112159649513604) (lf 112160387203096) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772796967) (lf 129756533358700) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 936849888300892216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880247)) (node (node (lf 10330573011789929414664) (lf 9150449844055423057960) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998013082) (lf 720657313366704136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 882796790993616934) (lf 1843297) (lf 1843297)) (lf 3473689)) (node (node (lf 352291) (lf 8265069186607118663734) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 666609714691473420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 1044942872669356092) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 9150666041026793046100) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 765699907515662356) (lf 131405532717199) (lf 131405532717199)) (lf 62129856913489)) (node (node (lf 5435940877) (lf 8855193846986918133790) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651925142) (lf 950363986388828202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 1044949473497514064) (lf 2023641) (lf 2023641)) (lf 9187586568371679461560)) (node (node (lf 7969714099905612644488) (lf 136350717116456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732417495893935570990) (lf 7231862342004387381256) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1892581) (lf 828755793951522858) (lf 1892581) (lf 1892581)) (lf 3260711)) (node (node (lf 88859811120685952352403462) (lf 9150485882748046737466) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135164195684672269221896) (lf 7010501415318493364236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 9003074065242245660740) (lf 132506789404873) (lf 132506789404873)) (lf 3244399))) (node (node (node (lf 2751668233) (lf 7084306412609045069848) (lf 2751668233) (lf 2751668233)) (node (lf 131954281685160) (lf 1044951121154342920) (lf 131954281685160) (lf 131954281685160)) (node (lf 53331750395977) (lf 765703206855852070) (lf 53331750395977) (lf 53331750395977)) (lf 16175177905)) (node (node (lf 10182981044251920580612) (lf 9150422816960100646942) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308769138242404392) (lf 130856045117550) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288921) (lf 828759099465728036) (lf 6510288921) (lf 6510288921)) (lf 1974497)) (node (node (lf 10805797005) (lf 12482723886) (lf 10805797005) (lf 10805797005)) (node (lf 175926223011896) (lf 882802293115224072) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 855781797546934322) (lf 7315726437) (lf 7315726437)) (lf 3244349)) (node (node (lf 31338833158153) (lf 7600959383852160712768) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 936845488912203788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855486620552901755048) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 1008898686447255592) (lf 1597575) (lf 1597575)) (node (lf 128105521225897) (lf 8265060189303468556360) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114947084) (lf 87970460172302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13429734148749317144652)) (node (node (lf 11476770955) (lf 8264979098121896673304) (lf 11476770955) (lf 11476770955)) (node (lf 12416491669) (lf 950352989795991572) (lf 12416491669) (lf 12416491669)) (node (lf 1080987069898670284) (lf 104465417109566) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16443662549)) (node (node (lf 10268893331) (lf 1008898681950552104) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 1062965524495695952) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 8707800041680603316260) (lf 2056403) (lf 2056403)) (lf 3293449)) (node (node (lf 855771900802187414) (lf 7084387493895012302902) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 97926681115943859833552900) (lf 8560226073697495678984) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 1062963873080770640) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 13087752250) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 8855446073854818779212) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062963875027648652) (lf 936845489046421518) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13503516619794991923246)) (node (node (lf 5301854223) (lf 9150539907251877609496) (lf 5301854223) (lf 5301854223)) (node (lf 93694038668630720082395158) (lf 116009483075620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070630109380) (lf 107762877497404) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2039929)) (node (node (lf 10330573028832560971784) (lf 9150485872852442087464) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 173727132655674) (lf 96767761776648) (lf 173727132655674) (lf 173727132655674)) (node (lf 1585320401457348688) (lf 801737502104109098) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408159)) (node (node (lf 1400995) (lf 8855446061760190873654) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 96767761809420) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 1062963868517138492) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 711652307095502872) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 136354475212896) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 1062937482922655764) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1657386792527921232)) (node (node (lf 149538950201356) (lf 864777994169073694) (lf 149538950201356) (lf 149538950201356)) (node (lf 1515577) (lf 1062965521945559082) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 792724804888477732) (lf 1728663) (lf 1728663)) (lf 16846315707)) (node (node (lf 7969822190145161560200) (lf 918834384642424878) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575583) (lf 792724803009429512) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 936842186350624810) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 819747502366670982) (lf 8265069188806141919290) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 110514274869385) (lf 792724803277864972) (lf 110514274869385) (lf 110514274869385)) (lf 128108608430249) (lf 3441009))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289920815357227327522) (lf 950350790235832332) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510223437) (lf 1062940782262845478) (lf 6510223437) (lf 6510223437)) (lf 132506789224625)) (node (node (lf 10268876947) (lf 8265006123018195828766) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 1044951123972915250) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 936845490522816548) (lf 15101272277) (lf 15101272277)) (lf 16712081601)) (node (node (lf 10738679956) (lf 1116998268757737518) (lf 10738679956) (lf 10738679956)) (node (lf 12953575585) (lf 1071953477465128968) (lf 12953575585) (lf 12953575585)) (node (lf 7852630117) (lf 882806693846089784) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 97318121824421) (lf 7600977398250670227520) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443753096) (lf 1098975075497836556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1925227) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 878288798956634136) (lf 155653) (lf 155653)) (node (lf 97318121824393) (lf 8855365002464456196160) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758980235) (lf 936825693676208140) (lf 13758980235) (lf 13758980235)) (lf 16846266603)) (node (node (lf 110512261111941) (lf 1116976278525034520) (lf 110512261111941) (lf 110512261111941)) (node (lf 16308953267) (lf 116007872462860) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 93469226270762) (lf 7584096337) (lf 7584096337)) (lf 16846332147)) (node (node (lf 14295441557) (lf 109961766567966) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 1062965522885083192) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950553) (lf 8560118002699601379364) (lf 16711950553) (lf 16711950553)) (lf 3219847)) (node (node (lf 10551960965571011592206) (lf 13422362670) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 869299194036617376) (lf 882780298319200264) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778560549) (lf 114361021104188) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 116559171977262) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 8265096218100487585864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871749) (lf 6272631653468280750094) (lf 130305886871749) (lf 130305886871749)) (lf 1080994218402152652)) (node (node (lf 11476885643) (lf 105563317338136) (lf 11476885643) (lf 11476885643)) (node (lf 134152768077988) (lf 116009886548010) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728707) (lf 130853696176238) (lf 1728707) (lf 1728707)) (lf 1117027414004498644)) (node (node (lf 12282159251) (lf 100066832859176) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 720652915320127496) (lf 105015911211163) (lf 105015911211163)) (node (lf 137453047988378) (lf 8707628905994274553894) (lf 137453047988378) (lf 137453047988378)) (lf 3457297)) (node (node (lf 15100813471) (lf 7527136373262611120182) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289221) (lf 6051171644292049518604) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1099008063262589036) (lf 7449927719) (lf 7449927719)) (lf 3539279))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (node (lf 7315365931) (lf 8855446074954330406990) (lf 7315365931) (lf 7315365931)) (node (lf 100949364644900102929432590) (lf 1044913185855340558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194319)) (node (node (lf 86871016292486) (lf 131951596797976) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015777091763) (lf 950367284655325222) (lf 105015777091763) (lf 105015777091763)) (node (lf 729111) (lf 134151156957244) (lf 729111) (lf 729111)) (lf 13872496542763149099064)) (node (node (lf 101715631349909) (lf 8855364989270316662824) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356211759) (lf 1062937482117349384) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709555343520) (lf 936845490925469738) (lf 123709555343520) (lf 123709555343520)) (lf 3178789)) (node (node (lf 15369314469) (lf 7379562422871689527354) (lf 15369314469) (lf 15369314469)) (node (lf 57729259987013) (lf 1044923083876270092) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 1099008059235991612) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 7526983234382605828120) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 116010289004552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465229) (lf 1062946279015677972) (lf 5436465229) (lf 5436465229)) (lf 16175194345)) (node (node (lf 10134659219) (lf 7527091324072197799966) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 14161412156) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 6789167521225479897124) (lf 1777753) (lf 1777753)) (lf 2023663)) (node (node (lf 1532059) (lf 864793387331960878) (lf 1532059) (lf 1532059)) (node (lf 864796144299327646) (lf 792727002032717832) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 7674728333653995716650) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 1384489) (lf 9150539925943575281722) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 7674611223571009454092) (lf 128107668906181) (lf 128107668906181)) (lf 128108474212521) (lf 3195253)))) (node (node (node (node (lf 1138821) (lf 1008913529518686238) (lf 1138821) (lf 1138821)) (node (lf 101716705222821) (lf 9150593972437638709312) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679437) (lf 8707718963693170966540) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 900812293645844612) (lf 7379517368183718068248) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133602945163411) (lf 1062965519932293132) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573321) (lf 1044928582776586282) (lf 123709085573321) (lf 123709085573321)) (lf 2007157)) (node (node (lf 14295408773) (lf 116558836432926) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 129756532932668) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 1044925280483246116) (lf 16711884953) (lf 16711884953)) (lf 3350935)) (node (node (lf 88521357615247) (lf 1117005965339246638) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630403) (lf 1071931485487333384) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 134152230699068) (lf 15638241445) (lf 15638241445)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 1008913531129298998) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9150666034429723279432) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 792724803412082702) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 630797) (lf 8265060162915189489688) (lf 630797) (lf 630797)) (node (lf 134152767963284) (lf 116011631378500) (lf 134152767963284) (lf 134152767963284)) (node (lf 64327135043605) (lf 855781796473192498) (lf 64327135043605) (lf 64327135043605)) (lf 16712130791)) (node (node (lf 1253401) (lf 9150422822457658785832) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 792711608869699592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794719) (lf 1071953479478394918) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 1008911880453079192) (lf 9150485880549023481910) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 8707502790911056789516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1062950674377441336) (lf 15638257863) (lf 15638257863)) (lf 3424599))) (node (node (node (lf 1105927) (lf 14228414548) (lf 1105927) (lf 1105927)) (node (lf 7315169293) (lf 136353267253326) (lf 7315169293) (lf 7315169293)) (node (lf 114912858267791) (lf 8707718964792682594318) (lf 114912858267791) (lf 114912858267791)) (lf 1974385)) (node (node (lf 113260302033030) (lf 7084306415907579953182) (lf 113260302033030) (lf 113260302033030)) (node (lf 105015642841255) (lf 950357389318963242) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 1071961175657136190) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712114393)) (node (node (lf 119307817394313) (lf 116559507521576) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148511) (lf 792723703497785352) (lf 34638576148511) (lf 34638576148511)) (node (lf 942187) (lf 1098975077511102506) (lf 942187) (lf 942187)) (lf 3326245)) (node (node (lf 88859811120685952419553314) (lf 7600959380553625829434) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 792723703766220812) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 8781587032269226901566) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342697))) (node (node (node (lf 1122313) (lf 9150296712871999160344) (lf 1122313) (lf 1122313)) (node (lf 131954281685160) (lf 936823494854443016) (lf 131954281685160) (lf 131954281685160)) (node (lf 62128917192783) (lf 90170691387428) (lf 62128917192783) (lf 62128917192783)) (lf 132507057856721)) (node (node (lf 1220629) (lf 7527109338470707314718) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 114361021227088) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385241) (lf 8560054952304818077732) (lf 5973385241) (lf 5973385241)) (lf 2040049)) (node (node (lf 12550627475) (lf 1008908577555300398) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047702584) (lf 8560054936911655288840) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 8707908131370195288106) (lf 1990819) (lf 1990819)) (lf 3277113)) (node (node (lf 31338833174537) (lf 9150666026733141884986) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 96766418976780) (lf 128107132035209) (lf 128107132035209)) (lf 136904835670185) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 92369915854888) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 136352327729216) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 8781713105571002810380) (lf 59928551661581) (lf 59928551661581)) (lf 9224444023324234301610)) (node (node (lf 2885804043) (lf 7379535382582227583000) (lf 2885804043) (lf 2885804043)) (node (lf 12013838485) (lf 116010289053710) (lf 12013838485) (lf 12013838485)) (node (lf 132506252353737) (lf 97868347342898) (lf 132506252353737) (lf 132506252353737)) (lf 1675403390463279188)) (node (node (lf 2080579607) (lf 136350046027806) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399027) (lf 1044951125180874820) (lf 34638710399027) (lf 34638710399027)) (node (lf 680011) (lf 7674728330355460833316) (lf 680011) (lf 680011)) (lf 3547567)) (node (node (lf 105014032031887) (lf 15033172014) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042086981) (lf 7674728314962298044424) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 1044942877501489220) (lf 16443547845) (lf 16443547845)) (lf 3424585))) (node (node (node (lf 4630683653) (lf 878307492936286266) (lf 4630683653) (lf 4630683653)) (node (lf 128655344099490) (lf 8855365009061525962828) (lf 128655344099490) (lf 128655344099490)) (node (lf 936861435992506508) (lf 7674611224670521081870) (lf 936861435992506508) (lf 936861435992506508)) (lf 110620845065368920025317422)) (node (node (lf 1171471) (lf 113259898847256) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 130856044986478) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771141) (lf 1062950677867495480) (lf 134704738771141) (lf 134704738771141)) (lf 2023655)) (node (node (lf 10330573028832560988180) (lf 105564391079976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126002723126591642) (lf 7674512142180183867400) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 936839987327369254) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490073)) (node (node (lf 417827) (lf 113261912113206) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 738678309214519308) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 1062957271447273532) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 131955623329876) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074416656582) (lf 96767761874964) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129722695761)) (node (node (lf 5435940873) (lf 9150341752166807830558) (lf 5435940873) (lf 5435940873)) (node (lf 9076626847213796245654) (lf 950367284923760682) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 1062963872007028816) (lf 1777815) (lf 1777815)) (lf 2056435)) (node (node (lf 7969822190145161576596) (lf 837769590141796398) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575611) (lf 7674584199774221926408) (lf 12953575611) (lf 12953575611)) (node (lf 1925349) (lf 8707691958588081111082) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 100616656707719) (lf 109963645616186) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 7674584201973245181964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 8707908152260916215888) (lf 132506789404841) (lf 132506789404841)) (lf 3285391))) (node (node (node (lf 4899151881) (lf 7822176175558769311768) (lf 4899151881) (lf 4899151881)) (node (lf 131954281685160) (lf 1062965519663857672) (lf 131954281685160) (lf 131954281685160)) (node (lf 62127843418185) (lf 96768164626470) (lf 62127843418185) (lf 62127843418185)) (lf 132507057660081)) (node (node (lf 1243039678052057092) (lf 102265185058846) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11511308765289750265880) (lf 134154580000884) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901705) (lf 96768029589540) (lf 8120901705) (lf 8120901705)) (lf 1974465)) (node (node (lf 10403094669) (lf 918839882200645678) (lf 10403094669) (lf 10403094669)) (node (lf 106115691389105) (lf 936845488643768328) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 936846590839750706) (lf 7852597349) (lf 7852597349)) (lf 3277119)) (node (node (lf 57728185999397) (lf 8265042170506912530496) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 1044931879969292300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150634525732254580904) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 107214597963822) (lf 1204363) (lf 1204363)) (node (lf 128104984289417) (lf 8855355999663247949896) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114897932) (lf 936836692953399310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873101)) (node (node (lf 13624254603) (lf 9150422813661565763608) (lf 13624254603) (lf 13624254603)) (node (lf 16443187365) (lf 116010289102868) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898670280) (lf 107763951992900) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 136905641205973)) (node (node (lf 10671562903) (lf 11274666024) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550600218) (lf 1062977069569114216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728667) (lf 8707908128071660404772) (lf 1728667) (lf 1728667)) (lf 3326217)) (node (node (lf 855771900802187406) (lf 7822257256844736544822) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111747322053) (lf 8707800026287440527368) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1071971072335528016) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 11074084997) (lf 918839888039215168) (lf 11074084997) (lf 11074084997)) (node (lf 4093992997) (lf 123158993305676) (lf 4093992997) (lf 4093992997)) (node (lf 1695823) (lf 1044931880103510030) (lf 1695823) (lf 1695823)) (lf 16175194347)) (node (node (lf 5301985295) (lf 116558433779736) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 1062965521542905892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972894631594852500) (lf 114359947362364) (lf 972894631594852500) (lf 972894631594852500)) (lf 66528306077753)) (node (node (lf 88520954929289) (lf 109962437656616) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 828750301493657608) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 828759099868381226) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440927)) (node (node (lf 1466531) (lf 123157516910646) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 828750301762093068) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 1071971067906097212) (lf 66528037642313) (lf 66528037642313)) (lf 3539297))) (node (node (node (lf 11208302727) (lf 6715326495137909162008) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585063) (lf 136355548954736) (lf 61027123585063) (lf 61027123585063)) (node (lf 1071970524325265550) (lf 792727002838024212) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507192107241)) (node (node (lf 149538950201352) (lf 1008893184392413214) (lf 149538950201352) (lf 149538950201352)) (node (lf 35737953558569) (lf 1071972721200316458) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 6789149506826970382372) (lf 2023623) (lf 2023623)) (lf 16846250171)) (node (node (lf 3959676955) (lf 1008906378532012078) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309471) (lf 6789149491433807593480) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 1044928579018129450) (lf 1925351) (lf 1925351)) (lf 3195187)) (node (node (lf 1035927981128999074) (lf 8855364999165921312826) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455614601) (lf 747674507984289804) (lf 114912455614601) (lf 114912455614601)) (lf 136905372803301) (lf 3457393))) (node (node (node (lf 110511187370119) (lf 837753097467314200) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920813158002606098) (lf 950352989259120652) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7583965261) (lf 1071947981517602854) (lf 7583965261) (lf 7583965261)) (lf 16174948529)) (node (node (lf 1220755) (lf 105563719991326) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 1062965522482430002) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1044931881579905060) (lf 14564368585) (lf 14564368585)) (lf 136355549806784)) (node (node (lf 10738679948) (lf 12885426222) (lf 10738679948) (lf 10738679948)) (node (lf 106115288670369) (lf 7674647250169005228040) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693637) (lf 936849889374634040) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 101716168335525) (lf 8265060184905422045248) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 801717703512834060) (lf 1663051) (lf 1663051)) (lf 7449976939) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 10939990040) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 9150512907644345892928) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772278987) (lf 1044912086343712780) (lf 15772278987) (lf 15772278987)) (lf 15906726091)) (node (node (lf 110512261243017) (lf 10200924184) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550824083) (lf 950367282910494732) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 855777398426681386) (lf 114912858317001) (lf 114912858317001)) (lf 16443662515)) (node (node (lf 10268876933) (lf 8265060166213724373022) (lf 10268876933) (lf 10268876933)) (node (lf 12953526441) (lf 1071972722139840568) (lf 12953526441) (lf 12953526441)) (node (lf 15101272217) (lf 8707691955289546227748) (lf 15101272217) (lf 15101272217)) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 927853678659469358) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 936823494652952584) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 127555160834108) (lf 15906709733) (lf 15906709733)) (lf 3178821))) (node (node (node (lf 1089541) (lf 116561319460910) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 116561655005256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713566560397) (lf 792723703900438542) (lf 112713566560397) (lf 112713566560397)) (lf 131957302051020)) (node (node (lf 13624500363) (lf 7822320290746845429784) (lf 13624500363) (lf 13624500363)) (node (lf 134152768077972) (lf 14161412256) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990867) (lf 134152231059572) (lf 1990867) (lf 1990867)) (lf 8121147447)) (node (node (lf 10671546503) (lf 7084387486198430908456) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 792710509358055432) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 96768163807270) (lf 6510321749) (lf 6510321749)) (lf 3522833)) (node (node (lf 12953329817) (lf 7822284278442500816950) (lf 12953329817) (lf 12953329817)) (node (lf 8412670172896167502018) (lf 6272532573176966791180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 8560226096787239862322) (lf 6912794663) (lf 6912794663)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 13691805772) (lf 11074183301) (lf 11074183301)) (node (lf 7315218445) (lf 123159127523406) (lf 7315218445) (lf 7315218445)) (node (lf 114912858300615) (lf 1062927584633257998) (lf 114912858300615) (lf 114912858300615)) (lf 16040943823)) (node (node (lf 927828394254614662) (lf 136349643374616) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107957927) (lf 1044951123167608870) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 882809991307231294) (lf 974919) (lf 974919)) (lf 16712130805)) (node (node (lf 119307817394325) (lf 113260972589096) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356211743) (lf 1071944681372106760) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 1044931881982558250) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 1026913085091496068) (lf 7822284280641524072506) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874309) (lf 1062937482385784844) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 7674728344649111994430) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 7600770210677578252312) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 950357387037261832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412361) (lf 1062930883168141332) (lf 53331750412361) (lf 53331750412361)) (lf 16175194321)) (node (node (lf 12013707411) (lf 8264961087021922041886) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 116011631509572) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 765702100633337892) (lf 6510288981) (lf 6510288981)) (lf 2023615)) (node (node (lf 10671579283) (lf 900822184887795758) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 765686707470549000) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 8560172049193664806954) (lf 1925315) (lf 1925315)) (lf 3506487)) (node (node (lf 31338833174565) (lf 116560715481146) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 8707628891700623392780) (lf 119310502109321) (lf 119310502109321)) (lf 136905372803273) (lf 3228021)))) (node (node (node (node (lf 1204357) (lf 1080971123556745246) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 123158187999296) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 8707800028486463782924) (lf 59928820162629) (lf 59928820162629)) (lf 16040943787)) (node (node (lf 900812294652502150) (lf 9150404799263056248856) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8929061901273685835922) (lf 1098994316951322636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595529) (lf 1062942981286101034) (lf 132505178595529) (lf 132505178595529)) (lf 66528306045013)) (node (node (lf 1745045) (lf 123155906297886) (lf 1745045) (lf 1745045)) (node (lf 16711622809) (lf 134154579509308) (lf 16711622809) (lf 16711622809)) (node (lf 761931) (lf 1062939679261163556) (lf 761931) (lf 761931)) (lf 3449251)) (node (node (lf 105014166282395) (lf 13825065006) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663171) (lf 7231979435594699227144) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 936853187909517374) (lf 16443613413) (lf 16443613413)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 12215148598) (lf 1409392645) (lf 1409392645)) (node (lf 3959808043) (lf 131954818023496) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 747675607495917582) (lf 130306155323533) (lf 130306155323533)) (lf 62129856700463)) (node (node (lf 13758472331) (lf 8855355973274968883224) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 116012436684880) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 101165807665208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 31337759285257) (lf 102265856147496) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 639585917903945736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 828753594928267302) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 303139) (lf 109963377180726) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 8781289767206029213708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1062953972912341052) (lf 15638257831) (lf 15638257831)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 14228676692) (lf 1006706695) (lf 1006706695)) (node (lf 7315365901) (lf 9150593983432754987092) (lf 7315365901) (lf 7315365901)) (node (lf 131405666967695) (lf 8781587005880947834894) (lf 131405666967695) (lf 131405666967695)) (lf 62129856946281)) (node (node (lf 927828394254614662) (lf 7379454321087469649950) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7010591510958326464662) (lf 950360687853895722) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 936856485370658884) (lf 1777875) (lf 1777875)) (lf 16712114361)) (node (node (lf 119309428072601) (lf 123156577386536) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576082975) (lf 6789140484234552836104) (lf 34638576082975) (lf 34638576082975)) (node (lf 942147) (lf 801734196187250730) (lf 942147) (lf 942147)) (lf 3162407)) (node (node (lf 88859811084653856798556166) (lf 8265042167208377647162) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 6789140486433576091660) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 8707800059272789360708) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195245))) (node (node (node (lf 1677795335) (lf 86871619387416) (lf 1677795335) (lf 1677795335)) (node (lf 16107577512) (lf 950373879711924232) (lf 16107577512) (lf 16107577512)) (node (lf 6510223439) (lf 936838893184614436) (lf 6510223439) (lf 6510223439)) (lf 132507057856689)) (node (node (lf 46730922074131) (lf 7822257243650597011486) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279021593) (lf 127557510234216) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288969) (lf 8707628904894762926116) (lf 6510288969) (lf 6510288969)) (lf 2040033)) (node (node (lf 12550627467) (lf 1080966172666970158) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028284) (lf 8707628889501600137224) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 8781713122063677227050) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 57728185999399) (lf 131953878499386) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 855780695619387404) (lf 128107668906121) (lf 128107668906121)) (lf 9150666052579048063176) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 864783498371137576) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 7600977402648716738632) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 9003074034455920082956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613)) (node (node (lf 9597722763) (lf 7527109335172172431384) (lf 9597722763) (lf 9597722763)) (node (lf 16443138213) (lf 950363984509779982) (lf 16443138213) (lf 16443138213)) (node (lf 1008921229322191048) (lf 101166882226232) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1675405039932047444)) (node (node (lf 3691192343) (lf 837761893560336424) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399019) (lf 1062965523690389572) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 8560172045895129923620) (lf 614427) (lf 614427)) (lf 3178761)) (node (node (lf 105014031999119) (lf 16107044910) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681079912863791333380) (lf 8707745983091911983112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1062957276011003972) (lf 16443547813) (lf 16443547813)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 1116994973108994106) (lf 4630814725) (lf 4630814725)) (node (lf 128654337392778) (lf 9150539935839179931724) (lf 128654337392778) (lf 128654337392778)) (node (lf 1062963875027697804) (lf 8707628892800135020558) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 13503521126143666798638)) (node (node (lf 5301723147) (lf 8265096191712208519192) (lf 5301723147) (lf 5301723147)) (node (lf 31339772698647) (lf 950352990869733412) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 1071957877122252856) (lf 119311307415701) (lf 119311307415701)) (lf 2023607)) (node (node (lf 84628054252196339615170568) (lf 7822320299542938452008) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 738678308946083848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 1044926379994873894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522841)) (node (node (lf 1351843) (lf 8855392018564662329398) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 747685508469276684) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1071964470836232252) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473761))) (node (node (node (lf 4765048839) (lf 16107724912) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585067) (lf 136353669906516) (lf 61027123585067) (lf 61027123585067)) (node (lf 936862535504150670) (lf 87970862825492) (lf 936862535504150670) (lf 936862535504150670)) (lf 1657386792662171728)) (node (node (lf 5435924489) (lf 819741997224280094) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651826838) (lf 950373881993625642) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 1062977066146562152) (lf 1728711) (lf 1728711)) (lf 2056427)) (node (node (lf 7969822186296669536392) (lf 864791188308672558) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691372703) (lf 8560027915313891016712) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 855777391849996330) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 127005875314855) (lf 8855355991966666555450) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 8560027917512914272268) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136904835915977) (lf 3342703))) (node (node (node (lf 4899282953) (lf 8264898033328603856920) (lf 4899282953) (lf 4899282953)) (node (lf 1466419) (lf 1098994316682887176) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 828753601639153702) (lf 5436448841) (lf 5436448841)) (lf 16175145169)) (node (node (lf 1243039678253408260) (lf 7527136360068471586846) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953526455) (lf 116010422599730) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 855780697230000164) (lf 5973286937) (lf 5973286937)) (lf 1843393)) (node (node (lf 10805747853) (lf 927847081589604398) (lf 10805747853) (lf 10805747853)) (node (lf 106115691323553) (lf 1044931879700856840) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258181) (lf 1062947380406353970) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 57727112224777) (lf 9150485886046581620800) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 1062946278478807052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150666052579047833768) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 105564055535662) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 9150503904843137646664) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724082885) (lf 1044923084010487822) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823949)) (node (node (lf 10403045515) (lf 102264782405656) (lf 10403045515) (lf 10403045515)) (node (lf 16443187349) (lf 116008409333780) (lf 16443187349) (lf 16443187349)) (node (lf 1080987069898653896) (lf 114361021759568) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16712114405)) (node (node (lf 10268893319) (lf 7084369471799921393704) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 1071986467847127148) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 8781713118765142343716) (lf 2056395) (lf 2056395)) (lf 3375377)) (node (node (lf 855771350710796430) (lf 8264979114614571089974) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907840344261) (lf 8781587002582412951560) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 1062977067220303976) (lf 7449944167) (lf 7449944167)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 12886237248) (lf 13221568645) (lf 13221568645)) (node (lf 2885984269) (lf 131955086458956) (lf 2885984269) (lf 2885984269)) (node (lf 61028331806735) (lf 1062946278613024782) (lf 61028331806735) (lf 61028331806735)) (lf 132507192090831)) (node (node (lf 43433863667727) (lf 9150593950447406153752) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 950352991003951142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109332) (lf 127554087092284) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13872496543863466164312)) (node (node (lf 101715631349911) (lf 9150503887250951602216) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356244535) (lf 87970057519112) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272273) (lf 96768432242730) (lf 15101272273) (lf 15101272273)) (lf 3473695)) (node (node (lf 1351717) (lf 9150666024534118629430) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 87970325954572) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 1062977062656868412) (lf 66528037642281) (lf 66528037642281)) (lf 3162467))) (node (node (node (lf 13355786375) (lf 6862900447727854010392) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 116009215262728) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 765693304540315668) (lf 1712209) (lf 1712209)) (lf 16175194349)) (node (node (lf 149538950184968) (lf 10603577374) (lf 149538950184968) (lf 149538950184968)) (node (lf 35737953558553) (lf 1098994318964588586) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 747687702123823140) (lf 1630359) (lf 1630359)) (lf 2056439)) (node (node (lf 1302683) (lf 1080963973643681838) (lf 1302683) (lf 1302683)) (node (lf 12819325111) (lf 747672308961034248) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 1062942977796046890) (lf 1990887) (lf 1990887)) (lf 3277107)) (node (node (lf 1035920284480454790) (lf 9150512904345811009594) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119311039013061) (lf 792727002301153292) (lf 119311039013061) (lf 119311039013061)) (lf 132506789388489) (lf 3482023))) (node (node (node (lf 110512261111943) (lf 864774695634190360) (lf 110512261111943) (lf 110512261111943)) (node (lf 11289920815357025861650) (lf 116010289037324) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192777) (lf 96768433061930) (lf 62128917192777) (lf 62128917192777)) (lf 8892402629997261095088)) (node (node (lf 14295408787) (lf 7527172388865490616350) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 116010825252920) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711885013) (lf 1062946280089419812) (lf 16711885013) (lf 16711885013)) (lf 3162371)) (node (node (lf 10335977612) (lf 954873077803057198) (lf 10335977612) (lf 10335977612)) (node (lf 12953526449) (lf 828737102253850632) (lf 12953526449) (lf 12953526449)) (node (lf 7315693605) (lf 1062950678941237304) (lf 7315693605) (lf 7315693605)) (lf 3473729)) (node (node (lf 92919941079177) (lf 9150503900445091135552) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 828739301277106188) (lf 5302231115) (lf 5302231115)) (lf 7315742763) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087473688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 113262583201856) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893197963) (lf 1062926485121630220) (lf 13893197963) (lf 13893197963)) (lf 15906726059)) (node (node (lf 756688309476966532) (lf 6863008534118911098904) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16308986035) (lf 950373879980359692) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573325) (lf 882798996190953514) (lf 123709085573325) (lf 123709085573325)) (lf 16846315699)) (node (node (lf 117108257235077) (lf 112160789856286) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526425) (lf 116011630624828) (lf 12953526425) (lf 12953526425)) (node (lf 16711885001) (lf 855774093315112996) (lf 16711885001) (lf 16711885001)) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 13690830894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 1044909887320457224) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 129754184122428) (lf 16443580645) (lf 16443580645)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 1335342) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 8855446071655795523656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871693) (lf 738668408241160206) (lf 130305886871693) (lf 130305886871693)) (lf 130307833233612)) (node (node (lf 7453250302387237781643) (lf 9150485864056349065240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098979476094877844) (lf 116010826072120) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1728659) (lf 828760198708920370) (lf 1728659) (lf 1728659)) (lf 16712130803)) (node (node (lf 12282224791) (lf 7527109343968265453608) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 630578718649188360) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 1044931881714122790) (lf 6510321741) (lf 6510321741)) (lf 3178773)) (node (node (lf 15100813465) (lf 9150449851752004452406) (lf 15100813465) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 792711609138135052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 8707800049377184710706) (lf 16040927463) (lf 16040927463)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 13825761358) (lf 13221666949) (lf 13221666949)) (node (lf 4093943821) (lf 9150666037728258162766) (lf 4093943821) (lf 4093943821)) (node (lf 131405666967755) (lf 1071934784022216718) (lf 131405666967755) (lf 131405666967755)) (lf 16040911055)) (node (node (lf 113259295359110) (lf 756691601904173086) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015777091751) (lf 1062965521677123622) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 1044939577892864062) (lf 581655) (lf 581655)) (lf 16712130793)) (node (node (lf 101715094446217) (lf 8855392010868080934952) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356146207) (lf 6125057697579801018376) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 1062946280492073002) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 1368103) (lf 9150449853951027707962) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1071944681640542220) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 8560172060188781084734) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260777))) (node (node (node (lf 13356032135) (lf 7822131139562495524888) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607913) (lf 950360685572194312) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843434569) (lf 765702107344224292) (lf 62127843434569) (lf 62127843434569)) (lf 16175194289)) (node (node (lf 12013756563) (lf 100066161770526) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 114361021128784) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 7010528450110397169700) (lf 5973385289) (lf 5973385289)) (lf 1958079)) (node (node (lf 10671579275) (lf 918836583665713198) (lf 10671579275) (lf 10671579275)) (node (lf 35738356260921) (lf 7231889363602151653384) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925283) (lf 8560226092389193351210) (lf 1925283) (lf 1925283)) (lf 3178809)) (node (node (lf 22542605918217) (lf 8855446063959214129210) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 801737500090843148) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803241) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 10940039198) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 9150666030031676768320) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 8781587004781436207116) (lf 44535388872717) (lf 44535388872717)) (lf 16846250155)) (node (node (lf 900812294652502148) (lf 100065759117336) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416606373) (lf 116009215311886) (lf 12416606373) (lf 12416606373)) (node (lf 123709085556937) (lf 1071950180540858410) (lf 123709085556937) (lf 123709085556937)) (lf 1675405039932162148)) (node (node (lf 14295408773) (lf 9150666011339979096094) (lf 14295408773) (lf 14295408773)) (node (lf 9150449853405433495704) (lf 950373883335802942) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1007709) (lf 1071946878650122276) (lf 1007709) (lf 1007709)) (lf 3482023)) (node (node (lf 88521357582479) (lf 1008922871206674478) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 7674701293364533772296) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1062953977476120638) (lf 15906676933) (lf 15906676933)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 13087719478) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022219) (lf 136352864600136) (lf 129205167022219) (lf 129205167022219)) (node (lf 130305886822541) (lf 792727002435371022) (lf 130305886822541) (lf 130305886822541)) (lf 13503521126143666995278)) (node (node (lf 13758472325) (lf 9150503878454858579992) (lf 13758472325) (lf 13758472325)) (node (lf 34638441930803) (lf 127557510103144) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 855785095008075832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023667)) (node (node (lf 10330428896601853558792) (lf 7822284270745919422504) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 7674485120582419595272) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778271) (lf 8560118003799113007142) (lf 778271) (lf 778271)) (lf 3424537)) (node (node (lf 319523) (lf 112162400469046) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 792714907673067532) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 936856480001851452) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 34637770743847) (lf 123159530176596) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813078204559) (lf 8707908115977032499214) (lf 113813078204559) (lf 113813078204559)) (lf 62129856946257)) (node (node (lf 1006739465) (lf 7600815249972386922526) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925158) (lf 116009885728810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 1062957274937262148) (lf 1777863) (lf 1777863)) (lf 16712016057)) (node (node (lf 6789122479188201341064) (lf 9150666016837537234984) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307647519) (lf 738665109706276872) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 8560090984400371990570) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 88859811120682653817520134) (lf 8855337977568157040698) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 738667308729532428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 8707908145663846449220) (lf 136905372803303) (lf 136905372803303)) (lf 3162479))) (node (node (node (lf 1677795333) (lf 6715371531134182948888) (lf 1677795333) (lf 1677795333)) (node (lf 16107700401) (lf 936823495659749384) (lf 16107700401) (lf 16107700401)) (node (lf 7583965263) (lf 1062939682751217700) (lf 7583965263) (lf 7583965263)) (lf 16175177937)) (node (node (lf 1243006692703223812) (lf 8264979101420431556638) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511056563710617518104) (lf 129756533489772) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120967257) (lf 8781415881189735350308) (lf 8120967257) (lf 8120967257)) (lf 2040001)) (node (node (lf 10805797013) (lf 1116994970222805038) (lf 10805797013) (lf 10805797013)) (node (lf 175926223028280) (lf 96766150541320) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 97868346523698) (lf 1876069) (lf 1876069)) (lf 3195197)) (node (node (lf 57727112241161) (lf 136351925076026) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 882802293383659532) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579048063144) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 900812295390167080) (lf 1335431) (lf 1335431)) (node (lf 101716705222793) (lf 7822338331533634011208) (lf 101716705222793) (lf 101716705222793)) (node (lf 100344827885064449117683724) (lf 96767761825806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7584194637)) (node (node (lf 10403029131) (lf 7600896311467144855576) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 1062965520066510862) (lf 16443138197) (lf 16443138197)) (node (lf 1080978823360118984) (lf 11812470844) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16712114419)) (node (node (lf 3691241495) (lf 864783491727212584) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 1098994320709419076) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 8560226089090658467876) (lf 1728715) (lf 1728715)) (lf 3211529)) (node (node (lf 720663361889681550) (lf 16643981358) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 97926681115941660810297348) (lf 8781532959386884407304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1044949474571255888) (lf 15369543845) (lf 15369543845)) (lf 3391821))) (node (node (node (lf 9463472261) (lf 12483584058) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 116561923440716) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062962225558880396) (lf 96766553194510) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13503521126143398363182)) (node (node (lf 3154370575) (lf 8855392002071987912728) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508519) (lf 116010289233956) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 104464342564924) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)) (node (node (lf 10330573028832560988168) (lf 8265042157312772997160) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575931) (lf 765699906710355976) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401457348696) (lf 1062940778772791334) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359007)) (node (node (lf 1368227) (lf 116560447045686) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 765699906978791436) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1044949469739221052) (lf 1908841) (lf 1908841)) (lf 3490145))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 131956428636256) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071971074416656526) (lf 936836693356052500) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1657386792662138960)) (node (node (lf 149534520999944) (lf 837756396002197534) (lf 149534520999944) (lf 149534520999944)) (node (lf 9076653868811560468630) (lf 1044951123436044330) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 1099008062188847212) (lf 2023635) (lf 2023635)) (lf 2056379)) (node (node (lf 7969822190145161576584) (lf 900819985864507438) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575607) (lf 8707601867903835865096) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 882798990016872490) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 127004935774343) (lf 112162668904506) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 8707601870102859120652) (lf 128106595147973) (lf 128106595147973)) (lf 136904835915945) (lf 3375473))) (node (node (node (lf 79791760605869319544422404) (lf 9150341748868272947224) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11289668611578869858322) (lf 950349690724188172) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62128917192781) (lf 91270203015206) (lf 62128917192781) (lf 62128917192781)) (lf 16175145137)) (node (node (lf 10268876947) (lf 7600923336363444011038) (lf 10268876947) (lf 10268876947)) (node (lf 12416639145) (lf 950367285460631602) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 882802294994272292) (lf 8120901657) (lf 8120901657)) (lf 16712081633)) (node (node (lf 87971266199692) (lf 954868679756480558) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953575601) (lf 1062946278210371592) (lf 12953575601) (lf 12953575601)) (node (lf 7047258149) (lf 101166881407032) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 57728185999369) (lf 109964048269376) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 1071953477733564428) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052578913616040) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 109962102112302) (lf 1597579) (lf 1597579)) (node (lf 6789194545579406164104) (lf 8855365006862502707272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323595) (lf 1062937482520002574) (lf 130306155323595) (lf 130306155323595)) (lf 1080994218402152652)) (node (node (lf 11476787339) (lf 7527136356769936703512) (lf 11476787339) (lf 11476787339)) (node (lf 16443023509) (lf 1062965520469164052) (lf 16443023509) (lf 16443023509)) (node (lf 696403) (lf 127555161292904) (lf 696403) (lf 696403)) (lf 16712114389)) (node (node (lf 12282175639) (lf 8264961092519480180776) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276699) (lf 1099008065611399276) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 792727004045983782) (lf 1663131) (lf 1663131)) (lf 3408145)) (node (node (lf 10805829785) (lf 9150422830154240180278) (lf 10805829785) (lf 10805829785)) (node (lf 125908377215173) (lf 9002947931467330224136) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 1071984266475061352) (lf 7047274567) (lf 7047274567)) (lf 3440975))) (node (node (node (lf 10000375941) (lf 13087801408) (lf 10000375941) (lf 10000375941)) (node (lf 7315218469) (lf 136353133035596) (lf 7315218469) (lf 7315218469)) (node (lf 100948774286038799349235726) (lf 1071953477867782158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175194343)) (node (node (lf 113810124955787) (lf 123155503644696) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104703966975552176150) (lf 116010289250342) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098995421161226388) (lf 129753110380604) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13872496543863466033208)) (node (node (lf 101715094462601) (lf 112161460944936) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244527) (lf 936836692550746120) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272225) (lf 855780697632653354) (lf 15101272225) (lf 15101272225)) (lf 3490079)) (node (node (lf 10773348921001831055364) (lf 131953610063926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 855771899526365196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 1071984262045827132) (lf 62129453998121) (lf 62129453998121)) (lf 3342691))) (node (node (node (lf 10134610055) (lf 7084261376612771282968) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 950350789967396872) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412365) (lf 96766955847700) (lf 53331750412365) (lf 53331750412365)) (lf 132507192107217)) (node (node (lf 1204243) (lf 6863008537417445982238) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 116010423550002) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 8560036937906308562980) (lf 2023575) (lf 2023575)) (lf 2056431)) (node (node (lf 1269907) (lf 1116992771199516718) (lf 1269907) (lf 1269907)) (node (lf 12819325087) (lf 7674593206973476683784) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 1071950177185005610) (lf 1892547) (lf 1892547)) (lf 3326259)) (node (node (lf 8486322021408760414342) (lf 113262180548666) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 6789167508031340363788) (lf 128107132035269) (lf 128107132035269)) (lf 136904835899593) (lf 3506545))) (node (node (node (lf 92919001325701) (lf 900803493190025240) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550856883) (lf 950357387305697292) (lf 12550856883) (lf 12550856883)) (node (lf 6510223433) (lf 801734202898137130) (lf 6510223433) (lf 6510223433)) (lf 1990771)) (node (node (lf 10268876933) (lf 8855337962174994251806) (lf 10268876933) (lf 10268876933)) (node (lf 101717107875993) (lf 950367285863284792) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 1071953479344177188) (lf 14564368537) (lf 14564368537)) (lf 3187075)) (node (node (lf 10738630796) (lf 1080973869248479278) (lf 10738630796) (lf 10738630796)) (node (lf 12953526433) (lf 7674674271766769500168) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 104465416306748) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 128104447402149) (lf 112163071557696) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 8707691942095406694412) (lf 13893214411) (lf 13893214411)) (lf 7449960491) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p27647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dec1fc80e101211536383875c8a9706d41188e13052a0ad60b1832e819b387c5bf802d171e2d7c159818d173e16540d78e2b166606d4127831504822ca402081c503c6083c14a8b9916f6168407081cb012338b413b402d856a2e6c5c2802d04862da2016c18d173e0ad45c2859516be06bc7158b331c3e2dfc0da854b038a078c107829517322dec07082b1019a024404f8099165e2ca4029802d07f21d3c38187010eb6001c2a6827a819b2ccc5bd80e10b4206bc536823504621594308860d06220c8c5ce82770eb61c0c3a781cb07f209740258b2f004603a426e819508a603322a5cb9b0082093459443c38eb21fec3b342b7852a2dea0c6cb5f1c3e2dfc0da872d05662e3c5c2818d1732083c2c581c5008238c4336826b86ee09aa15ac3770ed1063670f8b7f03da168435d85731c562ccc2a585c9078219fc34a87e10dfe1d3470f8b7f0d7615cc7158b3303da16842a585c9078219fc34a87e70e0e1e243f287050ee2171415b82b51c5e2dec345818d07920f0c5c943c9871201242cb83a8878738ac59983c10cfe387c5bf81ed0ae629bc5358385071e00cc1e483c30732132c3d5870d0f3e17dc30b8b9a8bef1f3c32585a114de164431185f90c02181c5ce8b690bee2e5c31c83fd087d06367158b33081606345c9838500660e620c6ce1f16fe0acc5c78e2b036a29b41c480490b2e0eac25e84f909fe1dbc5cd84231c6a1a1c2918b3f06ee06340d5476f8c9a1b9c5ce467f895212ac5c98619871201242cb83aa8a97387c5bf86bb0ae60acc5c78e2f16f638ac59981b50f861c0c3b787cd0fc61a5434784a90956152c33f8b93071201242cb83ad08162e1471a8b9b0c320934121864d16522da45ce8099063a37c271acb85055a10bc5948e3506720c44120828d16d2006c11c4e3586ca1da6338826e8e5b2d7c7158b331c3e2dfc39681e3041e2e642b986bb0b421da425484ab17260e240248597075a0eac20583c10b921f0c3e387030e0e1f343b58e350c9619c43338b9b173a17ec30c476996be1cb41078b990b42387c5bf86bb0ae6078c3458e2b166629b43b48b93071201242cb8e370b8a172432583c1075612f427e84f9167e0e0437d4e37835e1f043e186ff0e061d3439483f9000238da3b4c72d041e2e642d08e1f16fe1aec2b981e3035e38ac59980330ed2192c2e287c10f861bfc381874d0e520fe471bc00501e51da6396820f1732387c5bf86bb0ae6078c71a87690e061f8c34a4e3596fe0bc41b2826e8e5b387c5bf8e1d172615fc71a8b990d762dfc0f685a104da192c2e287c70e0e1dac178836504d11c26384872c9c6738ac59481b51c6538d60da858b038a01045c28e351c6338c45944e359c56162c7178b7b036a07140208b29170a002c719ce3304822da2719c607046e0c9c0be4e31849a2e6a717c1af1c562ccc70f8b7f01c21a04158827b0eb21bfc3c287e11c5e38745c983850afe00cc2558691072e1ae435d83c1173219dc2fa4e2f9c3e2dfc15881af0d0238ac59980e104f61d6437f87c10ece078c1078b990ae61aec2d082f10b8a0d94325826e9c57387c5bf81b5008a38ac5cd8591038a078c0fc820f05260a7c5af8b99170a2dec5cf81af0b420ac434086710c4218043038b9d16d2094c18b81cb04f238b63a787fd0eb538a60d981ed056238a2715ce2b165205d459f4e2b849a2e12714c3f9000a09ea713c1dd1c4b004c11a4e239c1205f2710c4fb0979387e10581b51c3a2e4c70f800b004a0114599828f05362dec5cf8b850366038434084ab01e61c9c37f875904fa0c4418b823116d1387e1058e1d172606d40e28299051e0a6c2a9856f16662dec5cf8b8501c212ac0d986810d261f8437f875904fa0c4418b823316d138760da80490b2e071270dc611014a08da314c60d0469189631285530c512e5e0d8805304a2073250fc71d0197200439b40c98192004c0654a15972e285450d8463143d285623d846f142921be17482df05d621ba70cc2e305da22225cbc48108ea11a4519490f809e16840e6490182c2233605285228f2b1a142c386a28473181c11c47118d821c3e1b787f10fe61dea2dfc5bf119a24042de88fe826b1fd43fb870f0e221e5439983d3098e04d2469c7dd0f2917de2fb8253173a0f145cb45f796d20f145b345bf8b7e234c2dd88d08b7f16fc2e0890e8beb17dc2a885f49c2f19ec13843e382ba065a1ebc3e307ae138270ac60d0c91384e30782349c230ccc36dc6db0db215b2707cdef033a059c01143f98b42073a1f9c3f9099e0fca706c3890856165c08683ac90cb02dc432460b8c1618242914e0b8a120552432c85901762192704c15f02c2008a703c50902ad38163d885cd8ffe1e922e5c5cd0a8a172a701c167014d10561fe84149c03101c22d4dff836a06dc1124dfd89c21b742914dfb87660ffc24284549bf3122c6fbc3b308b137d61d9848b08a937ce1ff84309be3183411c432d8606142c0ab4159846208d40b1860f0c22148a0a7c15909a6053a195c32d0a420caa6f7c12102ca06726f6c169033137ae04283f49bd313dc17286be9bbb0d146ee4de78ca2193c6de4de5861205526f1c52b09ca149429b4de182ba06626efc52708f214e26eec1170309376e293847908293766295848309e214ea6ebc5270a5611e4299c4f10a65375604b809b0a45) (q (ReplayFast.packedGroup 6 0x14da776c48708613bae17c8ebe9dd314bc08981849dcf11f432b4ee581d63a0a39bc4c30e6d1e4e3f987929dc73a340974ee18d6a0d8a76fc6a50d8112be24f84ae9d7314bc75c47378a5e0dbc3bb877b10021fcc39b87f1030a13243604edd8cb21fc43f987d89db70b6c1b74ed9836a0a8a74ac2a31d2a0a92720c35d1c8118a60dc86289daf044c0994ed580e204da769c3b31cc93b4626e81508f070374392c7830e491e763978720827320043ce40cd83720332097c139098604ba767c7610eed3b36397877a8973128425c4e3d894238f2765c7bb0f020dc23edc7dd0fb530ae68f8c2b04ae34aa720c27f1c8139de2508e769c830be47204e438682044c1b58e430f4939fe29780b71cfe0db2760c4f71d81043e075813081fb043c07e4ec9824e3b1e0b4819c9d8b0ffc2914e6b8dae058c7354ec3815e05f2760c1331c6e1afa167cdd5165e02c2166c2cd09be0b3a74bce970d793afe081811f09fe054a75ec12706c2378275dc5051d27047c17c8e929d73061475bce4306dd3ad613f82f905493ace70481768fdf17343f74e2189423882758c03701611d8640087609d5f0404756c16302f11ea640087a909953aae35786b30ad93aa672d836e9d4f128408184ff09791e063c187808f431f743d04ea580e604da751c307029d3a861ff84529bdb0d7c6f64e9f89e616ec3604e9d815203621aac15d06a93a6e25285229d3337540114e97898a0f4a74ac10903893a4e08081529d23131c0984e6f89da11fc29a47b78eee1dfc40087b90e6e1edc73781848e831e0c3a047638fe61d8a747c1331d1b1ecc397c7f30e5d1a9e35586a70ad903f607e80229d171ddc3bf88010f721cdc3db81850a2214da744c3ff1ccb190c2294e638a56056c29a87af1002044c1a68e629cb3399439b46d38daa1b4c2b64691894a1a4239fc73f1cb20db2743c2571b113a1636b835f0dd13a0e25084bc89730e6c25c4e81994631f41298c729cff1dfc72281869cfb16143104e7b894212e273cc7b90f6d39de08184bc9ceb044c3d24e73816639c60ae819c811f0edc270408d811a00240474e6f898614da34bc6970d3a15b2736c27f065539ae13f832e9cd318ec31f856c9ccf142c0a94e6590021eba731c73703090d561aa8127033139862858e4a9cbf069c0bc4e5d9bc60dac72dc7b71cb31ee43bf4e578f5e378a72ac10102f1394e081817881ef03fc07b80229ca30ecc1fb47a58a5e0d040ad81848f230f543d287ff0f21393e24f84e5096238146f14e4d8236054a725c11f02a539261ae827f05a1391e05c80da9c8b1ee439f4e438e6e20043bb4e41823e1ad41684e3f89f612ea71ec39b097538ee17584f7026d38e604c86288b6316cc2d884e08f7f06dc2d987be9c6f1fdc399c7b90e6538d62c285ee9c67109c22941cb8566168c0e54b5f8146148a594c00901611dc60168b53170a08ec5b48b5f165206ec0168b5301322e1412487709c63141c2704e258b5e183471281e09c5f180c5974e2b8c0e08ca713c6a90da1387e2d682050bed2e7e050844f01862e7602f84e097330c7c0c9836284d7199c1354b938d5a2dfe28385eb0da1072e0d681e504b6072a5bdc09f04691e2e3d6878a96bf00b45a9824717092cce2a58742965f109c2914a6f876a0fda536c4250a4529ae2d085c88473026411c47eb876e008a3f3c38509560e5a3f2c1bb0ab6158c0f0801505191f360dd8013003607842ae828c8f8b13ec27047bf80ce077a3cfc7eb0f891bf63008620800f1bf40034771819a2e6a3b7c061046a156c0f04767835e0ac413c47018e02001a3aec5910c4106560ca80c2805b00b45b9475b8c1e148a3acc7e30ffa1f0a1d6c389085e0eb23a6c3850afe12ac1cc47358846148a396c7fb0eb11c4e09b870d8e261cd2385c51d08691c2634980f30e0f1c243f4470580c61382381c38907591bfe03384e08d231b4c344467f8f1218e63e987e68bef01840ee454b8ff61d321fcc54f0e161efa15bc61f031b180c3028522812304a416a402d805a0ce45b481f9036a02440e28041165209045c240919c562ccc2ca8b9f005a07e470e858b07e619fc70f8b7f17321aec2b7855106722da42a58b9300660e140da81db03ba012c0308b2f0126024415b8b8f05962dec0708681000e1a441fc86fc81230ab47158b330b2a2e7c01681f91c3a162c1f9867f1c3e2dfc5cc86bb0ade152c0c68b8f0596024219cc1f9036a0ce40e285510aa6389a2a5c1f9036a06c40d98b6916f60ce40e285510aa6076c13f82328673002400581dd0ab608d215bc3151709063601681f9036a06340058013038a15440ee418d9c5600b40fc8e1d172606345cf8e1f16fe06d415b8041038a162c5cc86bb06722e12048cb7b0d020244348875907f31fec3f04339966612ac2bf8b7f06ce1a543f287050ee20ce215bc02d03f206d415b82ad170a38c42c881c50012076215bce2b005a07e470e8b93031a0adc5c28e331c610ade5998b9f095600cc5bd80e101221d6437f872701e5063601681f9036a16540e2800b00822ca45c2824d04822e6c5b480cd8c0e08d2016c02d170902460708276805b00b45c7818d173e024418982b6812300b40668b69031a2e7c2a58b5f1c3e2dfc0168b8f056606345cf8595035e38ac59981b50016027c0e28b2f03c6083c14a80531732) (ReplayFast.packedGroup 6 0x3382800c23b047e361a7ffcd8b17f209046a545ab89de13a427b88b48b5316ac2d484e0949b22e42788a4c9ffb1e5c20c4ffb9d1e375a7fcc11502653fde1c884ae9feb0cbc6f8832a9d8304547604ff3876612341fb4ff18906110a7f7c345022e3fb63fe836a9c0f021417f811f1c0d3fae0b18fbe9fd30e840858e3e9fcf027c011476f813e1dba76ac6070eb90bb61768ed49fcb026411a4fe38912115a7f0c05b1ded1fee29384790ff53f7e1c685229fbb16543514fdb87fe1f8a7ecc07501b53f5e1c784329fab1eec39280da9fa7149429a4fd1816e036a7e7c4df033938de03985bb1c6d3f3615282ab050207047decfbd00453f2e1a78fc9816e0622783cde30696056c3d780cb1e0d3f1e30880a504693f161a681869f8717642f1856c9f83002c7de4fbf8dae0cba7ddc0711f760bb43fb8733026d3ef60568e229f770bb42de86c29f7302a40be4f7781723ddc0df4fb78a2a10627dac0b9030538be2008433086205c47174fb3838a00240ee4fb18c8e19142b64faf8b1e0ea27d6c167017e065a7d5c62d0ca93df61c784369e8f3df40c147399e8e1ce27d4c59307491fe63a087f89f4f0c240a74fa5823a022a7d1c6d70dd13a262448e889f43136c1fb4f9f8766114a7cec079023a054235ec7ad0f261af27cdc4d109be05427ccc043074d3e5e26f81529f2b02bc0114f938a3e10d27c8c0431f1f164c1d54f8d8d7632ca7c5ce0902f137ce2448df29f130d743744f879cb214d27c2c4cf09ba05527c1c5e10ad93e062cb87028f2b0a843ca82aa9eff1e843da4f7d898e10fa7bdc34b02b63c1a782c11d1e093de622081bf098e3dde28a81829eeb0ecc24c4f738c02188a3c8c3910a521e442574f719d1e14d27b7c04307513db604a80b09ed7124c28085429e33049c78c4e9187aa0f4c2558e909ed30a740bc4f67821a05f27b2c1270d6a0d841684f3f89ea1a2c25f838f07aa3cfc1e84f63898e04da7b0c03d01113d7e35a83610dd13d7602b80889eb7044c05c852c9eb306fc7abc7a10e79023e02f808e9eab132435f4f538b6e0fd27a8c6b105061a227a7cdd501613d362b68f4b880a18f42294f498652148a7a3c5cd095938de79a8e371dbd3d1601c80889e871b5c2914f1d8aba1a8a091c1231e393cde0568f369e83027c3144f3f898e1aec09b4ee58d163b92228c60b08a2102276fc2e51dbd3cf609383611e771ad416a4f398766115279bc40308653cd608a82e5026d3a5e2dd8e969e6716343684f318b1a1882797c4010a45200609488009e5b032c3d785369c0b38142564f2b895e17343d885369e531e643d34f27895e17343d885349e4b04343514f238242008a790c6b501213c7e2788538999f0e446674f1d850203a278dc59307513c661b081988fdf1fbc2564f1787fa10fa78ac515087d3c4e29a8e0509613c4609080e89e1f12fc1e482aa8ee31dc401682a29e1b16241d4409183a6024235ecf0d0d793c2e09b872f1e153c3626283ce9e171ecc29c4efb83063b4e0658e8b8f5e14e2737c27f0599398e30a84349c9f107c2914e2b838607043814e258d5a1b4270cc3b307dd383601c803d0975377e094890f80ba1382400c123004514b62968efa8fff14ac6ef47fd8a563a2a3dbc52b0f6d04d627a813482b306e40ac47fb89e2398a3f9c5251c9d1fc60208e0c8fc7123476947dd8a5639ba3eac1b71c551dbe0dc876e8fa706e471547cf837238923e5c2e91c3114ee0f7890e830f14bc0c345398a5614ea13dc1b304f509e60d9827884fb06cc13e4277836609da0e6c1af039907460d781d0872b0e141ca4397870a0e5a1ccc385073110fe296843e8963127c25844ad893e12b2221c52b0a71060e2978182831314bc0c444418a5a110a0dfc52d088106b60d681be8e031ff438047bd8ffa1f8a3c3c7fd0f0d1ca63fe87288e8b1ff43a247998fba1e62391c7dd0e45132e3f984ca8f5b1fcc3f847978ffe1e5a3b6c8010ed91d5e40087568eeb1dd43ea47ab8eea1f2a3c6c7750f190ec63d683b08e331eb438c47738fa61dca3b5c7d30ed51cae3e9872a8a9f1fec2a740078ff6001a3c7c7fb0f9d153e3de854e89971eac26543b18f1e0ec2784c5a1039f06bc0e74f07822e061629781848a6b14ac29a44b989f612e2764c15d033e046c0cc4de98d4a37a26eec52f1bb93aee0d38eba9cc30c0c7304e3f894238fa3a6c0330e992dee0dc8b7a97270c045c945f7836e17da71cc1b91c71384e2d78e149be306e47094b53837237c21d2c38907490eae1c483aa8d13129434440e9894e03a20e2c1b50389077e0db81de83c306dc0f04231837208c20eec1b703b9076e0db81da83b306dc0ec44bf894212fa25dc4a1097510261c68408874f0e241d343a987120ea21dfc38b077d08ce0dc8232846f06e411b4235837208d23dcc02d16a50a360dd828c865b047c19646af8a021ee21adc35b1d910d560d083548d231abc3484239837208e270fc1b71c3d386e0dc8e1a9e0b008c07b811902a13c0e01e84329e03141c2f286d09dff02a406e4efd82ba0d84093819c897b13f4250810d09793bee0c18515087d12f634f84bc8a6713c429581371d1a14ca77cc4f11bc61c4e38987ba9def00dc0434ef58b0e1a8c2ae85ee9de70ecc2704ef189562bca3dcc48f0a851e6e3dc879a9ddf047c0aa45378a56))) (q (q (ReplayFast.packedGroup 6 0x1cde0ad83410e6e453a76ecedd0d8145268a48c949d9f0dbc76782bca2a30cdc721514f82b60d0475c514d994215046cc514b992e15046c151498a8235ea8a3c61713d9451627c91029beb13dc17586c08f37185c6fa8df907f618ac20c879b22751cfe0ad8341066e1cfa8a1c47b0156185c20d87df8cb21e6e3cd87dea28333f48008d46a24b0404892513f821205fa61acc45185208ec61a513b8c2e19523f7c4e90fdd39de5c084ff1e3639da782c4d31e092fe6142913a975f2fe42558baea27b154c2ad85f2a27704640745139899a13640a94f9789a23e5a89bc1bb036e0b4a89acd811b1612ac62f4ed1899e3b42899c057006e022a898c101170213fc73b85930752408c0bf512f82c204041848eb19d62053a896c15f03760a342b48e088f2311cc2dd87908fdf1fbc361512b85560a84342828ca25302c40bb480f901e20440115127823a01ec0a85125810a3e9a891c1010612054a890c163223f04340bc511d9cd6223a88dc4cf0a85446627c9117821a3a0a1b4c33706d13fde2948ff6a22b0494071802285db13dc176479189ce1e4273fc3471cfd415e01c90569e2714947894a4d8b5629327e5c1171f953b7e27b8ede9e6b13dc79a43b1870e0ec225bc593096d444e1018fe0a0d7101c8355111813e08c2735c35d1cd53c9e27285251e4d443e27c84ba8e7f1cfc0c3502988b2115c1dd9028a21b05740cf81788f8b12843e2510b8a46114605084509c931ad47244e4d833e3932884c2ab05421a14351479988f2106c3cc8fd2a20f01cc06d51058712440e08684baa203128c1c5850b19631aa4270481b867e0cf440d4c5798ae04b465850ff908a185c42a50fd82c60d4c7df50fb82023982776c389071a3bb287cc389170143de080817ea1eb00442ab8ced841a0712672cced19c943ce0de8be104922f5a191c3230a4543c62848389071617a46f550ef89460e2c870c6b521c143b628681be970313fc5c050eb871a128c7fec15d0a45349e293845f07fa3ff47e947998f321ed267dc38d071639925a5cb4b16ea33ec0f38d26a1d3083c74a50e7841e42f2872c4fd0975438e28584a307161ab4870c11f09c1437e04c82369f070bac8184e19891a386225bc4b70755175e2eb8f828c13169c304856c9cb339640c350dd8172062286dc00921b3004c05843ad8086163c1d650d78aca08d286ac827105215b27d9c5ad03f2162c7d950d385260cba868c2310466002c86150cf81762422866c1bb03720cca865c099019914ee0d7853a8e131a0438450c98ffa0dba863c1b9046e159401150c580824142861c5530389430604c8230a17f1a5c36850bd8b1642ee02081c49d973b2c6f150b98b5a076a85bc68104f942d60098234a167056c77450b18b160854857c03b038942b63948716a157086c33c82729c6b19a471a50a980b6077a853c05b010d42962d781daa14702e44ba50a180b6077284fc05b03b1427602d909b8b5a077284cc6c90d452cce5999084a12f1a043475095820206aa849c04f21054246101805b211f16bc0ee508d86320abc13c508b809e073a844c1490355421e2ce85c6a10b014c12e90838b460732840c09f16a541fe2368483128541f614c817ca0f70a7c0be50678d3e419a7e9c4e51fa541e672c8188a0ef171c83ac7ab0ea90aee2d785f685730aec26482b8a0e7181c5bd5071834a05fa837c0b908da3b4c0c3506d893a114a320c6410772114a835c0bf1c0541a61f38589007a0eaa833c50b1ced41960d38f6aa0c713b429c506180c21aca697c4c1098e14d472c81848d7b13cc2dd86bc99bf2fac679824b1b0d17862f086d08ecf1a043b346238c0e16443114b81820612ea5b0cb611a06337c0f58b5496c32e040f281f116c12e065c081e71a5d33663ed87b496b30f042f64b4b969607d40f48b58969733645a5505f9b0a33ec11d8d4499db33b4684823d180533b6120823b17a533966ac8be3048e33a25f2c2ab01ca0a325f0cbe519ca2f8411f8bce99cb09146724be5980e343411e8d5c97af2f5c120824719d92f5e5f2823b17ad41761228db8a0b707a467950598316027406150578282021a82ac01700323aaa67accf51b1e09246bf5053807641462c881c49e271394789504f81ba413639287baa0972edc11d8bb299cb092c67250498c1a08ca66cc1ef19b1411e23c8483115941162778536a087143429a50418bd23fca81fc5270a6940f606080bf004540ee0598111032d40e6278847f00e614e47468f34a06f1f242e34ee5836e06d411146b383c21acc2d786e89d831eb43978ee49c7b13ec25c8e3d0d1603ac7605035835e06cc15f4ffd9ffa1ec2819c4fb1fe5144e39580f289971cf43d0873b0a5e02e41d784cb0a2610fa818c4f7026538de27b8e36a05f058c0bd4ee589ee3b946f4502d871e0f52772cee502653b063528ec0a05717a41fb5029880e008a813c4fb1c79409627d83f6a04700fc02184baa0430254063501f89e214da80ec1ad0b8e1eac3a5501b9926325c18b8c7ca0331474218501782d2066a80ac4d309ba0fd2809c1171f962212808c1a1201d3dc629284e51ee13c460b28f10a01f05740bc500d8e321f22805c44d09313dc623c8f70a0130ff40df4f23824a3c8a803c6d50dd140161189003a006401469e824717b9401611d823d17d5400e6798bcb0482) (ReplayFast.packedGroup 6 0x47ae2dd8cd4a3cf097c45151e1817203624aec463087d097e12f847b0de2102c312826f0c2e453212fd1e105d6044c8a986f104be0c4473591e712b947a61d6817ca3cf0bac3cdc11322a61e6a3f5c38b0fd5479623a80dca3c702ac06e51e184be39ac8f082e5135147863788e6b1422058c23d84f7135225ec0898fcb016e1cec39e872f0e4604cc06c80eb1f71477e02183f0a38b0bdc04851578a521f5a8a1c58f0b0a0fba3fcc7970831097e089825f05d638b43ec479b85d6044c3cd47d9a2a625c23cdc6a5068a09f48e2425f822627240ad86f11422097c3ec441988f602ac30b841884bf2724089825f02b628243fc89f70de22844294847b01561e6c0598183143e03623fcc52907221bc450885bb2285097e089815b107a20fc2509119228a13e434587f91352097c7f486f123ba28443ecca070172060c39e87a108c225ea12fc68b071e27dc03984750de2284435e873b0e421f648ab80db2166097c4bd51dd8d6a3bcc1d9848b0252200470484070a461b7c22951db8dbe148a8ecc5e90cf923364668158a3ab1a9416f86bea2b316f439b4e3b819645623b1d1d5117d09f617587ad0e5e1d8c76f8de91f0638ec15e82c10d02038413e51bd868246f2716c2eb22a109f613e8e2d0a75472e08691caa3af39ac4f451d5a3920bac08991cea3a70bac8e8c11322a5473e8a98992a2130aac2c69108a39b147c0be51cb8d423a0a8e4c41b1419471e39791c58ef60dba8e1c1d30ba61adc8e0c3bd0b69455e2dd84730cad118623080bd22ad46fe0b08522a37b0d144ce51bb8a4205f28dcc1e1077216bc22d41df8b62077a8dbc5570abe17ba758c5570abe17b220dceb1083546d62ac85610bdd46ce2ac8561036e06d42f68220a363116c3328454a35f02547c051ad841a464a8d3c11f05a93e0602b80c29ee701d4439441b8dea106a3ebc5bb0722450a3cec0491f01197e32f8f72883722fc20d87d7060a0b642d5836522ce044c4a6899300e211ec05b81370f3a036a7ddc6170cb117d61dd802287d70fac2fa4c4b82be0a323efc22d0c2e351a3ebc41b06ca459c45f8a4f0a52312c23d864b081618943eb8617234e02ac28a86bb0fbe10623ebc47b0226192c20586250c2e469c35d86590fae032c4c980b703052f965f282a2989722fc1b291670c96102c6258625234e0b9473589ba98970d940c09167083616ac45f81130c96102c4f48fbb0ff225344dd83570d6a024431289930c2e02ac05b834d1896302c8d5c095018546a60868f0e88371bd420d41d983b2076c03285b0a21f13e47418f1b221d461e086817ea2ef0f8470683a8a2bf05cc2914a158c2e02ac5fa441b821a128420d816306a6457a20dca1505ea0c1445f89e922ee26ea20bc4170a1a106a50ac36522ce102c45f91a314291fe66f487f91ef5285620589e90c96185c05591a7142a0b944dd83570702361c5fa8d8f062a461c6a351a78c2e32cc1c08d7ca34b0d4c1c14f0d87be3c328d1c64b0c4946860b186d70661467e3038236926b01cc0388934a33b134426982d0a3370edc03e83f4a33302e421f519780ae021a62ccc59196546562a985630d45464e2ca90ba98b331640968b42a32308ec646518f806e45ea8c6c59300861c0a7dac1131f69462e14d915ca31305841185187894246160b88e1b0132460e29191818daa08da8afc6d71f32457c1984a159e1e1a64350817902c2057c290817f1d5a1894058800f002201048118fe90542134424e828d06ae1ba47d88a1519a5288e27484f3144545fe1db83f6a2fb13ec820517b813202c246dc34911b54576710915ca2f3032c7e5517786960b9427b81170d4a3dec39d87ad0e5e1d8c76f8137058207bc4a6517585ca1a943d687631bd20af43458275054945ce1dd845aa2e327342e08928a2df0ecc3e247ef8b8214a41c887eea06f0fec1fe87e3136101462cf8051076240da8b6c555051945ae1a690b2a2d301cc4d651678de622da091c15f02453f2605b80d89f6f3edc77449b5813226d275fc1131f9122de75f88b72023067c7b8c15d1ca922de75f88b7142126d602080b0916f295c7b89011136a03ac277810d116e0b9408a8ffa936b0d5408689b49ee34044075916711860b9408a8f70a2cf0d544df511582ba37840cd809522293dd61fa8f7507e53afe75f86b90df53a8e0d281011d45459635a8357023e0bf40d29071029e054c702c509006e0e0c16a820300b6022a3c1c7bb08f21e0a238c4710722381429a51638dd214748b0c45708b60ecc24e515f894205627ccc6d7119a0cc27cbc0731e7d3c3e74184fb1e1d3afe52b891122be230c7cb81a505fa3afc5298a5708163a4c2848a2d1f3211c41c8849d19993e5e29389bf09de14dc3d780cb1ef627b41a981630dae0cc40d28101060e41c47cb80990c523e8a8afca571bae1ebc065876122be26fc73589ed21660d344ca515f82261a941728f7b13da0d4c7f58275057a0d3c4ca515d879212fa81fc479207d456e0da82a09d63102c0d281011caa0c1c83881611d610c6e116831aa2b302dc0c3513f9d1a407a7cccf99227e0e9a6fcc0b708f60d1c1b7877d0e46312605580d8961f1ad42458df90dce1b7c0488c49161e030c0b0910a9bf3122c2808df91f3e145c203808f0185455e3169008a2ab002400580c2a2a702dc1a38eb70311)) (q (ReplayFast.packedGroup 6 0x24de89089b71d52378a494c4ef1342045c86443699252032c3bb836892530d040ad8ddd2166223a48cc71109e63adc27789190e223aa248cc5370a223ba46ee888e90532464080893705d224a41a0815b05f2047c35a91371dd6333c0a784cf0a1201ac4a5807f00f2287c6f187af0f66032c3c987a5030e131c05b80b309de20a44c18123004602e423f898d07a638042dd86431329287e1a0815b1322289405b847f030e287c06d494b9dd6252c48d8de31c761eba494ce4105f23bac4f2892d0202378c703814f0f7625c44e9806b0e4a24a249bc2f9023e1ad489b83650d721bec72181010682056c17c8eeb09de333c0a784cf0a1224dc03f80790d86264441481231bc6008c83787af131a032c2038a23236124de1a0815b126e14943db836e926f289449b894a9c87390477589e51bc61eec3c08e429c4302e44c649199cd6246471082eb113a22ec0ad83411bc61ebc06591f69c432464710834102b6454445d85250f6e0da2710c4ef1c41390e3d3836e9233043448c8e4305d60cdc44e4e43923213bc19b8e21913a044c3d390c892332464175889d02b639fa48cc4ef1eaa13bc1a08e430ef20dac3458e21123222a27aac89d02261e9c7f64f1788fe037276ec34712a5392e34c86889c8b0b7c1a2836e9bf316c40ee4ccf85f2392a511c0b3030d278676683709373375420449b180c2030a4c7c39b1701257626a8522926f170439b4933890e446c750492988fe3f4248cc77f1cf21d9623f9062857b1a9408b82bc85c70b8c1b589b70ffa3a9c089888e857b0af43b28e791c8a246225cc983130e12e44c8477986d61dec3bc87fc8fdb47543f687f7019639e448ccddd0a2214da3f7d1f90df513ce1a3834512c1132e05c84f30d4a0d1408b84cb03111f5e2618f548893112427047a7868e25c23bcc4c323d91c4616f82eb111d13a6174836e88bf117c78b441b868a3b72171c4ef05be3fba12fc64323e901d612f807505c6069c20584e9083644c42828103034e102c5c085431d06164c8bb8151023a053c1c48fe91ed220f470442e388360b8c50484e984be01d428281a70a86102c08084e917023a0c8988fe907c2053c7b48161016205fa274c25f00ea3aec17187a700ea0b8c274877904be01d475d82e30e211e9e16f89b68ef31bc452944e984be01d475d82e3136e0b7c03a825f034e3dac892825f00ea069c75782e309d11c4651289b709e616ec352871089d3252c4f2915914a50b8e03a825f0de214a42748505034e150c22e841b0ef21e9c50889a905c61f5c4fb42e3a24a24cc30b82e28ef3097c03a877905d23aec16f82d90de2069c080814f0952102c4df8923224a01fc31283a7135a185c667477980ea097c37885290a0a069c3d387ef0ef2246439b914f0b7a044408b9123124524664df87f9822e453a3bcc9a113da0d1408b836f1d721de428a87f88fdf097c03a81a71d5d1e9e03a8ebb04bd01d68e4807505be26ec8e4873ba3ae1e9c4c9407580ea472490589b08d8702dc39d407580ea472412f86c305be43744dd46c3a3921b0c08b91ce8d8748144dd40759252472403a86a505be0d1451484f30e1d01d64dd892904be102c08f807505b2480c52789290d851e9e05b873e8d8728a423a839113721e9c3918993016e312203ad20504be24a48e4840b00ea481c48c40759252472412f81e3240227348b8847509e61fbc03a86c3205a278248cc91923ba288c8fe898e923324dc48c84f323f924a64ae91c912520b7c4dd49b989d214a425649b1a37a0dbc3bb80cb136202dc7e5873b133926c64ad8f7b12d525768e4892904be14240c08993016e0d1c8a98df906de130c26384c9022e26e43bb877b206e04e43d6895d0d8226c42db86430fc6101c2468ff31f0237da494c25f0a12472408f90ef0d6a481490582d905d244dc90480b7068e24a40ad81870e7a1c8c080811f1c1601ac040807b01ae02a47114929a3ce24a2905d1c9240a264c05b873b13d1480690084c3229d482608091191231481e8e4920509d248044b591fd868e47f48a9520186824802902ce4104bd480e08191faa08302148205201a29e47f6264870ea1bb1a2c75ac1011d693b7608b90dc923f0ba416f891e85c71a942de82e31db91f1608087c5170147ee27f8e771c1b38340aa502d8fea2e04469902ca3f319948fac6b506ba3e8a8eec4ff020639dc70691dca3cf040488c47c5823e1ad417c87c507b2382a1d2c58f0749477608f82ff02a9455e7d191459c720cc288cc11f010a0bfc7054b0f82c605f2402c1030ec7047c17c815484bf106c12f87628d7b02dc35e4711868a1c421e7c4f30a520e4425686bb079d1af605c888084bf097c8f386f111861af445d8b0f116602e440291f8961f11ec20591f905b20b7c174888f223a21e444e834122ae22a40c08885016e2c3a35ed1e704be1bc446186bd116602e48fd880585be447444e815b0682061c39e87a123e91cee0ad83411d6e061a35ec4f90942097c37888c308f6479c402880723fa0b7c447911d2232451444e86bd1fd2477235ec34102b60e3c34588c311521af439d91f7a3ee061a8ffc88f022e454c44251fda3ce097c37891fb918647e66fc8884a3ef02dc4424e7f9cfe22128fac46111091c3e38786bea3e7184420451f188c610528f7c2df022e454a8f6c7ad1ea9) (ReplayFast.packedGroup 6 0x1cc78544af885a38ca230c51f02e210da220c0eb02ea3df4793441981d605d47eb84ae85db110417643b18b8e0e541c3c7870f850bb62368f7680db10640d284ef00da230c24185390f5e1eec3da80cb0eae1c943ed82ed02c61b5c1a98331045606944e5837f070218ac44280b70cae098406d85b70b7a071c035822710f10bb6809888e81db02e47bc406d8832058c36b8353066214c40368e07090637643d987bb0f5a1c9423080ed1bd20bb44db8961016e03640548e4285db13bc2418dd90f661eb43c988211bd226b4089872f05da248c4d783530d7212a4789830501d60e0436b83870f2a08a4110807d0d650e1e31181c122f62852076c68b08c201b429a80ed06fe46a44db8fcb132103b61bf838108c2044c298806d1c0e37643d9872f05da1ed43ed84830a6a13bc07682e50d763eec4d740ed89521a2c76b80eb09560aac07689231f96246a076ce2b1af102d66f18a5280db10640368461137e40e41728a2d1c7a01be5298de30f5e032c7e5899480db058c2418dd90f661eec3d6872500da37a4735882501d63c4c08689b680db39ac3458dd90f5e032c20581630dae0d4c1988feb219a0a1c40f806d136e40e47e584b880db044c6ec87b30e5e0bb43dd87250f5a1ebc3b080cb090609d4277852f093e208c81c86a505ca3f2c76f8f35206a1ea476b82bf0b7201b4037838701d603b40e6817d0e9e1d4c0548701076202d406c4823822637643d9872f05da1eec392848309de248c18288250702208a412c17d0152036406e80b3017245a46fd89b2904720bc0758175052604c4793806b22d20e3c1148fc30802181c21b481f82c61284721810d14da12fa230ce6b08330694277881f0832118482385390f5e032c73f888488c310640ad8461103e14c408985351ef639fc85981830676381c2418dd90f6a1f6c4b08e0701661ad48b1862b2276261a29ac0cb0f5e375c6ec8a3c824703ec0914419834a227420c8515816e25c220cc81f0a6214544eb85271bb2044c3d887970f5e032c20c81828a2b0d9441144198a2a1062230c81f034a0d94277853108c2056c29a9167146622b423680b902263bea29ac15b034a13bc24185390f5e032c41288b30a6a22c2412ce7f02b6044c710818288c30d9429884611047459c4ea446189de120c29c87af019604e423081131efd118643d889508c2225a40fc1a509de3d4424185390f5e032c7318e7f110a13bc24185390f5e032c73f8f7b02b61ecc39787930f5a044c17690b303060cec05980b9131a37ec4c18961123601cc2dd88211d22207a410c0731d2d207e182868b0d6a024440f8073026203ac79f8823104a3f3240fc305103e25f44108fc49cc70694731889c8883131c2204e6389de120c29c87bb0e4a3e5c73189711f12274a7e2c10d1f99398e1ff84ef090614e43da87db0f761c942428dfb1eaa02cc31580d90caa02a47314f97822613bc24185390f5e04e40658f7e9f1302dc8834f7f93be25c43168f769ed704347cb47378e6e05f27a8c1a51ed61174236847f13da29241ff88c302263d4406587af1bc628b475b8a529ea3056c0c18e7f01663d427b5c9ed09de14e43d780cb132a39fe0ad8e7e9eab0ffc2428f9e9ea337ec4bf4f478e7a032c3d087af208610fa781d1790f5d3bae0da90029d733dfc0df453588da149c29a87af019604e475c4ee789120ffc32083b31e963a6c30e839d1be53a6e2b686db1d353b7628885349d730ff405c8f469d6f0e6c813817508653a66236847f13663f6c4d64e7f816e3f12721c10d161d12c625684b1071e03ac71dd1cd0865381e1b2916714791e6e184879a9bbb147c0bb4ccf89b2047474c43b987721382663c2f90202053a5fcc11901f205425cec9c506962692511c58f0e05287e0b190cc939f08fc64149cb8d6a3e2225bc047096d0db619b836c8eeb1dd43aa49378b763b9a499c4bb1e363a0a0b5c0f902d524a60dd81b705ad24961a28edc923314c403a49178b1e163473d47a38f461d040c148298b1e18823f6c925069a245a3dbc55b0c4111f63db847d08ca276a3dbc9cb08d6273a3bcc10120e11cde28f8f031c111c4628f817a8d87159c31045c180c62e721b4c6991ea10b8e02b802282d705ac5fc42bd85c60af41b485050b820cdc1a0836d0eee032c3d281112245170636185c105d20b7c49145c18d860b8c0ad82bd0e6e132c49185bd0b8226fc7b589ac86d31b0c17183410e220da2361c2bd1d761b0c17582bd110a1bc446186c305d60b8c1a0815b057a14c403a88b10d5e22a42dd80b70902061c39e87db0cae18ac316893311651b0e15e8ebb05c6453c08986c311090b8e17182df0ef21fb4388479b80fe04140a7477985c60bac16f82bd1d76447444e44cb868a045c75c42e3857a0b8c3bc8eaf0a0a14c44d080750a86275c22e848f090e274c26589de8ef31de42798ead01d647fc27b91c71dad1de64d0879b11391cee10c8cc685c70af47358ebb113a044c3ec42bd857a0b8c4dd811705be473a171c73b057b20a448c82bd0682056c27782e305d20b7c4919125135a11fc29c87af0196061c1b5c0b712c10b8e19b834102b613bc1b587790f6e1a2c29282e2857b246427982bd05be1fb675789a0857b13bc49486d7126e0af43f682750d1604040b1817f054a0aa419983091297010404c90c30469)))) (q (q (q (ReplayFast.packedGroup 6 0x11740df8de320c628920dfc7bb0e4a03640548f02830b04c46ef81a50f2a11040c286a902c61b5c0df811f06ba0c0c16a8e13066106fe0c2862b0d521b5c3d0848313863fc429c8de30a2214342618a2101721e8c0df49c3890618ac35487af0272270c4d983451d1d270e05c90ed05d91e864df8a49022e0d1405c846d05da06242868f58830b1aa436b89cb1f460cec4e184831d1e1ebc7f885391bc6144428684c30982061439e87a123322886510898f14813a3e0658e8f13663f2c4c649c38d5229241768525097a294a220c131034a377c3ca850b0dae058c50889c31d22281c1ff8ec509b212845048fd30f5e1eec3da80cb0e4a1f6c75b862b12f63f2c05b89a901b60c0c03581550caa18542204eb78dae3b142508a090a4a1aa44e589a9022e3bea748c9c30d521b5c05c8e910c560bb475b850d1d713a463548fa306763a4475b4efb8dae3e8c19d8efa924b195c32a85b70c2a24943684f07868e02dc1324efb9d8a13544108ea10166117477d4f0382022c3a77dd07908850bb605c846d1d32110c19d87af0dd2032c09c862b05d9377e09881a500da1bac0b186d71dd2292c509846d1bbe0d1c4cb4ee98c86246a75bcde31d6e263c5044ee7840a09c275bc9c320c627da74dc3af1e8d377e74c8e8f1bbe1ebc4c79063145d28863b28a209d3311b422189990f5d3a5e33a866908713a463d78e8f88da2662296c7af1e8e04e42964e8b9d1e14e24dec483209e37624a7c38d071210da460c6d70b7210d4219858f1d351f3e7818fd2843f0ffc8b94131830214c40d586ef00da39ac098888d0de6220c78188c08263060429881ab06a63fac73581630dde01b408984f10de60e04745817d1c8603ac14982911c7a1ecc3978ed709e203ac71e87b30e5e04c403581630dae0cc446684d71f461f3c10f894f137a0b844a84e8b86a60daa6efc52514a926f63dd87250f661cbc27889210906377a4a7c9bd129e33ee0388cfa9cc714447744e5789fa3a0a6efc071026203ac77f817c9183257424188c09a5f2b942914cfb85c204da4ccc139019602e40c48187098e3c524aec53909e2231248dc3ff09122574750481f8612207a3e2c50921dd13a62ee8dde85d3032c3cb8fb680db01b41748531030242521e7c34d13310dae36b81630662233471c84d71f450ba6174806d0a6206040d58cfb1cc613bc1b580b7189239ac4eb8e7f0f8a032c72b8a3686d7398c27789870a4e11e429b87af0f621ecc3dd80cb0b9a1e4c3c08e8b12e2056c1a08d2f09d2246c3e2911906d60f3c4c14e8b9cd6398a734c5271e5a39fa731c4ef1cc602dc8f789af1893149c23c85370f761c946244e6389e613bc4b081171cb30b7c8644cfb89de33ec3d780cb12f63f2c73f89a91cd62722724c0ab0956376a1e7c3cf06dd377e2e8856c8f8b0be408f87c523f533ee29b852713fd25a66f189e49067100c05348318d6a0d743d3c6d710663e8a311c3410beb1eec3c0836c8b73128c7ef436b9cfe2642174c6b900da1e54418836b00da13bc29881810356188c6f187af01960ba40ad83411cfe41bc0c380b3131a0e8e32185b885d301b41b58831030214c40d586231bc61eec39287b10b9a0e8c17c810109de1e9c17485f5071e12b434582ab009239222fac4611be625a2174cde30f761e0408f86b505f244dc0808e6b09de186c30e85f50d160a9441c82831cd215b41b782e9125a470c7e649699cd605f40548dde8beb378c3dd87250f621734292811f0d6a0be489b8e6b024625a405480ad015e10b46ef8cfb0bea3a226efc70113bd1e9e1b588311cd61e9a4b4c66f0961188e1d18e6b09de25a44f2815b20de29041ff86430fc616e451280b31cb2188a4b4c347068225a21d1c11f0d6a0be489b81010246128427f8b8121f205541d18ddf1f79392670e859722320eaa71ecde30a72120c5294e339fba0a826f5c47f090628b24f8c46d13e127165c0839b13ed270e2418a1092ef25dc4e249258b2610da419c163228920c627788310c4601b43d788330196270a419c925020201b4419883106d624940368dea9c5706ec8ad4deb81521eec39282f9023e392423f8fc912c520c6492810100da20c46f189f7204e2822418c7af019601b441889c39cfe25ea4bbce7f12ed20c61b58925020201b44188833961e2722418c2f9023e040409180ad015e392441988311bd6270a703c07b1c1537ae705807b004535e61ff845693ab120c29c497d8a1237aa492c06d0a6206040d5488785d6221a456c72b0f1112b629284ac912f0d044924895894e1294146482187fe257422d436b80da0dac410482d86820db2412cd831b32090c6a14823895626da410c6b90f2b14c437d470188da47821b5c1810a6201b40d5810109de1e54380882313420dac0ad8341030e032c74c8e8a8e0326a44e487011ef6409c06589f70f5e188a3cac1810a6201b40d5810109de2c3c41087951047045c16f834521911e560548163105e20b43ca89b71bc61eec392836b01b211b423f89b31dce26b2410c163030214c403681ab13521b5c4108a091bc61ebc0658fcb12f520862508a6d1701207e0428e0a8f2b058c2508b81084a3d0a380c9a914123c1c4e4462388fe14e22dec5e907dd16e61ff8fe28a6b0ffc24486411be6187430d8e9a80db1bcc036452f87fe121475b44b988fe) (ReplayFast.packedGroup 6 0x18942f783f516a633d482f864709e616fa2f7cef50b4e0aa48b685ee8c8f0fd424b864703b62d2c3f688ca81df069c1f5810102f214840b0850502a2047475d86f10dda1f344b180ef0d160aa40da8f050aae0712077cebb034e14140808151023a05e43e6814f0256324c6298c9f194a2ce4070829b004e03bc634872b03ea1d1c74743eb9efa03ac0d3817902c23df407581a702fe0fac04086af01612e7608e890e87d73df407581a702fe3df407581a71e2a1bb437883eb0a0a00dc899808b1bbe005c00c811d00ba0f8c7578ebb1ef62e045ce8ca5232a3da414d851b09c23aac2c6823318fa40046344b9d8dea1bc45528c9f193613842df84ab0dca326444b8b9c9eff26e42914f7d834e04046294f7b88560f8489883a69ef3091467047b78aa21eda7bbd1951e61258e8db91b5034e04742238eb292ab258c46c834b12a93dce08f8f5982360d8a667c42d0c49111e08c8cce8813182c22384089eaf19ec1374e3182c60c9446645f18be217bc3568e309bcf3d5c6f38db70c9a36e27abcdbb1b7e194c6e04ea399e6400469e4e05823e0c1c7498ea30ef213447024f5182ce065a7a3c1f103d6337231ec63d1f3d3cfe0c880c887870bcc1e1827a829b009c2b983cb09560e5c1c385c8827b053409e84e0828f051c01c8217232d266608489989e5f3cbc2b64f3380ce077277dc3611df53cb60378eae9e2b14142a14f1382363c2e080830d1ccd0af603682bc9df7049c2864133822a0b940994edd9f9e1ba26f2c4d9099a3792769c61d0ad917de2d685f69d7315fc75c4935926a3dcc4524ec18b120eaa75cc4ab0fce19fe33f869486333a9465b83130632320a75bd191197d3a96189831719092cce59981ac9d37328c60b825d18e527ce4f9846914013a66009800b01152f860688bb897af004c005808697932f845eb824d04862f22748c0e101e109ee340827a8b03160401881ac9d1f15dc0d649c38562270a71ec1e50359372e6e58541199538ce16e8ff89c2713d47524dfb80ae40820b2c165032d377e0a98fa5029d1c1e07084ab0d0203c4383869299bf03840774a95803e00440584a4b803a003c0584a218b263dba501c5070a0612724eec40508b5276e00a801b018d272e23c80ab138f1ffc4e2d04d01b120864108c689387152c396908b0a9209ea4ccc1752229263e2b885a1079a194c2e349778aea14ec1ca87870e9d20c604f8236904f002c06344c39062209a1e9c4c3098e0f4a4aec1690dae3a147a083308d671acc83081250339249627785388d7f13dc17586be9183114c22b83bb0185212e0ae819a906320c45fa824719bd20c6124824b17d5209e67e8bcb049a337a410cc9f03e63252380c60f0465195e23f91068c470d0c1b745df88f23e1c7e545d58d6a1ba2286c1a31bc113061e58394887f38cc1524419820245921dfc12905a1061e0b180ad1fe9060e0ad8341030d03b641080ed08da060c6f18a20830703b432b882108da120c0c1862300de03b426086eb0cad060e0d286eb140503b60c180ed077e0d0429c84c30f4a032c3bb836c877f060c31180ed81da20840d28a06830701bc4ef80ed830603b41a0882681db209c410806f01da3f4c3b289d3131e2792076c6570676060c1a286a91042142c03787af0f7603b4392862b0dd2146428e8521134220e441b811f06060b546fe85b100ce1c0436983bf0152177c1ce8f33086d060e4138821034a060c7e98765138a28220c1c657067620c41a5815b01721aa4410850b034a01bc3d787b1019604e407685cd030618ac37581110986131c3749101087e146428e85210a1a37f425e897708320ed44d48303226e0b442ea86d30da20e7414b858d02aa0f6c218441986760d2c0d28531093610644d486a90a160c0c16a815500b616c41df48319042069403789c88bab177c2ea86d2831306240c384c31db903b609c80cb01d9208632b853103021bbc0d5465780da195c2368a4a8caf01b452588270cae20840d2806d06820d344bc465790420694037806d138e277423680b9106226643d78fd313c6263c4e887dd0cae14440c34831868e25ba413c999030b1ebc0c24821837e01b446241bf8a62060409581ab0dde04ac0df47e59da642ca3e6c1632259114628f8450895b139425647a389ce3fda3d0c509224d1e56165831d0f9a1f9411b452f85ca3b02220c829086506fe2788113030214c40d5879502b61e840df852f1bf61bcc059818301961ebc71e41bf8f2a056c08981810a6206ac03686f308821ebc06581bf03051e863ca81810a6206ac03686f30f4225743d780cb1cfe265a3d0c48308fe28aa3cac06f00da27ba32bc4ed08fe02e474d46458802184a260c48308da276a220c4f11bb214e42368a46837f02e405b898a830b02e42368e990a72144428684c1030e3d5c8cc4131813e26c2037c4411bbe04c40c281a50f2a1e8432386450c56058c36b8ec5094a128426c83ff0d52142c2dc806f06ba0c0c418892911823ec422e844d037e26544c88de30f6a1f6c49241bf868e02dc54a406f8c8e191431581630dae3b1425284a109aa0ffc354850b0b7201bc24181bf1bc6418c4258a251f6212141ce9143086106fe279850b0f761ed40df87810fb602dc1b78657104e0b642db90be80df01bc4df47a182c61b5c76284a109aa3d544108ea10166)) (q (ReplayFast.packedGroup 6 0x3872164c4e10592077a34ac5a10d291c1e2ce85c70f82152c129853a8d2b171c83a8b968d27010c5368f4e8c7306c4049804d000d15ee2bd87068bfb0c4414645c38cf61bea2a7c1ef0a9d09ee2bd80030486273c30a8f8d1e92325c020827b03c6082c106820f03f232b459e8cbd18ee00ac1e5804f0b42153c1288c19012a02c420584c10f0a1e2c3c6854b0f921c6c84585c905ca01da2a7c5a1079600ac2bd89770a76185c83b45138f56171a13dc615139e3e347a480410006090c64b90bd232632f4661827b18aa153c656828f195203846568033095615ec1be85c30fce144c3c445c3878a385c65d454f998612ac35d85c307820f2c2a78b3c8b8700cc75c45798f92170a2a7ccc30d76022c046805900b63c2c7538c7703da252213dc2432326330c02081c50aa242f465e8299052632b4654827b07820f2c59e8101011909ee34086bb0486325c2bd827b167a153c2bc864b04e61a3c1bb87e1196e1cb484645798b9607b48508c768a9f1a042bd83850bfa06c43e0872d0a9e42342ce8cb704d6330213dc6bb0af600ac0fb827b072a185c34787590b9509ee3c486390d1d000e4e7861518ce1a541e08579190e000c6408f4918fa082c349829918a1000e30a89cf18ce1a541e08579190e15ec3de8a6b19223d2402090bd038a322c2a886bb0d2631441498c7f0d021a3c3f087e90a961cb43c58e2918e21f1c1ca8003005609ec59b82ad21511f1e30a89cf18ce1a541e08579190e15ec3de8a6b19223d2485e8c8b0d7601043498c51052631fc340868f0c721f1c20586170b9607dc0588b3702022f5a349d0bd191600cc3494a6b8b2a07140208f488f7b15e464386950782273c63381e318fa08340fc8b3718e200ac0278fbb139e319c63e820f191607e463885a10af2321c1068b3703c61ef464847e780661f9a2bcc9cf18ce165c2bc8b3719da31f22bcca6b1902273c6338e1d03c61a541e0857919220a7c14a8c5118fe009c09680e118fa07e4638804f1f6d29ae4e78c671c3a082c63e4579939e319c70e857918e207e463e45798af2273c6338e1d03c61a541e0804f1cae3144013812d00ee1c6c3d58c7d041e322c35d8a6a938703844e14e578af2273c6338e1d03c61a541e0829318fe0ac463e820f19161aec2d08f7d1e111a564e78c670c2a3e9459b8c7d1f62078c10781f90416322c6388c810ae216847de8c870b2e01241d584a91d22324435d8e57052631fc15886952116152c3f04e578092165c7488c910d760eac1e48ea718a2395c09688a7079a32242158f489d2301242cb83ab095212dc14a8c5118fe009c09680e11d22270c3934fbd98fa273c6338fb1041e322c0fc8c710b423e9459b804f041632040f1802b07961ef46488fbb853e0a546288c7f025a03847dbc07713861c523dec3cb0ae21aec0a685c918a21f0c14987bd212e31fa7d8c9cf18ce18547d88c8b217a3d227d8cfa5166e273c6338e1d190e0f2c7d88299190207dc49d4fb19f4a2cdc4e78c671c3a321c1e5802b0c2a31447a486939c3a321c2bd9193192212ac3f387890c721a5434986bb0d0232041478c7e9f4b31f44e78c6700761854676820d0b2a165c6488c871e923a6404680b1025604042058c51115b1d3401984ab11593e6e10b8268827f016409f80869deb0f8477a80889f2f038485b4f499e922ef45db824317893e366338c6f048631aa75bceb7139f09244e74f89966e090459e4ced807633b2641cf8918ce091c6414f89848208f46354f878b92403403b4f7da0ea17227bdc6710c493d6664582411979335e66b8f8d19a93d267a48c8d048232fa7a4c24d048a320a78acf151e7731f45dc8241192d3c5678a88d4915b22b407a4f178782022278ac04101623c4c2c88aa51baa180c3134f1398fa32841218c968e1312ac01980e10e1109f6352827c9e0b01cc17584810b760dbc3bd87930e5e0f4e1e98e128a5f0454297431b866e0c6a77ace77074d3b8e03080c69da33c8c27042fd85fa3cea75dd04d1fb13ace1f18019003e031a758cae115be0ac455f4eaf864e3d22702cecd025d377e285830d02a9372e4e284429aeb01cc78b4d63833e3c4a689cf0502ad33d60dd81b7059913062ba84c097f305a436b835f066115262a481ce96d3067c1f149639ac60f2c5b448d78796344a46acc7d192e08ec63448cb80da01d244bc33f06d91fb677185368f37069470246478dc2148a2f7ccc90c9a372a1e1c0170613007406340ef81de0a9e37a81778de209ba077c6f10a0a069c3768f1501de05dc7578ebb02020c2489291230f3617bc7bd8f9d2272137408c82a7090e44bc2049129012a3802153cb81061246cc0808497015a008c2b4828d087d05de07786f10dda191c3f6808500fe01e40f181a702563aec080830902ee46cc28f87cd1d66155c2b4856507123ac43518621054e10dc0fe90ff1a52368c6318d9d1aea35f407086bb05620f0a3f6c08500fe01e40d38505220a040c75983092365191e07781a70bdf04047d340ef81de069c87b43eb9772033c59c40ef834e0fac08080ef1d761bd475785051eb205422dfc563051913ce44b84f311be0cfc46a44f3867a0d0c46b44098dbe3754204852281df069c1f585050202054408d8ed11f362fe475d8eaf0dea1bc43768f1502f214840b086e901de408c0218041015e) (ReplayFast.packedGroup 6 0x113c27384d50dce1bac83644e789c2148c0319058889f13647b981630c8d101e28b8b9e8327104c588414583224554192837502ee14c40d58e771e7e02cc37286e70dc2391c33d81930a2e147c203844f0186017c27084e3028a05f405484e70a6201b476b881111f9139e4088a1c8327114c0c98e90864b3cfc1ba826f0dc21b9c1ff867b03263ba20bbc19106ea05dc1b1816309ce06ac8aa81011e060c9405844e79e7e1b8474886e70322150422985171c4105de1ae81768823104458a417783220dd446581771dc224140598a3b149e14a439c84e691971b840c891551e7e0dd42508e770356443c0b78e211dc51ce60d5868b0e721bac4658a588e7309c437d850505fe1b42273c9e9149e24345068a3b1452139c0c183910e713bb673f8986943711fc2418a1a9197232c4864ee38942148a76bc9c50a713aee00c801f01853ace7cf8e51080e3e02752c509010a394250cc47b090628620bbc37502ed3a4626a844f0a4539d604f80c2930347444c049058cee391a47ec8fd08fe2412710ce21080e030a723c37504dd388602f80630a7e388251ac5410939287650e8a3508fe14946e54e218dca1382192c013003a007c04a8e2286470c941914baf975e2fba6f6c1691f7d34a605b8e209a07007c00c80c323612e6e1e58b9a99b7157c2ab85650ad243521cbc3cb072d113604a844d1dc52556279895492bb0d7c4ae4977805625da25cc4f5097104ce27b8132923f027c74847098afe1c2217ec11f05f911c629384708cb7007c48f463d8c02196a202c4050c791f9e2bf87e688a3145c22840a5814a47ca657ceed0309326636b915697b304548ba4b6989e23fea3ccc5270f31271e0b68f98923f00747e0484989e23b5a415c10d23151bfe0f080650dfd204623c89c683131c7439180cb0f6a06223eecebb0fb92036265836f0a221dfc73c8ff0901704b403b45058a0a142c37d480980860eb421790251f5d200e68181ef19b51fe632789be8f8b13640cb41998a4613640cc473d97b22fdc12e8ba68e7734a46d0825d187918de6f684df1d0917be35281150f5112fe73d829f097511ae1498295097d10660558c0c86db141c1fa41858b72061441c435980e2036a183c1690dae0d7c76e4185830a20220d3c52102f506161b688551092069c1ac8185100e11ac49287af01963c2a0d3c8510dea069a0c2c1a7030a0c442b4802108320a3418344938006307a1b6c6f3034d0d664088359034f202439e883f0bde069c7168e46834f17bc0d38eb31021069e39e836d0a02124c404883f030a21241c4838b0346069c406880308de0bac2a083ef07e246dc10e821b22910db62f7836d16d2202a2f7c83f109217bc05c873e8bdf20bc2498855030a20fc39e880909260db419e82df10920dbc237877b0f5a1cbc3e2885105be068c31b86af21d6068c2b285570dbe1b8430f8caf193217bc39d830e8f8b0e241c5880b0a0203bc4018edf1cea3cd2249c49306db20fc404884909de11b41b644938e7a124c3fc87c50e791fe6404873d107e3a94249906521e220ac48f86370ff2202a249c49310a13a96404883f109220bc2de877f1cf211b449245bd85be0cf41b74493871200441c580190a0216f42498ea49ceb01ac7a94e4789460e2c403850921c120260c288568e7b1cf4404481b85ba384a39ec843107e007c00c873d21d6031c0d186e110951cf60778849100e204473a873d0e4611a40398e469013210c428884908ca13b441f836d8a721eec3c0889706da0d0440d880886370cfc18d4ea5810e0fc272ec4f9220916f61c4838b0a02124c2de4185830a1bbc41f435986b2006400f8e5c88e313942384cb7900e01cc4214cab996e3a946554f0b82b63ed272ec1a1018e212a5e4d0f3179118de08d801f003218da0c2c6ed10a23c2c40883411092397488081110f4a032c0c24e5d9cba201a785ce5d100e3ae608d91009d67049c7594e5d9cba204408987a501961ebc25e884d1bc61bb44284e5d9cba2da44174eb787120e34218481b90362da61b0801f0032049c5b44e5d867a0b743768eb710a20cdc72e4eb7909a13f488245b98dae058c2dc4b69818e39c2183c3890ad20c1c5c08101087d18de0638b688c6b3adc7c645478c6a151c31b4e95831a39f2748c1911f013a3602281c497873d645e148278012209a594c0951652408272bc11505ca40c474690449c9b3b6474a41af835e168c1fc4e3185ba188a469ce3106651fde08a87f684fb09f43bd47f780e613d416e87f5a38e04da399c0730b76120474f87f50fee234c39983d29c53148c2108f4e99f7147c2184cc382063a9c27f819f02ba3da47264335a3ea0d7436b816906b63d0413f83349983046c5b44c9181660cec4254c8ba2163e8a633c1b7036a088262ac6ad09c1314687482a28bbf149c2ef44c18056130260ccf4716b929ae0808e2a939f349461b82511a79263e27887f1822a33ea3f4c48d1f3d1f1e7468e328cb7161432d86208327064c04e87bd9182032213dc42b1e19000e4e780030c2a3e32001c7bd04f6000c12186151e9232e464b8cad0b2e387467681e3041e07e459e8cbd18ee168402787c719760f344c787c10f92152c38c81cf056232a41498c550fc304b401380768f8f010421580b10fe2025c0bc47bd84f6000c12189cf0c2a3e3465c8c970416))) (q (q (ReplayFast.packedGroup 6 0x76e0ed81dd0d6a0efa18cccab0632231c18a8c7e938f047470349778d4a37d24aac2870d11252627e8e7a927333f46a3823d17e923861a18ece911b193c650416d846a3f1c119816d0a450f3e2798955079e0d241a788e8879f0f3c470486f90e221bc446491d8466271c11a488d85ce0b6c44644f588d225021e8c4f50f261cbc7b183d0920b0d7c6f648fd813e031a43bcb3901a6305a438c8fd10e221bc43b48fd91fa2474172893091fb0b74437892091a3199c37445898b2233b421486191c3a083c1fb43d78b120f5c27085ed09fa0eaa467c2890d11232e27e84e0832b017c0ca45ab949a16ac27284eb1179231e18c8ca890170e2c68181848e9b0d344cb474989de139452a47458b621bfa384c347067e23ca220c4410c49064e1a1897082af055c0c98b188cc30c3436845e186161782324c4a509421a8a161c4a5094e0c74161828c8c8f129425090988af715ec58d457d953e2c7c2558b148af72c7c35d8b028a8b145c250879d0c320f7c21a44118372129425186070b2215b2207c76b0ea10e963008f30837b128426a84cd14460e9401e83f682af103c208414d829a2b220a8c4d9099a05540ba8156829b06f455a851b029a0a7c0a8826ba32605f20a8c57d14c206f455a814d053e2a6401381e303f2082c1078abd159a2b5c02785a102a22b4c1e5880b0e2a152c0e782b1052a2b2a0a8c04f037a2ad414f8a99004e128430c83c1052a202c1358aca829b15f40de8ab5094213542668add029a05440f181f90416083c55e8acd15ae15cc35d85450f3a18641fb842908562b3c56c824d14f5151656b85a114c2013c0de8ab515a60f2c2e487c10a96073c1588293159505460de8ab5008a2b7453084d509ae133470e8299038a2b4c566858b15ae1b441fa86bb03ee15120a6c1bd156a146c0a68acd0416054456b90bd02f9054654c81bd156a0534566820b1c3a2b4c255857d14c2009c26a84d9099a16dc1e583f50c8e04ac0a8837b0c9229ec8628ad9051e15ec56546498942145c05480ab142e10cc21b867304e5191e26a84cd0afa16dc1fa8a61094224d20a6c57d14c22a6401381bd156a128426c84cd05b204b40aa864703c607e41078abd15ae013c2d085730d760534569861907823e1a323c57d14c204b40de8ab50942387456984ab10e607ac0fb8abd1f662b5a2bec57d159a06f455a820d09ae1334324829f15ba33b4858855115ae1b4435d864712a1192654c857d159a06f455a820d0942135c2668ced216238742a8859515ae2b4c56e86d109561aec4a4864783da428455e457d837a2ad4106829b15ba0a6454c8e1d051e2b4c3848aca8a9315dc0f485a10b8d14a63a684750fcd09c61e0808c837b06f4564826f159219c413842cb879625da0decac9037a2b341bd8aa284ef146c0be41bd959215f40de8adb159e09dc1b3864684ef09dc55e81bd15b6424453085af036e0b6425284a309aa135c26682710c0215b42c2858d0b1e2b5c56e86d115a60fd435d83cb13e909c62948ace840b19840f8c6010c9106f628b84d50c5606f40c0857d03e2081470b8453019108162be8277157a081456b86771dcd081626a85170c56116c54881f10afa385c1388ad50c9610f43a241f18c5609dc55e851709aa078c101820515ae16743a4864b0ca2193456a8ad903e2116c46541bd89aa145c31581bd08b607c628c84d70a921ba20dec1bd14c207c447e862b04ee2af428c84d70dd20ddc1658ad70cee42e47af88c7119e18b446842cb837a29840f888fd0b3a1d243258270837b23f43158277157a0b640de851909ae016c84f82cb0dd123f613b8abd040a2b5c0f182030b3a1d2432586510c9a2b5456c88cb9546135426685410932126c21483f48e9329840148e8f0e961eac2bb8acf094217142e386bb07820f341e58add15aa2b4c7d484290a510b2e16582a120ae2a8a3a2c1f3159e250c33885288afb0e045514545879624e213bc277094215142c1857d0aee2b4c56c8ad7075a41a43a48a7a8a8b09dc3a285448a930514551454583ca15242a28ad3006a2a445998adb0dce09da39cc21b04d115162a287388e9329840678a910e8b2a8c0a28ac88a8b1d2c3d587490e320794250804311962b543a28ad720d23b0453083c10052013c40585449197010c250827b08562b5c8c683a70b422b741e086bb0b911d1625083ad15b2010c2d086530b8e17141e086bb1f1e2b722a2c545153115262a484a10e8909de25082770e8b160c2be8ad315b20eb439cca7b048e2b3a13bc2770e9e1d142a4ce3d006200bc54c8a7b0a8b05d4551427795a20acc0f284a104ee1cb43a185491e12073c56b85451c7a00d40148ad320d229822a4c1e5094200040278e3d1d1e29842c18ad720d22b4a13bcacf15a20acc26b82d909b2071c16a81e50a36146425284a706620a34565831304ee09e4002854885c700dc25184a7012a0b8a323c6e715a118ce2948abb04862ad2294c24904762b62273ca9d025a29a2227ca9b025a298a203c4cd0a450dd62d19085064b1dd4319426b93861c520bbc17704d62f741218bea84d709341228d3c82ef2fd46a382411b0d051679f8145120a06441ba81770356122c29f86e71d6505de79f8145120a06441ba8f570a123a941358eb2828b1b8419281770a6206441ba8f3f03560514354850b080e) (ReplayFast.packedGroup 6 0x3fbe4428fed869a21b21dfc35d077d3f8e1b08ec89fc302cc77e4fdf81963f2c4b8410585f2047c082808102a93c1e0138f069fb701cc8f24b33806a2cca3e5cca50d76327a170c12b0f960b844d34e9f9672327c0fa8c68826b12042dd8073026a3a7a7eccf41202d37b61738dec9ddf0c0c7774c5980063162060c127226e03040cb4fd78dc21a4a20cc47b0c2e10620c9c33d03250f4e17585bb00e612041e94e07873e381a7eacb3919360f2c64f4daf81aa2e9a626c7cb10e10a2614480e8981f000c5a14bad981e2eb406a8c4c981f034c0678c0e85df103c1774b83970636ba613c42d093908f6618823d184d2d965b28b26872f00ac1cb4a0188c611e45004daf9b6e2e141e58dae96cb2d9411e8b4e97d73f545f5416581562faa090c12102c930ae1c5838d18553f5661b80d11b053ef67de817e9f9f2dbc5f580d51b053f3626c81549f8b320c5de4fc1815a03dc7c54fbd82fa05740d54fbb83fe162c2d6c5ad2171188e85286229f6f36146bb81f716dd3dce0a48fe08be33dcc5b745ad8b5a426c03385f09f6b15442a990b503b91c1612e85fb0e093dce7b98d829f67356482e8c02921f0f0424e405980b2243a7d8cb3d177a3eb606a8cba9e8f13f428386188be301942f84d2d8a0e0232680cb651712091459344e789ce2bf260ccd511b5608fc6804a19890228625becb7d183234b25becb7d03ce3d1c6804b7d969e07945be4fa982fa196c28d81589abf051431a4d0f9a1e08fc6af4db180c240825c1cfa91b620f345c14fa9878a0f1c5c34d0b9a1636f27d2cb4f171208fc5b24f7d9efa36e27cccd551a0e08fc6d64d5b988a2ea41258c269803092c6004cdd99ba34da685cd0b047e356a7c7cd2911b93e360a281789f0f309c11f8c30811f023c81048cb8942232a684cdb91a12092c6014f7d9ab208fc6844cdd99ba08fc6904f7982e2182c4dc4e6f9cde2faa7b9c0d3186d3dbe0a5813b09c1050e0a181aa9ed33c8c1f14f639e4606724dcc9b91e1917ce2d3858b0be53d66194868705193cce01d90a68eeb200416947058b461dd2062c0c51e661c127a9c4d71e193d3e415879c832b027c0ca4f4d8bf60dd2799c05f01893cbe039893a953b06440d5491f961a2c1c2558a9c827f016c01b813e892f0f0424b45499b5a247c65f43878b0600d41ca83870a913c761e083a8864b168c19290929e1b05c42914f0983721b6c8c04f07825a337a774c6d702d9250e10d826c9283250c24189409dcf0f3438345f7841217da164c06111f904fe09f808b07b60fa41644a1b88f2286a772c55103b93b4e04c81589d9f19348434ec1813e0562759c59119d93a962c78f6e8b4b0acc78440558b4a01540e648f7806e05f246cc037232d22f645e80b7214522f647b80bb11b122ae05b89668eb7386c3ad4869915621a403a88bc8aab15542b186209d47000c65f49d9997e27646354e9197fa34041258daa9d0f284430b89fe9cf7093c69e4e07891a381c8b746c18d4a0b7c3604df59bea239a737cb6f019e30da3bac1cd0eea18c2723c6bb1b09221e16f89d48eab0b7c44341af835e1d524aacbd508611f7623f87dc90df2b2481445e18d3a178236cc36510dd0e5e2ba83968c931b644aa46478b1a19221d2c65d0749161e2c386468cb7004c32d427b808609ea202c48d080938f631f863b0c8606142b6470783de1c1a2f7c4f70bdd270e0f589c287d70fac60b4e218fd60fda703c4db0d623d321bac43d04ba0dd26fac34311b91ade1428f1087731adc1dc4def918a0b744e04bb187160e345d841298252074c1694ded80e22cea406c2dd068a2032681c9db1bdd04de03882e7026d33f636d8f2e99e31ab417d86d0922f128448b82b6985711540c249e7831a18824f0c509208127661258bbc939b146c0ce495f84ba30aa470c4e10b623cca418c1c71e0d1fc63f8899f068625ba405c9e11c651fde35a86d706ba23423f8c33f067a257a387c6d51061188e61b8e871a79144e210852288fb0e34405446788fa279c23e89cd08fa119c4ec42c19c663b3431140c19f5a030401141c989ee0bac1a181150d4a1fdc1b788e10e1e1ddc3bd87610f5a1cbc1608df51c661fc40e485731f2e144c3af4ce185be188a655c6b105a132a68b08498991b147428f832e9917120406d4c7f8ca236124eac4ef13a9317628e8432843f015c10f4bd58c363b4a5e5c58b0b2a1b425d8c45b03092e7e24891d896b71aa43744b4b8166231a4eacea913a92c661af86d702d2137426d84d519163b1a588cb111632342c1268bd4963309241258c049623304468d82471b792b760f48b5a95b7430426148198e02233240bc1b5036e3b941f98b4b102e11fc40c4ad9976231941228c5c8fdb13c43f64ad79a8633e411d8d8295ab0c148624ad384763502568c4cf09a216d2567cd8117de09046a04acd98d22b2e11d8c7c95930e2c1c6845303092af67518abd19fa090c6704abd9d4609248a04ab5842642f2551c4531e823f1c22a4a999aee34ec11d8cf09523044c77c4a7b8132431a530c003196529362398391082d28760018c8c942f0ffc32049399272285c1258f78942f2f2c11f8bdc93eb154478e49c582c60cc217ec35705f9231e2418fd51bb11f3624189c51bb1076e0ed82cc877f39bc8fa827f03b716bc0ed4015854244ac0bc80150f99)) (q (ReplayFast.packedGroup 6 0x7dc0f68c0f18f242a43cd91129a8336ac35d8dbc9a27344c6ce4baf975e44d268dcfff1a3644d25d7cff7049a2eba68dd037175d20e641c8d1b0486362c7238d769a37352c69d86bb1a89344e1218d4494a32f5c05848b7916e2942684cfc5192d33f6306856c99e31ab4675c80105a900460088cf08f4300443d04cdb802240f265bc0111c1d175e00885d6818300440604caf8022381a615c0111f811cde0088736982b0044784477580221dd25eac0111da12f4e0088f68979b00447b14bcb802233f24aac01112a92f1e0088bd48d4f00443534bb38022344a5d8c0111e45111e008844689d300442744535802214d24ccc0111331200600888008c1300443044b9180223f0a54ac0111f151a5e008869681ef004407b40fd802203f2521c0111d551b4e00886d2947300447114a338022382236dc0110db528c60088e108adb00442b640238022008a50fc293065520e66ce88391af91b0e2ac86c293b32f2c746494f929e346c11d8d6a929f09241218cea900f201c6844937863a0a8a403c807049209345e949339b3a36141268bf29197090c6a04857849209345e648558c522f22428c01109c23b440c78e0283b70b340ea81da909b1aa437d48458a161b4241fc0ad015e20fa421cae51de22a6a41fc0111e463782417cbc7176e09545df480f83f242ea403cd19048e3032339cbb313b117b601880f48ad326fc30b89ae8acb13f4872893307b2232a2afd14713ad155e2af855708c611b451c455f88de11ec2418a308aaf290c23c8a328993000c66944a38d6a06dc0dd8361024e0b5a23ec6d7143d0e363398bc8871705d41aa4389880e150a1aac1b91dd5061600881e1002601847b440218346403a00fc0ab08f2037200cc01103723f9a008c569071a0e240088019108a20fc5c091051cba201c27d88511e060bac6eb884309721ecc26487ad0f261cbc7b586be80330e342518e5d002206141c58e890df50046008838d1cba2142008c38d0946441427d88430ad200442b28021003e157c2ab8019109a20bc1aa880f00da08d423e800310aa18842f691ea909b0e3488284fb10860e245c08807207215a62518856871b15a454a838d0a62128c0088021003e006442b884500ea138c4074569871a15942ab8caf0de218821c6c185071a0e2c2b491b110a221342b48de30f761c944a7884508f224dc0c2838d01663aec06d8dcb01522b243f18cb69593067c87b494f830a0e2c7448568926f1494426456989461bec2b4885090731aec6d145698aca155c37986210ad202a4055894f108915a642686f310aa15942ab86210a4a128c42b818509063f4c3da87db0ad23adc2428843126e18ac5d880b3205115a62b285570c4215a425186a30022007c05890ff17ea305432c837d0d762ffa2dccabd070218d217ac2f50519138e0ae81a302f5128e37584a2895b0f145c844a38aca155c31086ef094612b422e84e304de253c87f914c89c7128c4a786ef095a280c00885571d7207141c48565003e12742f58f7521ea363a256cc2b159209bc7a0817689471bbc25184ad0b7220fc75183371071128e54a8eb708ba32bc0548389071a128c2308f0d19b61bbc0d5838d09460e2c42886df176202cc0c78dfd09c63b5a75cc565003e08d45e44d8f846a05da221c8e50885336e75c847d0032007c061855f21c6078466d85650aae08d431086ef0b7209bc1b183cf139e34fe69f82431b1d3c0e428847910893686200818d0861366e5c081030942058c36b869302f933c60b581010cb63e54781469d8d3a2f2c15548d38dae058c4698fea98df28840bf47c78f8e378a614c2ab216233c22ebc30b0bad18de039876508fe3fea296c1a308cb0d7c31b43af875e119427681130a5a418a1f2c3d907ca1382611cc231b2e36743278d9e9847308c32986511b41308e6cd8d98978b090c6114bab97562e8c1268c28975709241238baa97672ecc124824717892ece5d9824d18dd40de1208c5b095635027e2cc6904923282706c2411a7d041e27f81069907027c56dcfc71be2148a513c295206d286e56d8abc9433320c8258fc4820f041c7064475943628645138475147132362728e688f431e84729499d80da239a3adc75b046d25ae3298d8491df323481a832a869f01f48bf434b869623bc1a5896b069e26727f4c1ed18e5256e1ff91b091cb149c2928a368f43040c7f487a090bb226c036885c8e2713c403887131bb1236e486807514751e863d08e0886970d2c472834d12b50d2e1a588daa083243451d807514b1212689f88488bbf177c51f501f89e2044c389901ea06f0a4c74150358862432c219503193a63d544ef44ad803e435a1c9c3930d1a12b2816c4db1d0940a62418dca93e311fc4f850258c3212dc1514ed983763b626cdc64d1b35405e0dd8559036a15ac35182a2a027386c291500d80e2231a655c4a11d89188e31189ce85070a0c6554fd988da251231bc6371fb22fe2773c6511dcd04fe103813e9deb00f477a42e185ce0b82767c5711d9d3cce0fe8f329d4b10bc75240159d5a005213ec11504f9205e22e8816a00302b431245898b121e722ebc6490bae1b427fdc3d10f65041628481049993000c664451193de01b4479450f88da27e218dc5110a1e0c6a7fcc2dd1d953fde6318d950956368a7f9c4ab1935383e0dc8fe71c1d) (ReplayFast.packedGroup 6 0xeec1678a9480bf09b404a91ab235e45544d8805f21b60eec11283ff1d42169c31e86e3047e0f5c218471b8cf6081417e804b070216962d2842d0c6916963128634881f02540569160878702b4011420585fa432c025838107863b4a00ac6f30dea0bf40258381002a432c207401586ee0e0417e86f30dde012c1be8635234209b431287b7015a02bc10285a502f2005429085d48b4b1554361810d1cc23ddc7908be4881f103c24c85571ab5103e056863502b20f0e5588aa104922aa21a8c0c907861a7a17ec04b070228641c08e7a85df1ba47d187008597344460582471b590ace23a8f390aad093e32986511825012e1bb838106fa012c13386710cee1be41278f492176464c6b485510aa61e6a127c2671d19061e6d5824517f9012e0c3826d041a0e040258c0f06fa0e041bb818704da012c15981f9041a083c0f182cb05de090c5308c791992013c1b282fd049d0bbe1c0804b030e3a8a165c381030e012c50e42b3841e2874751824319a909665d08b8704862daa127c2b305de1692025c25904da07e4106820f03c6061c1bb838106fa0d9432c804b081e2f0c1278bb516462ef45db8bbf105e013c2d2831505661d443b98350849f3e2438d840b049e0b2c643842901aa3222165c241197210a47d6424f8596093a38dcc71048231da165c4c10f0a152c165804f0b4a094c642424f98f6323c665824f0595012e3ae86030c0a19642c8840b036a10b4020842f10f60fcc4e28aab13ce0b3c8008a330f7a23040258ce90a861e3438d8b41183a034c668471b8e362cc459f8b4500660ec23c6cc8719723314666831508cd1c6e1e5802b09821e3438d807718ae2eec0698c2095572ab452e8aaf15562acc5ddc6511c1d21ee0da869e881f32b4640824117750966312826d03f2083410781e3030e0ddc1c0837d04b20bf662c829f06ca000c6598cc9181e31e450e8cd519ae0acc02785a1049e0bc420781d084b30e040c383771ad209b41c08d611d223db40fc818706ee0df40018cb31d46332460f8c79143a0c54159825910f60bf44a94e91830e0e047a44e8d929640bc8684187830e0e044da8e7a830f0ddc1c081871cf705ec8179188830f43040c38163052605e2636cc89197608ec6364e5b80b2021a6b6cb0303da2b1a6b4ca1f1d593586022804102fd356e6368cd3049232ea68cc4d909aa129c75c4ce9899e134c0344c3582c63d0a59bcb371f312f1661a8f8704922f125abcf7d16ae090c1248ce896af35a411d8d1896932d241218b56978b2f1461a4c0d981a09046b44ba382fe05ec01c8a32847b08f45d14d059856341268ec5911d19215e42b8e909a1735b46e0823b1a39304e6098dc1048e347255dcb0b1516091c55d4ba5933200825d1cba5174608ec5d44d05946605ea673c94f1a150e361c6900290af215c5ff82471a092d7e7e3870116be08c25d5cbab1ab5003600d800d016132be73d8d7e966f2cdc121823b1a212cde67382491ac1293601b803f029d23de59b823b16691e8e02b88f68e3f0b7475446b18f463ca452642e98e3a0ba438f456582f205ec01f917a89d3040c2b244059cb633821dcc405094213ec8b783b90d6232bc2748e189c0b38141b74ed185ba04543fa41af835e0742324c56b0c91338e0db8ce2876319441d84cf199ea33c2353ced90d4d276614c89d89d7708cc55e4c3981a630e22d2c1ed0b4938460db8e1099fb06e467e4207840e3dca757c041085e02c2628ced918a131360528eae90e315640da85670c4e2af236cc15d0346447a170cc4d0db20b844384d71829a2b8c1218aee91430c5418b8d7085c30b844504d29a00619c45e4486590ca3e3a053c0ad014d219669490ce8d7b219435e88589d7301a40114eb7886a386c5e44ce393b638425a8c3c5079a2d9c11d8b509833306475b8ce30492354a75bc23b0486341255ccab70c672b8c1248aee847f18cc0a68b0b047e2ae2755cc150d252f8602b8018976732745f08c1690ef21dc64e46299f8e18a4460402d973a2ecc01646498d2e1922551cfc702b213545514bb398722caa5cecbb3173923de7a288f70111398608480fb004539765dc8c97048e31a2723c0fb02120062711c09f1fea4442708c09500c2008a707c02b0761382653185229c0f2bb42914e03899a3f3267ec5a719f936be13f82f90541211635688449b3b32ec5e0824718d930e60688b249767034c6ce4b9d9b5e30e207bc0ff01ee2e745d942d78d6a0b5a09ec13d035521360c6858f0c4d1f964268fa2821713c43f240e981d2008a07ec10b094203f46fecbd300c62f526e5c35f0dc2404a6d1c5710b4207bc2e34d9d9872033c5f84d3f9a7e35fa66cc23702d22f3232cc5910df914e632c8cd90a7120fe3e98e02876315d41e2859d07611a7e0ae883f02f507ae0f58d2489fb13f434f82a5144e0aaa186c1bb036a040418682a09b1f08341364cab8b1a15b234dc2950526346a2b2c50b0606047c0aa8e610d52128475381070aca2e7434d80ed14660ee43698caa9ad703bc37d4c2b815e30aa1b8c33706e1352e7a880228d4f1a9c3684d39829a2b8c11d8ab697cf0fcc24886fa959734245dc8c9718d208e456542f582c6057c17a42cf807e05cc167489997ce090469c485d90ba2262495cb2504822d8a3cdd0df14c2287475180031992335466b83151256))))) (q (q (q (ReplayFast.packedGroup 6 0x18e626b84d905a629c457c866122d2223a2b4c5690c720f2c260878b0f923b3c59086bb160918e653386bb14e915a626b84d905a618e45338a650ad2297a31cc3cb145d0f0e3aa814d0c720a7c2bd8243078515ee26b84cd0b92439c3688755029a2bec2bd8b0b062e27ba31cc755029a439c2e484a1000a18643ac8e030f122c545818a9f15f62c6c53983cb025a18e418b88928f13090c31c4759a35a0a923aac041036a0ce404c90df2222154c6768d188c73439c2e484a1000a186426b84d915fa247c5838af5161216548c991ad101e379453484e705a62b041e582b111151726105851b053205e41bd82688b130e1401983970c721e122b2c51b0a323f9419945458f122c2c1228a8288232a341268b1e800b15142c48005053638742088295041e159457745898a8a001402484a10f3a06d414f87588a8b00142a28589042638722c4c00500921514250879d036a387414c87548a8b17243cd85c90942001428d829323d21512208c4d50942133400285891c3a1fe42ec84108a8b17243f3827f000a151486080050a8a439c6b847e78b9200143f384a7094a0a342cb84d71c3a083c3fc831d19fa3e8a3fcc4a1029a35c41d6882e8fcf17243cdc293000a0124250879d036a1d6670e87558a36129c266817d0cb610ac347c34f004519e64d482e51145172600284a109aa135c26c84cd0cf238745bf85c90b121d540fc8b0315f615ec1698569158d172600286791c3a078c1e084a115e62b8456f8aef0d020eb4417814d0822166c2ec8aed0d7615cc2e487590d1d19e625080050f3a165c26a84d7099a38745bf85650eaa33b41fb848f0096170a2b4c2b1138115960028e1d0c2a0124250879d0b2e06d425284a709ae13346b8856514fa10ac04c8ae9004604a41a785e903fe33f475887f915e10f0e0ba8aa884d7135c26c82d3099a1b4458b8aff15ee2b0c58982b10d762702002c00505260a7c14c84d5099a0f0c3aa83f51d660f0c26684d5000a0a6414f82930eaa0fd410684d70da21e6c2b4826b049a09145838b0d15fa2c240a684130d760ce449e81ed158109ae0028299053e0a4c1e1875504d62c2c33c8789067205323aac58b18a119e6002829916060a4c57d8ac70562135c26c82d3053e135426683f50da215ec58d820d1ada24822b4c005053e0f0c135829305321e6c26b84d9151a2a0c53f8a81150a2a2c3c4814d06720b4c53c82b10ad226bc780840d13822a1c35d867915110f0e135800507863474227c56514f90f0e26b84cd089e13541f783f504d620bc0a6879b038607f453e8565078610422b2cae3049a2bba227c26b105e05340028293053e0a64022879b094a135426b84cd2162162c67e83f1038a2dfc2f4882f029a146c2b2844f0a821bea227c51b0aca145c0d48ca906f2388a135c79b04d6113c4da8d708cbf07fc85e444f800a01143cd84d5099a439c1fa820d02022942135c00509aa133468e826b041e3acc1fa426b800a1e6c0ba89b51e2900163cd851b0a32135426b84d9099a00142ca82950536197c1fa8e0b04d609dc42590e7217605341998d7115c22b7c0ff85eb06fa113c18b82d311361d54448478984860904545426b800a197c26684d507ea146c571820f04d5197e00282950f123acc56f8ae3053616543cd81b50a36135426b84d9099a42bc85881fd07de2afc1698eb10cbe2bc42da84111462053418b825312a51e26002859519da2b8c5778d71049a212c53e466196020ac456243c38cbe16d2079c51b02f10016079800515e503ce13b80410f36146c26a84cd21ce0fd41f7820d14a205e472f86610786170a002c27710961e6c1e0884315362b943f380330f0a1e242a5872b153605340208d711eda431454981e301ea03cc00280e115be0a3c570844f216207f45768abf0b4209440e6484b8f3626d2330c4d7099a19823cdc51b109605f4425879b090a06d428d8519094a135c020842d10f642c42c590bd03fe083c6b8809919fa05e468c8f3f0dd121ee3cd842d008212440da84a709aa13341fa8d8f1ae2026445a802290970a64022879b091e12440da8517099a212c21b8175015a398443d88b9136242c485e81ff0bd6346437d91a5222126c62668517109610dc0da80ad1cc222d443d48b9a1ce22d68cd894a90f7145c21b879b092213346b890e7233609b2425c29305320a7c3cd81b5094a13542668591085a347442583f5172231443038867905e0532425c79b085a1244759882f1daa0532417ca7d04822b8a3cdc4d5099a0fc485883ee8f1b35141208d848ee722d4433806d11711c9e4e187271e0d1c6e18988988d371a6c80146e38ace189a2d3cd83048e33e223ac00b01990f5e5aa823b16d50f0e01b81a514a10e0626b89e686fb1bcc31242fd8de60bf21bbc18d0c4d0bf62dc82fd002a400c69c858d13ce02a40b8816315950c86328832085fb005417e85b9200634e41bb838305561b841674377802a0bf41029002864335246c4831f847633fa17ec015200616e41bf8f15084e02a469c8c35159508160ba82aa83330c8418f8b2e80bf02bc1e1401580960ddc1c0837d05fa1bd400a82050e361bcc02f884b1bc2134c26e83d716ae06647b68475006e477a0cccde109ba05741ff8ea10dbe06621ebc6250d861a7a02fc05f0c6a189436183ff015e35e422a86df09aa) (q (ReplayFast.packedGroup 6 0xdfe1bf80008bcb146c0b18b5e8bb73cbc43c45cf914a2af227ec5cf0bb6179c76c84fd217a0aac3638677157a2ae404c8c1502e6457c3ad86110c9215b227ec6f909fa19dc26144fd8bb617942f390b1038a002402284fd133a26c433a8e1d175e10e40168a371cea358c0558935164926c62f38268933b2f240bb820f04d109ce00a8272900726dc16e8a0887730ee45b0880315ba2d32401c1f51005055e01b809502ad25ae6c18c7f1b11254e2ac85670c3e1d7a4a0c4d11f41248650a8a3691af1634310c6070c4121c67d98c0d049a090c5f147b991ae1ee2256c4ad171e37141e58dc8895b12b45c683cd1b8d12b61e384ac8f9706e4438478d842242ba191c32323051d9e04c8df11c511d465778aed0c9a2bc237fc24d16491a561218c5a8ca72af40bb90bb217a165441c43b186ae344c12186531a850d5e4b58d8286a72e9c6178241186d0bc637f8059044d0ac66a1824117e107363c68bf2800300544908001154a3b4a000c015192e005456680151e26248486281e306fa102c216842f19363274158864b0cd2197464f8ca30aea0f142ce83b11776171c0008b390f8207f42a58c731d020732158c015154a3c4c4908ad5192a43140f18591008206d44f38353042a07f463982b10ece305a158c0151e26039c64982b1193e16841be8921085a32742178c9b078a15d463e83650d2a2e5c328875119461dac1d287cb05e10d4e00a89211e260df42168c9d15aa3254073901b085e326c6498383218a102c4a081ff18e60ac41ab83530dce3a044a949419672078c64f8bbb0dce328a490c0151e7600543b9817b205e05848cf47739942325c1268bb88eab28cc3aa8e608c031dcc0df890a87033b9485d40e79172248456a8015070205c41c1835701cd0a36334865d23822f1a073c8b90702058c073828d0ac625021c0c8b9052616440bc83790de60e044ce86010c061ba24cec8b912831bcc3ae48ad825a22b249cc9391afd24f6379875d0cb2180c2ea49399c1a2fb2490c8b9124238740248293037605fc587817d14720de40738939051a1bcc2aa49398d6a4712490c8b905260df40bf8b0f237638ec0be83790cde039c32c85550baa0a3248fc94120fe11bc52b48b985fa248445c8607002a432c48f492186521c0248fc1d102d90bd61488ead02f2437c2b182f49173005445acabd0986229604c879a913708dc5a99006912313c4745488b940227ea1dccb6103e60ee222dc4dd09b2476c22d48458606211243dc1b50d520d7c0b4895d120a2fe40ce82950c1a134c2eb47fd89de045c1a287fd1db5212e0b18bca9087377421b42d786c20b5a417c6b505a50b5e09382d68fcf175435947a1860633c23cdcab902b112fe26884be8f13027c04a89388ed30bdc14641d9867617541e7406780ce019462a81d88ecf015c519475f836a06e455e475983fa42a22d3c5a717e11d56056817a8da33a9c0818b810f4231ba07fcc2b1a0a03fc0bf46bb82fe05e48118a328cc3154c11b463980823db22f9cd0b0822090c1248cee8b93063459789b88b472cd459e8249168515f67d28b49049208ec5b6457b8cf619c44034569835619ca2b2c8fb142601b4506454d933a27021e1c3c30a8b0cdc4ef846d13d1139e19b88368827306485d81868823343c685440d97b630247a68c0685970b2c206824d04922f42206cc011a0d0fe623c80dd0e461ed43ff43c393e227ca1dcc1ed03ee2d1a0c3c3b9030e09141268d50830f2f7c12181868773354c5ff82411b550cce2ba85730ae23742135c0b1179109764b880b711e5091e7f284c283d72dbc0f58d7683a329f45718247156d073e5d284e2835f00541c1414f85f20254526814f02af015c01141518a36016451940f3823e0ee473b404b80f2008a001c04b0942001430c85170ed2055c0208003041a3a640588e170861000e0ab85c902a212840ab800321ce1da400286190a2e05d407981af048605344da8f57086106be0ab800302ea439c3b481af0b9212840028619162a2c0c58d8a73153e0f2c09688a481e706bc2e484a1000a18645838a6909ce2c241e588a48007055c3b480f3053e0a4c135857b0eaa000a0abc7690942001430c81af04de128428b8437146e19ec0ab8a851516103454341af80961da40d741b3802a3d5a0d7c1af0526146c0be84a1000a18640d78295123e14640d984d70486053471c8755063a1ba20d9c1af0942001430c8293052a15f20d7c3c315f60ccc28d8b0b0a8a05340be8339158e07442e48b03056206cc25080050c322c541c2829f082215fc34081af06221d9c3af854d0ea20fe40e785f916f62a5a0e8c4a50b46168458e8b1b0b1633f20e7cac700a6001426b84cd03a2073c12e81e31ada2c744ec85f3163506be34082b12092444458e8a970b46097402981af0bf208ca1e1c33307860ce42a2814c8787135c26c85c905a6145c25080050c320ccc21b83c30aca15a41588639049a2c1c20989ae8c7312840028619150a26bc1c889ac8ad32a041268afc8acb2bd41268a7e87872b041268a78866717240da851b0a3201041e1826b0eb20ccc197833901323e3468c426ba1ce01042e48005036a146c28c84a709aa136414f8333065e159419c80991c72154c011894b19da01a40f18f6d028a040420586391562135c26686d10942001430c856904d5) (ReplayFast.packedGroup 6 0x97c18384cf09ba13543a282230cea18a20f2c643046e386c4ee845709b60eec44d8675044608a416391b882d32af41d1918e8117050c04a86430876078c3258029011644442088abd0bf619ec33b8b5719ce167431787d10f3e3b3c1e083cd0afa085c01b8f8100ae022453580b1033e03fa045c0950c861b5c04591550162058c48d408b97f2241423282cb1f8e022a0a1c4c317923f1c333867b0286115c2299111013e40b43de41438de21bac0a18bc91f8e0794064911116f605a436b8ee32329079637886eb02862f247e381e303ca08cc3808231232a028c77141e59756130c378857b0dd6199c0a18bc91f8e192c36b87f70bca3b8c8ca89f5046a004c0f0837a83972f6c1228d20805300a46c341ad82e21d9a07cc15f004500a600a80291b82199c1374029805203e46c381f9064d03e669b8d8703962e240d68db901f200a458580d501a6301c6228cbf002a05d41348ec118ca082c6ae80271b5604b419941cb82a600a20d6c1b31b0d054e106832681f3361c0f1832681173c34194918480530bfc04581b3005103c6215802f80863db2014c029171200bc07880151f3503c617f808b957a1e245858158805f0bfc6868dab005e07cc0f28d871b7a387c69b402f85fe00a45c48dab00ae3434585802f18ca00c407c809f01e2072c2c081ad1b8615bc2c18db307ce41a401e8f61011612cc00c8119043616a40a984c302e23aaa0e5c02917120bfc2fb8d371a1a1d0c2a581cb0a9103c607c8d0d005e319401882ff00522e2402b8db90c5636f46f385770b3a3a3c3a3874b05561cac3d585c707820f146d9803d0b260eac7b08019095204ac06f80f081f334340178c65006238ac17f8029171236e43158bc9006e055c06f81e71b7a379c2bb859d1d1e1d1c3a582ab0e561eac2e383c1078a3d746d9812b0b260eac25480f0805f00bc6de8029171200e417f805703ce006401c82ff01f2465c10d8d8683cf2af401ac0150e7100be17f8029171236e4686862b0b6e15dc2ce8651005e1d2c3d585c50b8e35040f38dc2805f00e468681ad005e00d46038db3012a02c40b98101084a1e8c7cf8dfa83cf0f041e284b71b6500a66dc8d8703ea00a417f8b0b222218ac04f8fc70f7a05a464140299a1a0bfc70f8d3703ce00a46ae8bc906660c8c6d5835184320c9a199c25321261d4c38c85ff009e01dc2348481064907d668680291b7218ac6de8de70aee16740fa83cd20390c8e0968c6502ea32fa17fcd870c560ccc5c4801506463114134835103c6080c10d8db91bce34dc1ba85f90bfe0bfa1a8c33317120c8c6228d0d215609a46de81e3040615dc69b837321b63bd41a8437383c6311469b83231a1a10ac1a8cb331b650cce622801501a63d5c6dc4323864606cc2614327802a09a2191cc45180e03446dc42ff9fca3572167c03b0eb207f42a881c485970d7c26c84d712ba3b1a033c067053e400c161c60703a20ad67748232851b34e4167406780ce0a7c86586251e6234e4213860322bd08be2528d390372181c2b64067807e0a7c2c690cb1a720ad4313822f0ac20a3436286cb00ce05d43aa428d853e432c69c82b5045e15742c68f2480cf15842ae828d03ae019a15ac6030c0a457a117c29f0cde432c56b8d390cd21634313842f084e08bc8af86831e4908be37886cd22be1a0c2b68017102e0c346338ef6840b05cc0ba838883b3025473041558b462cf406688f6823b047402c8154835f07640d7822f04d219dc33d80c3015a02bc10281b91fca43047e38df10aa6058c81a840706d60c8c77184a70d1e0eaa102c22f035e09a437881d90c6a05d415a82ab23422cdc10283cf05fe06aa15ac22f0cf62d5c0ec81af02ea05141558bc51f360956069857c840b06bc5fc815d040a08fc06181d9015e02b411786770cce09a468182b502ea0aa412a81bb0c8a1a4c011859920aa234215ac15d06a2066a12ac2a905561a1c3b44205845e199c2f9867719ce167433d8b570186076405780ad035e09a40f1864b08760ffc6bc8df31d421fa446084cf02ba18d40ba8145033e0aac7418b370f4608041d5857d0ade0f342e387c10f1e0952061c1d9045e030c8bd8f6d178a19ec5ab81af01a615f431a8f9b0409030e0ec90db035e08bc13481e30cf619dc333864b008600fc01b82ab0402030c86085f319ce2d5c2be83cd066616742e387c10f1e0ad459b825501a610ec8108bc484ab151c12d82550c5e17ec69142b596ae357c16540c3845e076401f82ab055200dc00590db0cf60dac1af80c3063a0b0c15a431d96ae15f4165c0d317890ad60b1809915b508be2e781d98de2050e5e481af02860b2c11790490462444438080a31dba0762117c1431792130c7e38feb06520c9c46884d70a45050e15a8bc9035e08bc118831d02860a8a117c2b5035e08bc08083610ad108be00d8bc906e608bc5e48233035e0a8c15a8143920a050c339422f9792006c1b982a3035e154c307860d045e2f2405184c31f8e3b8c33d8eb7098619ec7cd82690432002c38183f3098609a41008bc9013e2eac00d800b03c606e4325867b0af621bc1e1837b81a210321b9c31d0b7e08ca17ac2310466006c2df42b5979217940be41af835e00542614249957609241268a76835f16e445285b9013243046f881af06e60dec17a82b4835f0aac0ba8937035d))) (q (q (ReplayFast.packedGroup 6 0xcb473390e10936111407b805917461124207413184c228a424181310f76378c49288a9120628a4132c841144a13a45174131800228a4241841f04c2192c3a0872501b202a413289030306274c36b816306ba0cc46b5809f026245543d042658002107c0d58861030640bc44942619fc622a45148dd90f761e0413086d7083e260c44b89d284c30004514841f1bb21ebc3ab8efd016640341b0864b1ebe1bec315893b13060c0479e81c704c20994115833f2342274a21fca2b118623fc8e9897e887b068c481441f800227da208c64b062210441af8ec911520cd44d681c91305104648182bd14510f96000825f0df5053e091819f19822b24080814e84df000413743bd80021bea1d2c0010cf10e0e08b84f105ba43221bfc11510350df66528ff318a50dee6c18b6f078e36020f6cd851aee3edc0f681f31a4a0b3c67941e783ce34921b9c6870d060aa21b2c16318950d362c68376869705745e640e9946603a2191c16314610c1e000888b08f2143a182c12d192e05d462f42f198be44d407082951add0abe55e817716de013464b817518be44d43f0829b1aed0a8e438867b02ed09762ac86e28473264c378899483c3264c07788848253044c7094091800204a414f8595012242bc14a81e110ce1bec36588d3000205dc37d875d0daa19645ad800102fa05741b187631f79078609480911c3a0a7c76a816782fa11844214129a006235c261409180020a7c2ca829b052a070404881771e62196437d86d50d8a1b243658b5b03c200040bb87b710ce0d544f3816706c604a451c416786c23c440b382f10045078643388d281230a7c7d4401586c6000604888b900020dfc00a82a1054605d403384c2835343147894091860e02420d0c2411a91039e20f8e1b02ed024600080e7035202420a6cd2f1c122a6c4568ae081cf0dac37a80e721fa0242073c6f30dde00540738177052a0a4c04883651c863ea43ce8baf146e248445b414380d60e8a048c01502860974182800103c202441be830701ce068411c842d02ea0a941d282af09aa0534002864715d21be425788a108cd0abe00081710b221bcc4f341a18122039c183814304ba0c1400081a103c20df437786f3127a19643ae8ed50aaa0bf43018605113224e40b786e906260a9421f84db06e6409c21484530696119c1bd82af1af5050e12e8305000206840f0809106fa0c1c07386f30cb21d74301860502861ba417e84db02de0a941b9842908a603245f542fd8eba3b54301860510ce148a12ec09103c216441be90c51a3a387471d837f01ce19bc1b98e4c83c30bf400a809106fa467c32d806706fe039c1514091802a02420dfc4d705aa2252048c1e1218207840008175012206961f28c5e812307841bf800103421bcc048825d1aee00040d081a5015206fc4368911025a26f20dfc001034a01b41838d3f034200a4191812d074606fa191c6ef118906fe191834d037e261a191c55f11e606fc44e425d860e0dfc1bc86f303c202441c18d3f04ba04b40d28fef0dde217212ec383034a34fc054840d235e0ef419188851fda09721dec383034a1bbc55e8f33216234fc1bc841110720a5416683bc8823244c3a689eb12de02dc3e6440d96ee090c5b143e58d2a318a1dec54d077a01b4172886c877b23144cb891309e206fc2ef41e186fe07821d1cdd701561e0a1c4c6ff16ed078600a817709860784868437b933e01b446f41e1802a00040d0877901221bcc0f042b383821e740868a3883c305dc11880132222412470d82b31952117426181c3038205dc70d875f086e28e41c780eb053e043479383ab0c020f7c1f08b7f1726089c35581e085670dd421a82b286eb36646c1824d17e109b678390ad0fc1024604886ef14b10246048801514350246048826d00062d7a136c091060e430482482ef09ae0dd2048c26d03820c140da86b906f600540008307034234fc1a581230d6a024401180ad20810dee00a817684db1bcc13690d106fe194a1bccd3b048635f21bacb5f02ed0dce3ae86030cb20c1c37786e9097e3dda191cc3d048630ba183c37900010bfe20191be85c336dc6b3823b1a2d081601084e3085a109c102423d96ca034c11e4267a00610b455e425582c220ca11bc1bb055101961de84e100ca16d2114cfd91299086e56482e083eb32bc69241e7a0b63612006c00d01161bcc134416b84962c9a08dcdfb235e44cc46c85090fc60ecc1f7811b0a2e0f943728ec882d31b5c387408b8116130a029c0530e09050e7a986e8801b050c006808a809705ac025408b957a02640d78fc703ce08d2006c143035e07d40d78267001a050c0f186f10c9600a411f86670dd6170c33b841116ae339c2fd85710b3a022c20581690afa0f345dd8ecf0f821e3c318862f087a2f140648db102ba3374773825b1aae3f5c6aa4169805217ec0f182031bf62f141ba8cdc8117167401485fb03c62ca45e2843d06ea18bc3e8879f1d9e0f041e683c5144215f41018d30801b050c378864301160e8c0b48267035e292c00681f5178a1bac2e1886f006e09545ab41f581323f947e381e79be217942a985631dc6079637586a282d3022c3218143157a02640b481e503ce3e8c26d8fc72361079e3788143011605a455e86e5013207943798643060e079c22c91b10cea145c114813d192d079e321809903ca) (ReplayFast.packedGroup 6 0x450244af800225d2253c001134912960008a0689270004508446780022832230c0011411108e0008a12883b00044ff440f800224ba1e1c00112610da6000889e86c70004451430f8002222216fc00112f50a8e000897284f3000443e4269800223e20f2c00111d1075e00088fa83ab000442f41d180020c3a0b9c001134d05b60008a0e812f0004505408980022722034d0732005019e0b88f1280cb019c338800100ce01940348f571f2501a6000806700d2022432182690002019421580670a42147c28d86f11ffa03240b1817302e2025c5ab800d178a151445e4097819205b2044c06900ca025c21580670a42147c28d80891ffa05cc0b887bd118218d40b6c597041633b47d38c590d7a124a044c00104d2019a034c0650a363b4a033c06500d2019c70e816d09862af421580890c761bac33e913d073646540d7416d80d2019c70e8065085e186c044900280d31d7c217835480cf0194290851f0a36019c30d863b0c262d7c0b1806480cf0194290851b00ce18742cb816d1579019e032808900ce010c215842f012e01a43318e3d0dce07440ea8287065507560ae840e83a30bdc400828280d30004032808900ce10bc55e80970856010c52185210cfa2e7c374821503fe174c30c856d0d32392c1b488cf144e008c26784d3173201a2044c5210a3605b2033ca4300ca14843788177200619a432e80490dd2019c044822702ba00040b18a3303a60d8a044d0030002012428d8a3300fa01e402c8fbd096a1862033c42905321e340fd828f05361a445e38ad105463a0c30c40658c9601941e181d70b1e186c338865d0cd20d540e8841d03ca1b4c36b86e10dba022483e81d503fa2b442da83b50c3246ec033911683ab00040e689390b3611240248355084610a40f1822703aa16cc1e7869f10a246ec03384b505263ffc30c85730782171c3e0872d1f9e226438d868108c2272413c8d7b05be1fc2230c45301aa2f748468be888a724ac5b741e59e8e41ec0f241d183ae019433881d1011234a220ec4490e690bbe00084e710790a8e5688a6e83af114c0eb806508921074291845d0cca0a8c37086dd05dd075e032870b08a611240248597036a0f0c0be843505fe03ec086829305320a7c730902508021fac03e85e912821a2471e856d03ae16d2229c06517923f1c21a800100ca3d5c26143c38002019470e83c3085209a426143c39c3a01941e181d10ce234a47e3843483a3130c0e887348787000413480650e16387480180898dae1f4a032c453011206d42cb80650da507962f3830b0d4d019631f80891c3a174c215842f08a6165c0f281b50cfa07e46768a6f0c32289c28c8043015a043436e85b500ca137407441e5811238742cb81b508a607942e986d283cb0794229842f08561b7c33e41e5811238742cb81b508a6439c0fc81e50c7e0f0a22bc0011bde284a1e1c1b50da5079656886d28113114c21781af0b261a0c2e7808909663e4428386a2811310bc2298519084a10ac02186f11da607941cd80ad000203dc5ab85190cee199c673800d0dae1b741e683c30afa230402c8cc30111079621781af08a6164c34181e488a7000421784250856010c2038a6d09aa129c2508449157208fc0dc8099035e09a40118f9100fa40aa224c4a1000a1862222d0cb1cb910fe5c980f6871b0e34672443d8d061a1c152441f87e603da208c30d046d103e000867d0dce0f3c69f42378ab206d42b586a3046d021604280f686831abc07b431ba04e03da16bc3ff1f3e03da16ac66f1705099679e828f05ad04c6000897881ef09944e9841f01ee0b544548983067e0c6c1b782eb02610c6e4c1841f01ee1bc451482d5115213c43bb877f0eda39e418d853685ab0b54808890285ab03dc20f86f114521bac15e8a2e84cb0b5413280f781ee28b216ac0f7083e1bc407786ed0a5a10fa132c41f082204c63758a2e81ef03dc808813081ef107c07b82d511520d04098815d0dda28a4354826501ee192c08a89d306be2fe4742895d097a0674512871309a63be42ed85e110f60c2c3108c9910ad0d0609880010c960d040d186fa8683119413289d286633b340994265883e04c41328a29066e008407586ed01de03dc36c8a25145e22a427582df10150996132841f026203dc19e9011110e120c453832d8e3e3c7a132c41f026203dc19e82651fe21eec3c08d6306de0b5616e88a884cb149413241318262240a130cbf90dae057416588cc8263107c09880f704c228a407786ed114e47bc43f426181ee120c13089830f9e099625e8a2484c3107c07b8345110e28ba07bc0f7135904c620f80f7026228a46ec87af019620344ab815b868e3afa098c41f01ee1bb4130813113a226ac0ad82dd099504c6098841e84c3107c07b831104c20bac8e9826506de09f44ab4265883e09848e980f7068a255a130c6ed083e03dc4d582dd1301060e000864b0df5042e1a0810a826304c471689648263474c20f40f7826203dc481843d1d7903de07b841f02621bb451791d3130504c607b841f1452098448181131bb21ebc06587a51cd6274a07bc8a901de03dc1308903016e260a07bc1311152098407b8903023e1ad420f8a2900da28bc13283031bc61ebc06587570306274c8fa835d0c560b54418898281ef0004547811f0d6a28a43258deb10821bec2828c1b0606)) (q (ReplayFast.packedGroup 6 0x27464b85f10c72062c0148b6f1a7a05d40d2802f000a05c41e0875f0ba60ec41ce8e1d0d26065430581ef03f616bc21e856c83df361469282271b460a6c14787c11b1635bc2a5872d1f2e08b429d41958052360c04e80410be218e40c58b6f1b0a15c469e802f1eaa36247738ce31a49062e017809d0be2001404a8158805f03dc0c585f1013a360c1bd8b6f08fe00bc0398065118603bc52b418b8902360a0b7c159157904f65b781a5025a35da09dc3051aed00561e780151271031636b81631c9d0276571813b032a3f3c33781ef1cde41cc80185911e7602441aa8659077a0bf43db85550da61aa45ad809d031615740b78505018a112c09e90e106ca0a920f7c45d229506565718e6f1d8205da09dcae31cde3f3c103817702761dcc7a0809f0a820ef424c849d14061aa46f88b5b032a3bca09dc207098605dc7378fcf0cea04ec164848d03e504ee6928b6f1f9e19d409d81ef1265081e1038624847b317c6b7826d1aed081e3378fce83e703dc1e4816483cf02642f2875a83bf124407b41bd81de230a0a2c5f71b11022e36b8f0c801b022c337800d0de204ec045867b028a10ac24880f702cb2dbc3008d84828b04ec045866f0052199433d864b136a05141e08b6f1a4a361469e8d890ae21c1a0a2c0f7079212542ef85e1087617ec5b7832504a634f209dc08b0cde19ec0a280f716de19ec337893307963604032813a828b00a449985710c960f04248813b1a4a16842e387c30f0e2dbc0b284c11b0104ee26180c38f3a387441582268117030c2e985f11f9e010c04a808b036a04ec1e4879d206613ec4ed8e20827701942e9408b81863f3c11180310115030e19380098ba6019400480f70792030c02186710052201c58883cd0275030e1e48faf1e3606ba004c5d300ca07cc061802f1f620514004917d09f60e8406489db069e063c65b86711792082c0c34009805e06f4004800b008e031c37889e10ad106f63ce8a230e06164c0d740c38ba601940de879d03be0eb48c680c283bf1e740ef81e7100e2eac06980d1164d079e23a8a2283bf08f41c641bd878245f427d834f040e19c42e980650052199c2e9864b037a079c0ef8bac840f13ec53785d307420e7c2508065149602c43698dd483e7192c16c86770cf6174c333867100520c9c03282251bfe1e741e4917d09f60f041a781e705662ca40de81df01a6311a0f3cb851a6636ec6db8ecf0ae21f04383854b1ab2421447e8c4083bf034c06a8c2d18862ea42b88ee7008645ec61841bd96ba2e2c5c28f4d165904ee0b58b4e823700542a68774811f05ec0b1816102fe40146b08d1d038a19840bb408d8062023419390bd0c6633ca046c031064e42f47698abc8063184401886690b0a05c41938ae313cd00c6018861102e20c9c047808d015a2b8c69e8df1165d0236193918f1a7900c63088171011e00dc01884cd0a7e052c46c8ef717ae02340d580170a0e0fa45e683bd0cba37dc37085c880630c9c0188ea5023603dc33785f88237023c018808d01de3a9407b8327184e17e2018c08f064e43141158611006219bc2a083db1a7200dc09d86a9077900c63088171023600c41d9914307de10bc0de4031864e431401881e70236023c01b822b03be10bc1f78d3915ae136c48f80ef1cb5077e08d808f0c2205c40ef80ef1dee0edc2c19143037b06f415b41df864e155c6c1411b811e00dc308817502e2431408d8e3f07de386426d84d5076a172472d818d06e605242088cab0555046e0478037064e431401881e7045618440b8842f037a163c1ec818d0276290c35a811b0c46204a09dcf6f1cb5023e30882d5064e2b8c0ef82d5027617c44a08e51011d04ee0b8842d0cde15047ba8917075900c63088171064e2b8c6c2818d00620b540f9813b09ba40541fb842f0b1e19bc30f41f385aa077e29f850709f60eb42e9866f077904ee30882d502e206340db8df9076e0fd4270858f148500c6862832719e618440ba8c5f00622b8c103805b1aee3bdc0f9812b029604ec74781df0e8e0ab4395876b0bda0bcc25486b922110b5607b8ea505aa174c2168a348c230c9c64b41a983522352090c013012a04820f5c1eb21ce2df2300c3cb1b0117fe65d8cb9078a32f22fccd831b0a0f146c042d58cd20b5207acd251b12420c3a7872919be03d46b78295226917de3268d848bc32e2c6da83cb1b7d177e5ae8d31079634d2033c06702ed176e7868f128baf36044658d948ba70fcc5c180f68b8b174c2b641218242352a2e1c3cb01ed16fe55e8ab91199070601181c1225501be0b1806f02f101f603e80f68b73042401b817e8b6b11f45fc835f02ba3b0c32d895d19b116ce0ae86d717f23b8c30887a709a2472c52145a985f644da2d1c10d0635166e7548f1e8b330ecc07b4595820613fc7ce86ba8a03140407b40fd8042068c27184a109f21b843728dd501f9163634b85d68b0714041f7458186223aea000c0011005086e000821a8acb00042b24577800242222b9c0011ad515be0008be68ad700043f2413d800204f22b4c0011f79158600088bc8abb000454e455180023a1a1e7c001079d15360008ee08a0b0004282454980021fba2a3c001103915160008814835700040d5450f800226a2274c00113f1139e00088f4899f00044fe44cb8002268a25fc00113f512de000883a896b) (ReplayFast.packedGroup 6 0x2a9c0ec885304a737f401141d98132400431a4185816a008414b829d09c600fc0d1815d03b204ac2968f19202e27d40b681cf154e32b465386e71b96061465a8c8118ea0c5c129896c847302d426f86e50a19076636c80b481fb03f40e741058b32115205ac49303b204144f6823914ae24444ca80b51cfd076611c83bc820b08e41de823903b208e452b8911022e26548a98383020a230a0ecc1d9137d0e861c68a948473124c376853114b603bc46182eb1222474411c439f819a1e6a1cec1b919b10e6e2f288cc848706d41214383868a0e0a1cbc61507610e3608487548713000c760409d89ca0272090c00b024106a60d48f3a81cf10840734385881a001a053c161014d0956056825486f71ab42d443738782126a1b6c3c107550d961e083a681ef0fdc07b435d87de03da1abc3f101ed0d3e24280f68673123407b433387be03da192c3e101ed0c161cd80f685e70f6407b42f18bd203da041c08301ed0b862ec80f685b7174407b42d5873a03da164c5dd01ed0ace2f180f685630fb407b42af87ce03da03dc07b01ed020604080f6854f13ec07b4249876e03da119c3b501ed077628380f6814708cc2ad82310026077410180070faa0ce48608249014620620dbc2fb185106160db8184816b032c3d784bd0169072e0a08a38838317ac07b4119891e03da082c2d914ae12f408289bf05b626547e580cb0f5e1d946f187ff01ee251c51b8f2d0202271c25e830d103e17ac26e811912fa44ac0e0865b0f3904160e581010a161d8c0358123097a0c3452b82a701ee04144e380230cb6265452989ed191a28f2153c47f0eca1eec39280db016e265214dc35700510a366898d8484f70ac46c1416d937e230c16e82e502d90016858800501ee146c28c8ae515d20f14703426d820205f212cc517089210c2127d0731e75092e4b183c5079a2d9a123cd671aca0f1c5b5402787e603dc123824b004e2dca125c3c5079a2dc2123c3f301ee365c5ba83c71b2509161c480068487162c2e290bc847b2b5c82f83c50bf22b4c67b404f8d92013a117c0651f8e40d2103c00705c20fcc07b896304761ee20ffc67104dd03d607a800683f7359c6e982431b6d07e626c89cc83eb001c0fa81f9078e345411d8d6483f30f5c00341f596a2001a078c20f041a038600380e104b203c41e382431ac907ce19b800683df093c58841eb9b022fbc1268d9483b70fcc2e141d985f6072e1ae8cf50d6a47d413f8e6d077a183417d81db233a16341df41b1891603da0d6c8c30b36295a0cac47d05dd05ae0b584668317142407b4187842207420b7c19702f201840ec416b866e27a20b2cabd0c0618142ad8553045e148a0a2cabd0c06156c2a99003085e099c1468179045e38ba09ec247157904ee02183c10752154c7f2857d16ae0f344a740f592c6090c5cd8dcc81e32e841e38dce81c30f341e28b9504862d9a06fc4ad083d030e0328c5c809701fc025409d8a4a3caa03bc3cb039900be7308a38804f36441e58d96801319dc1374007805e001c33d8007001219dc2e9400d841e0c9a004c009054e001a004c009000e0c9c0138029013a2f2468081f9041600340e5818700ee0a7c14a8ad90e4e35341228bfa813b0024003832703c6009c014802f1f8e00342bd80c3049602740b540c3979e03545a7400d83c607e4107800c813b19dc33d8667001a301460183cd013a03dc3f482c8813b034c06a8ba88013001c004806504dd024e0018f0c8013010c003832703c6292c86d80b11466026c04990e70b2e203c3ce83c9097a447c77184fb013a19ec004409d877a150453786d28127010c7b6917b004e15f45e280d316ae06cc0034077877a001c70e820b041e3d1c71383bc809f1b34112404d8a3214844f34027804e00be1378006804f19c4003c007013a009c1d684a11d4a10bc02186250f9600bc0268669101101363378006805f0edc519884c80570fd407b4027804e174c00385850056001c04e8ae3192e05c44f3402b8cd2001a013c0070cde02746678007813a00bc0b7804115c6009c64b81ad000d009e04e816f15c6009c32f804f02ca03dc6c080291b0a15c45b7802f0c721134205848f1b120514260856f0b3a1e2c35c8578800f34f40d88b6f009e36040158385013a05bc57180270cbe059407b8d85008200bc3af8c37009a024c03b840b091e13043c2800701be02b42b787eb06d901de69e8c3701262dbc0268c970362013c04e816f15c6009c32f90db02ea0694061807703c60e0203bc09d16de013469e804f1b0200ac0b78ae3004e197c0b28d85055e01dc2c4813b01c20a3c6b740c396de360401583851b0a1c5438b80070f0e0bc41cb404f96de05bc017809d01e210ac70e8c97186e0f243ce8f4f03c605d402683c107ba3a0c14a823c804f062c789818b013a05bc020802f02ea05c47148027009e10ac061404f9b0a34940148b6f02de00bc04e8d8102ca153c07b89cf03ea18e42428f3e804f2dbc692804f1a7a0694013816f005e1d7c04e827b156a162c0f5813d087a18246c4825301e9062e769809c82df173c04e402f813a17c404a802f157205ba017c09d1b06325c0b88175005e0f043af800503162dbc0d280271a7a065485e8ab503fe07ac6bb813d1a4a013c199823d0fc2362414a87170c16362c3c38b910a5210f43498d80832b)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3409b812f022203ac7dc8120826713c41738f1f0b361ecc3dd833b0e5e1c9409b8359022239ca096c531007a12f400f808905ce028c09581ab02660bec0968d2d1bd904ce082801f13362a4446f412d85ce04ac35682fb1bda2a9c02c85b9010d045e07e89e881b72a4c5af8352814700f4375801f016a03f44f480a301b604b408b40db8f9a231c126816e814703f405a801f13d2120c27885390b6e028c4eb803d022e0c040998e25016a007c4f48dd90f6a1f6c24186550c5609bc4b880911f56036c8184133803e02d407e89e91bb21eec392803d022e07740398c8b025b25c405980b71dfa23ca08bc1051341028e08289a1007a12f44f2803d097a0c04055840b01461e7408b8133016a157c137847b1afa2fd46ca8391087e0a7c09690c1034904b600f812d229a0fe44f44133881600f425e80a30f3a007c27585e70dee27a400f903f0f761c94055803d189225c46ba80bb0285045e055840b007a18540a88624814700f425e80ab0816028c08b81330c2a18941d681518bce1bdc4f487991a4e0e440a1c1dd032e277a099c0a3007a22d413786f713d211e433d8b56814700f4180801f0fa622d413780a30bce1bdc112814313d1045e5e48f7b2005007600e800f036a06e412e826a820b00f404486ed022d03f6376803d803e0224082803d1342007c04480fd05d6045c35288f30de202d4399850105d6138c0d180210152150c075845d02661cc439787230ef60364648836e81fb00f4044801f106a267c08b82dd02a223c401080fd01d6278c4b784eb05810546044803d133e064c00f414f8b320ce4732403d807a022400f88f3020b27bc8e9897081b71d943dd8725015235d201ec3611dfa128c0e780b313d2041401e806501b61c8c3da8de30eca168c4f240db803e195c0ef808113be11b41ac80db125a01ac178841e807b128c01e410593ae007c2518361039e27a427880d79dfa02cc62440818b323a2201ec361039e0ef201dc3ff0209007e44e801f01de27a200fc531113a02240a8814f0076358c00f80d6807722740a8814f1ac622740a8814f0d5a142c01d807b0eca1eec392847f00d6040402c8eff04ed00ee44e81510396053c3568303061a142c01d803714660404091869d00be42bc1938a7b14360594313403b820200ec0a7830d007a020451c403d829e12f429887ff0f661e4c23c806b011205b400f88ec8077053c0e5803b124e23ac136814f0606047c1868a33020e020447288ab0fb900ee18680ff028228e432d8737007600f40b3866f04e640120e5c14f00d602143b2847f0f761c94115830d00d60374054807f11d63f444b3407f80fe01e40e580fe8207040c0be422b8eca1eec392847f23c505b6276847107221a2c1ea85b71089053e0b681e5029e14440b6806b1d2643dc0c580a90eca11fc82741e585f229aa0b6c5310112045c0f241518a622274044811702a205b40f2c99f057a07920b6c08902da06dc663819f13c60af4476416d8952040411b814f0a22331a0a8c89d02da14c40a8808883cb404446f416d820205b20ecc6f1016907260ae81aa836f13fc402416d8a163bba0a8c1171341035e0f2811711bd007e25e8101061a142c4f481171342279487d86ad0ec6378c03587b10f76173439280d7036e054400f89d682a31a2c29284e501da12c40be848902a2024403f832681af04042858763015201ac28a80d6822f05b408b8d6311e627a408b84bd13ca378c7ef87ae822f05b44f48117198620dc4f7851111e61ff42ca892c822f072408b834513d227bc3a48e58839305b4080910d11e505b644e89e902da192c08a82dd09721bac4f7805513ca043415384bb060a076202ac1c90d4a045416e84b909e214ac24f8de31df208ac3d787b300e21d843d487ad23aa1b04346859f0b8e1f042a5872d00aa3e5c15f422b89ca1f1a0ecc9e9022a0b7425c82a70a5e1ecc3ff89d6837b1bac05a4197867216641ae419385ba04543ec41858b3211620b7c06b000d05b605a848303260cb20aac1dd0b3203da090c07105ce035c1b780b3067639c205ac0b502aa3dc40904155816a067c090c0b502420d844df835f02de27b2090c12114ae05b42368a490926048452b816d08fe061435a80b5024e05542cc826f13da0cdc5718196835b1b7c76240bf817e39820b6c0b5030a3bf405981551d92230c0908a571e3e1eec392849301b601ac0b64197877a0774270418582aa27b405a8ec9137e05be09088c30926295c19e82dd022a12e427881ad06de11e43bd877f0e5e39e47198de301d6294c18d8a3c82db001c19b89ec82ab39ac09080b51d9226fc5fc822b0ad618ac24988c305ba04540908a5709e2265471883430eee06b43fa875701a6098a090c1bd10a602d401080fb0472138c01f81a302da0a64090854302aa2f4c04c85a482ab068c2a1802109c600fc04a815704a6297403981190161048605a802102da0a6407d84e3034605742698501032e0484039815702a905b637680b5004203ec0b784e3007e068c0ae849302da134c29e8501032e01cc66d81570ee22cec23482eb148d05b605a81cf0dda008407d823909c600fc0d1812b030a05b455386e11baa094a0c2c361039d05be11c80b50042138c01f81a302ba03ec14e829f052e061428181d9137e049c1bd816f05a5076624980b505ba) (ReplayFast.packedGroup 6 0x19bc72381768047013c7388de100723b248cb820d036a015c0ba815d13b62f8401181c302ee0284433818d0a46030c31340539d9200640278e711bc200e48cb817502ba03ec106803917c20bf40bb40199bc2013c73880391d92465c110817500ae09bc33d8d29013e006455189da809f04346f081750a1a39c4764815d01d6042407d8069010e19ec3388677010a06e41c48e4719b6018403180cd00a60a5c13f829106520ee411280d101ee234426b804f08720e3c375821b013a01cc31b84f50ee10276439809d10e9034619480d0819b05747df8069010e39c46f08175021a02140ae809f0eb61c3c26b88d0810b19dc338867b021234a404281b50526007c066879d0b2e030c21a840306da00bc03180f701a3134446840cd883e037c2e983150626092c6a740879bc20424034817502ba03440438d2902ee0a6432e86690fce089c828408781a239c46f0817502ba027c06684c321a61d6c5a9808681a304247388de100d204340ba816902ee19bc33480c31446009a034cde102ea39c40ae80690a3209bc0b4900305fa320c0bb406984de01a2043c4d70dd101a66f081750a1a39c40ae808705fa01a2043c1770986027c8698b5316b60ef2042ca1f1a510166240835680a7027c0728cb7052201840df875a809f027c626875a80573e14015404395d22bbc3278af0806b150c06784810a01006e13780b50036010c069803516722de4531864f0ca22ddc0298b74808702d422e801b008630fc549864f009e30f443b805382e23a52027c64f187a30dc8658c2f00a643140274053986e0854027c23b1849010e05a80530ca209bc61d40358036117405a8481030a00d4021826f194602245788d9f2196013c05a8af108ba18941908e2f0eb9013e2c7842f02e20ada021c943016a1204237847b009e0abc22e8ca300860264858839e80872bc46a48abd1f76085469582510085013e865826f1a923624858831e806b006c22e80b50902061423d848308de193c32880352196013c042826f00b208240e0821d042a257c4c584af11020bac54c4059a196351412b898c809f432c13990c520be43148658185213a257c4c28989022e05c40a28104806b061405a803504e6043c04482af0086427439d4043930a05c480c90bd0b7d00d60c2808504de022410481c1043a1cec4c58d7d095e0bac440401b88ba02d4240846f08f6120c021801b006a0344078864f0ca2013c608894317e9013e0c2804f04e62fcc5dc8a7d055e0ac42c285ad0e7a26144c480ef1c7638bc01c808720aa0162027c26f009e2fca078c0d104de2fda01ac03500a709bc61f4035816a010c00d864f0ca2014c62780351879014e05a86510902010c00d805304e630ec2c2862106a5014e1378c3b009f085415986212005010e22e826f1739006e00d826f1871006e1378b2a800707fc0c58175009e0c9c0f1800302a6080c10b8193047e38ac150868504de19ec33385f300362f1402182610de21b5c0d58dd50095010e3258c19003e1bc4004802900a6337200dc037012a37ec05883ff0c8201944aa4009866e15940cf8f3d02d9000e00481ff02ea013c00d826f064e19ec078841f00ca010c00e80b1012a0c7420f80030416070c3ce8dd51e1e12cc0a886da81e3001c070806500860d9478e813b0d424572070c0e101e9006e003800903fe062c0278327003e0bbc0f981a50cf6199c16f822d0036059c20f80f1049607ea00dc065008602c420e801b012a21bc2528463017630ca0d2c007003e07cc21182ef016a0ef429885410a7e068c0eb8075083a069407b84d50466107c21282d50da63c320d2c4810b7607ea0c9c153042e0aaa0c5c6eb04dd03d607a81fa82df00dc86c8f1682db0e9422b40f1841e0834078841e82cf081c0fa841e82a308cc07b40938c9609ba027c0991be23f1c04981512196026413782351be23f1c86081af02ce0c9c0b18ee3009e46520b3c151064e09bc10086f102ea0a843ca817521823f1c04c8df104fe3c343b78de503f206aa0a8c26f231e19ec117414387d6093c3b9413f89a613741ae412d9c8e400a067c0cf025a31b209bc33b062a468400f412d819e322465d8c9d099209047598bc121ce04b42178f7a825b334459f81db1999033e0968bc1026e306c5d980cf167e054c0968d9c826f04b45e08cbb20e60934669412d81322ab40ac412185e202d208bc5010a85044618b801e821f32744468ca281fb078c0d480fd0146342430381058cd239f2051cc9f014631cc0f48c6901fb078c08781a881472a9405181e3020a03f4163803d021e3a7c02d908f088a130c09f8088821f252c04740fd8146078c84f80fd1d3d041605181e3058a0a3c84f8e9e81fb1efc1678e1d1faa00ac0ee818b03a1028e07e8c9f192a07dc0518b3881fb327c7f48c94814720840f190af1f6a06a2044cc230cfa02d201ec3190656007e00f810f00e2028c01e810512460bec04481270d5a01cc0ee8efd1e7a0d8415d85d50a322382044c03d037a028c00f810f00e2232407e89e9011237643d780cb0221043e01e86ed021d04460ad8914821f00f40de801f13d2028c08281111246231c0598efd003e27a42418dd90f761c9406e80a90f661cbc2788111014604ac0d588c902fe044c0874111822e00f425e89690f761c9400f8089025a057427882e70f02)) (q (ReplayFast.packedGroup 6 0x2fc05a42338c96402a118c64b121d08be3258496809f192c027422b8c961262113ca170169020604080b4829f053c05a401b8c96006a112c64b16b1079e18881e684430b2405a421d848602d2061c0c30169086e11780b4832f065c05a406f80de007a10ac5b5003d05ae188816a809b192c02642118b66007a105c52d003d0826425801e80cb019405a41998332007a103c261003d08161f2801e840313f405a41ff86221d6a0fdc31105e907de325862083eb192c4a941f1862246120f7c57b016903ce07980b483d736bc00f41e99a5202d20efc31109e5076e325865883a7192c3ae41cf8c9615ca0e5c9c5003d072618890c0838b0c445a941c38c9607c20dfc47d003d06ee35b801e8373192c37e41b38c961b0a0d7c8d3003d0046008801e8353366c00f41a792b602d20d2c465003d068632587b68337192c2aa41938c9615420c7c9550169061605a825f003d05f658c801e82db192c73e416986221c220b3c64b0881058e188908082a73a5c05a41518c963a520a6c3112221051e05a8535003d05161b5801e82773d2c05a41378a92007a096ceb5003d0496890801e823740bc00f41199be602d2088ce6b003d043e756801e8213390400f410386b6007a07ac335003d03c6742801e81cf0c4470d40e58db6007a071c64b1c29037e36b801e81b719dc05a40d38ce202d2048c66f0169023e33380b480ff199405a40778cc602d202dc65d0169012e32180b4808b19b405a40398cd202d2012c163003d008e143801e802f0a1400f400f802e003c78b401582021042009c0030c69002e0d98023001606d400a400b8046004c0128049008a0104005817708a600e4378804a807305dc567840b0cde0ef404886b91ffe346c2bf867f0731002e0118041001601dc118402384ce008c21682c28047099c26180990045005600a803900b6113c5af80778072113c0b1817d0526234a02dc05b016a00e47e38013081610ac04c894b1c7243046f8816307361d44109858715e605340ba8aa480b700e47e3801303be019402d8099218237c40b1839b15ca38241e5867515d9016e12281eb079619d449940398cde3b5200ac013007210a42168453159e0054335807703bd005601c8591038a10a40098007085a114c17e804b01220ef44a48163077a0c2c00f833702ba05845198461002a1a6c0e98801105d012e21682fd0a4204642438073040a058c07780c90d7a036a01cc013007207cc00f816302ee35c436b8512807305dc2158013070a175c025803902ee10846b885da8097077c1e58675051900e60098007016a05dc36f86e11a7e04dc16f8d491a8e096c3268d1f0cbe0a32009c039154a004c01c80ad02b210b47894039802610b4056802300b605d403f80391ae21084057804b0842022a03fc0af1bf6015c8d7834f221a3c5a02dc1fd00b60e02025c5411ae205c43af8f0d0dc21b7469f8bcd079e15dc6754039802602b4011842d0ebe10844a590c11be215040258f0d059606aa011c39f04cd004e01c85410072004c0b1817d028209840d540138026008c0bb905304cd008e86887d30985004e073801f00720d5403f808f0026002c32d8f1702320c940d584370046064441f408f86aa01fc01c8231200a05dc047866f05f9023e0ae8541035500e61aa817b205e05fc5d18e7b011e05740b090050072016c00a82110526046c16640d183422fda066c5a71daa09ea062c4350872100c70e885503de201a05fc0651d2d029603e802e81430b6c05a409f8dc21b947bf856717a902768c381c91ecd021e08181ab02f50216170815080d30ce405a406386be007a030c67b0169011e023841e80a70c8c00f40478496091a01ecd431b0635cc19181108033008c00f8905007a06e400c8125024e038c26c8f5912023982011c03d00320494723803d0622412418880230032137426c815d007a38043ad403d807a0064084802320d62ec40da8bc91a52159c2ac80230032187c0ae83ff02f6063c22d4023808e014c0308d2902ba018c0cd806100a6008c023801909be137426c84d3036a0114428851d09be2342031c02300c2014c00c84df031e069c468406184de008a029c047007b05d44cc81bb0079008e00c812502ba008c0ba89990612066a011c047200605dc2c88023003213640ae8376808f0064011815d09b20294291860f09b20ad2011c019024a049c07184d9004606ec34f818f1cc20bfc7ac82548047018c032801909a6137c011815d0336014c03184d909ba0e2c0238bd505fe095430788290032134c26f802302ba066c0ba81a300a6018c26c84dd0716011c5ea82ff04aa183c26180610b2e0dcc199829f05321a9c1de40638046006426c806305fe0954307891c80c70574011819b00a60e2c0ba801909b22ec4022900309861d6c06288ee80a7008c0ae80530335018600c84df09ba1364269815d08721c2c02382ff065e2f543ad81b51791014e0ba826f0cf619c40328438809f06d43618bc8804700640c7869f037200f200cce71009e00640a38e711bc2013c01c8ec9232e0064108805702ea04b200cc05300460062029ce71009e015c76480391e2e465c28682f103820ef2011ce71009e015c76480391bc2465c0ba81fd040604b200cce71009e015c00c81b5017e014c7648019009e39c46f08039232e083402b81750046) (ReplayFast.packedGroup 6 0x24c03280090016086c0068011883e034c070400d800a0c9c03c820d042e002c10d8a6b01fe000c0f44005801a00140ec80650012002c013806b0022004c233884f117e00545228469027e005c2198e3b0a3e1c4407581ab019a06745f5833b02d6381408182dd1375005e00280650012002c0ec80130022213c00a80271bf602bc00280650012002c00681d9002600444278015148a11a409f802700d63cdc00b805f01f607644278a3308ce22fc0bc831b01d206ac527819d09d60cec1408ed11375005e006800503b2004c008884f002a2914234846700160194004802700ba01f41ae8229099a13440ee80a31c5e06ac0ba82151dfa0cdc0e881ec802b002c00280650012009c1ff8119086602bc00a8f1700b6087a00ac00b000a01941ff8433015e089c0c78009027e00ec02b8157146603ec1444013800a003423f8081001a11fc2368011001600140328009004e22cc00984a5108e0194004800b027e01ac79b8015128a0b9c2d18a410a4a3b2c77c87ed066e045407581bb136638ec0ab8102802b1294423808300fa00bc73080e900be0c6c00b828114820cdc7fc89b28027003423684a5108e11fc008800b000a0194004802703b206ac48480fd192e251419b807d071a01ba008c00b000a01940048027001a2e0400a80130036052c0198197002211b407689088023002c00280650012009c019800d03b22e0400a80130036052c0cb802308ce243452280b90e7e0042019c00500ca00340058009004e2e0400a801b028238ec0b881d90bf211fc234816b005b051c52240238016002401381d900ae017403d847f08d2069c522401b970200540058009004e03fc64f8c9b078a01ea009c19f00363302006c00500ca00240058013004e00345c0819f1982005400dc05701fd0036009800503b2003400d800b00ca0024013806b1b06037439187b500c60cdc0b58f1f06c5006e0058ae9000a02a4061839b04f5004e00281d90016033c0d58065170200540098009004e360c5748d8d028205240a586e5023a004419b81bd0ac9004e00281d900ca0024005833b001a033c0d581bd0aca009c6c1814906ce35ea006c00d001600140328f370012057476480191d8638ec054802715d22bac5738d971b2231840358da10066037438e87230f6a004c1ce834b036a2b5a009c57503b2102c8cb805703c63c5c1ca878b0f92172c2e389250b3e22fc2f789ba801b00340ae8019024e3b0c738800500ca002c71d8f370012009c02b86b51252055c14080e8801b00140ec80650012002c06781ab03ca047c006802715d205040a4814b0d6a38ec8d382d1023a109c2d8805f0516063a006c00b00120dd40448e39104900160058009000a02240068e39001a002c00480050112004c37381448027002c0028009072e351c14d8337045a0b7a002c00d219600340058009085e009c01b81b3000a08f469c8ad720be0c8400982490dbe375407c8b2e80270024005808b06ba07740c14005801a002c004842f004e109c0cd81b30342074c0ed90c50b2200146d0896b03fa38bc104815f066e055c74d82de801b00240058013017e003480181cd03b61944068896a801b002c006801386aa00240058375086a130c21c8177018a12042018049014a00b2006c6071f8e059a004c00b0012004c00d835100460dd421a800d01ce014a011c00906a2004c55a88b48037004c004800b00ca10e480c8cfb156a0d442df40138b0a002400980390d9e060c0e781d10432084c08281a103ee08940b2900302e20d02009c03900120bdc00486cf034238d2004c01301260022009c009004606cc0b681f70802010c053801310ce34e405790b10cbe3462009c0430012008c2c2804d0372004c00d816d0802002c05f8f0d0069004e011800903ee05b42008043014e161402681a10366004c00581830d92011405f8ad71a8600f4757915f1e1a08b4235837d1321011600481830086004c0058483090205ac0e0808d17d5010e004802303ee06cc021800b099a13543fc886715d20b8c02c4043804600242c281b30372002c0a8815f02ba032416b8ea109020eec02f80be8047004c005802302ee039c21a40238012004c00580ad0046071402181e68047004c004800b157a35c441290b100ce11bc24081f3094a06b416b40098026002c0ec80db007202d4032804519f610c420080e70b0242c432f90bd03e6001c1c2812106f201cc0048e5506c5004e009804f0016019401c815308621004011813c808b00e436482008047002c03284310802145c011821c8027013c0328045001610e410d8012809f06440278053012607dc0058099116a162c12c8cfd0047008c0d74099813207dc005804302b1014e02781f70902002c21c830520d2024c016c00b0986091401680d51e822fd43278bf6809f014c027800d0b0a066c0d0809310ce0822006cbc9001a05da029c48101ca004c6b8875f157a162c85e82e100a6008c1044013864e083c00940e5890211bc241800b0c7a0b5c072800306822912072c58503660684072816d084e10bc240800b004a014c0e58165080e066485884d506ad0646005809315d2064456b8825036a162c0cd81a104110646049800b03ee06441ba41f78b0a07da0c8c0990016024c5748158819b064400c408b8a020d7200fc08b003d02fe32580cc816b))) (q (q (ReplayFast.packedGroup 6 0x74413a853300d600b4111801303f6018400a4013834a004c030801c805b0ab40e382bf05721a9419d81310d660d2406f4023800e002c2db81211dbe0f0a00ec00501b6000c0f7820d0f3a107a00dc221014215b2003c01b000e007419b8013837e00b2003c01b097a004c005800705d60b9c4a84007800a006c01180071e1e1a8471581d90026002c095809d00621284656802d03e2104a016c00b025607640d5809d00c60842003c01b097a0764009800b0256008c0e8801d035600b4003401d803a006a011c10d0035004e002801b0942002c09581d9003a06ac0ae809d0006081c0f98037002602c415381211baa445c88186df069a0c94044401d800a002c09581d9013a049488f81f302c216e4058401b8036007401181bd1381008e002800b004613c400d81bd147e035c0028023003606f451f8479001613c447285370f5e032c09581d90356244c06781130f4a00e2011c01b03b206f452c401d837a0014005801b0256076452c85ab11ca14dc3dd87811c62265a00dc005003a00f40058045003628dc4d781f300a9006e002800b09ee011447285370f661eb43d887970f5e04e4065803d00760bac09581d908f2010c0d5802302fe02a400d8415009226dc47384ab1eb6131435f404980160bac01e80230f661eb43d780cb1bd212ac20d890a803711e400d800b025607640d580cf00d200f448480490ffa26ca00dc005001613dc47285370f661eb401e82eb00361f5c25c4043803a010a024c005001613dc47285370f661cbc3d687b10b9a1ebc295803d148226cc24f8393207225dc2f780511e690116002801d0d720764820804383e6081a01ec01d03e6044201dc00501d6002c17584f70256076401d81ab11b623943f68537109201cc3d78907027211e45b480cf098e01a4484886508bd00ee01d80eb00160bac27b81d90046006419d803d137638cc39782070ef60dc201ec00500160bac27b88e51d5214da011c0050016076446d88e51cae2124473401d807a002c03582eb004603ac097872f0ef600740ec89bb1c62264a01ec005001601ac175802301d6007435c81d9208200ee1b08018805b002c09580428047008c35c823700d6002c095802d040e00f401d804384e23bf446c9197239a053c413403d80160bac27b81d91376045419e87f480770bdc0918efd1e7a055c0a6820303fa400a016c00500160bac27b88e50a6e1eec3c0802306e2081a011c00500d6002c17586b9025607640d5817f01524104472901f07f2241a00ec005001623943f6401b801601cc39783d106fe208c097400d82ba05d43e2915e8017002c006836280170074002801b0016330c4728fe3037a1d2429b87bb0f02008c01d8a3e8047006c0058cc101662b240548810803b0074002801b116222143ff87bb0f02225a00ec005003604440de88b1110a223c46284050ffd006e0ec88bf001b4044005c00b000a07640de904080170014011800b003606f400e803d147e003427786d111ca14dc3d787bb01961e040168e45021226ba01ec1bd0ffe272c3dd80b70f0220b408489971c8a258201dc9af19c2261a016c0051dd9007e0028986803706f4002801b003e12845c084ff239600b408f82f9036e041c78e82f321c100b600581df0351007e00d800b003e0cfc46e401f80360cec080801f023e0be40f5812d05063f7200fc00b1bea006e002801f0016006c483401f800a244c277800b003e239429b87bb0f0204444738ce111b9007e01281d909422e047298087071e003405487ff0f621e5c6ed83fb003d002e0ec802d037a002a016c02d007606f4098403b805a075c01e803b0ffe1ebc0658fcb037a05ca01ec005005a00cc00281d7005a00f45c0838f09fe07940ec85270ffe1ebc3d880cb0f2e39fc01280870152408c8f880f3037a12d201ec00503b2239401d87ff0f5e032c73f81bd0d6a081406f82ed096900ee0028033837a133a016c00503ae076435c84ef005a239429b87af019600cc1518fcb1cfe132c35a820501be0bb4274403385be00140eb806d08f2033c277802d11ca14dc3d780cb0d7239fc019803983b204da019c00503ae13bc01688e50a6e1ebc0658fcb0a1d00b6002806d09de1b447298547096e39a40124027800a149c20e4023800a008c0ec81ab004e00b40ea836904f211e43ff80cf0f5e032c7e5830f037a04da016c005004e008c0ec81ab005a218c42c84790ffe033c3dd8781006606f4102886b19c2216a019c1d90356032435e802f80c2305a016c027005a0af40de8882805b001401381d9035606f40168479057a22ba016c347016e033c0c480611fa23f2403580a90285009e00281d9037a21a2011c1d9117e0d8c00b8fef003717d43ff4017800a22c2009c00502dd004603a81d68017002c134400f800a0da427382a309d202f41d7400d800a28fc03689068017001425f8075012d00261b187fb03ad001600283270012002c0498065001a174c106821b03d2000c2ff800501260034193800b00ca00242e9820d0406086c0f480030012102c6358cbd18ee0e1c65c400d800a024c193800b04360044106800d00fa0654002800b043607a400180af0741003600580050126086c1938011041a0054006800f002500560698b56802701940ec847f08d205ac012802c8023001404980650012002c008400d800a) (ReplayFast.packedGroup 6 0x2bbc011833703ba32c41038009000a017c01e8029066e037c0128065194206ac22380410b7d006e0378d98802b001445d804f14a9004e004805f005e033c00a8009005e004a00ac05f0005004e01e8d98800f008400384e2800b01bc00240078152004a002c009000a017c16f80490392015a002c007000a1bb423340118012017c0084013801203ac0ba80610029001e02f8007023600240548007006206943ff87bb0e4a075c7e482de800f0024003801180de015a006c0ab0011001e00487ff0f621e5c01880a9000e0e3c0298416800f05d400290e5000e1184029818b1fed001e0048175000a439435480250d161b3436486cb000e11c42304007815214c400681ab00c60144078835d009a001c0fc400d801200ac03583f8800b002421180051232008a002c02303ae03bc002802103463bec0758015021a108c1b1800900e6011425382e50d4a0152002c009000a008c298801108450016011815d0042138c0d1803f0032006c370801307c6003426c84dd01360012009c0230042006400d86e70dca068c2718095018e170455984a500260b7a00dc009004200641058efb09c600fc01781a302ba133426984f90a020f8c03d80711bf6025407d81ff0dc21b9c03385530ab6158c0c6806d0bfa012c02383171b4e36a401d8da4800700240018058802f0024019807d019d00560d8811680130024013400f80a600f4004c009002a003c00d801d00d1003e00a80090016003c00b832d003b0d0c00f400f801e419c01b400f802a00240058d63001e1f3c00f40158072005400780ef0dda0024010820b002e006c07583310b79005600483450dda03bc00b801b23de3914716827c8013002400e801701de008c0778039023e002c25e81011ac601746ef800f0f7601ac3928fd1003d002600e8111001200e4005810b03e6003c035801480131bb40044005800a027a003c0050466001a03ec0050462001a03dc007000a08ba03cc005016101de0038005045500d601a800680e300141b2406f8126001a036c225000d01a6443800680cf00147bf4065800e00140fa40618d62001a02fc0052346001a02ec0050885016e1e9800680b310640034057942a001a02ac135000d014e003800503250146002817c809f3c14003404d800a1022025cde7000d01263ef8006808b1e4400340439c6e001a01ec617000d00ee32680068073001451d4037800a28da019c473000d00c623b8006805f11ec003402d8902001a013c0050839004e3168006801f0014483400980360bac004800b001e068c010815d09c603ac00c80a906760dbc3bd877d0e5e1c8c7c1903b01b1003e0028013001e241a009c00511c6474c4ac400980120074003800500360bac51d89d5130e0cfc09b400980260024011c183000d007600289ae8013004c00d80050016033c0d18907000a002200dc005147d004e00981dd00e604ac0058503019e06ac00ac005000e26bc51d8b4b1df9004e00280070026002c06789af120e3bf477d80b3019a28ec3e688c7026602a40358073127e46ec04281c102aa3d7c07181c310e1004e00580cf0256060437681aa8017001c002848308f628ec003800508f6120422e80ef022e1bb40d1800b147d003e71681108017001c002847b083a241c4588009a3a6261a003c00b0256076400a81ab0026003c345800700361ffc23c80090f5e033c06584610fe611c40758069003a043a004c4bd0046004c005812b03b200540d58479019e001c09b800905bd008e00987ff0f661eb425e8026802b06f400a80131bc61ecc3d68023004f003c34580070016108c6f4850e8047004c00d8fe113950056003801508c200140ae911f001e0764005812b013a12840098007060e3c7c3d987ad0d16000c1a688b508460a544158de91eca143a00dc005000e107200ac005000e107400580070256076400a809d08c10056002800f000e002c00a806b00e601c403485990276008c8c684b30d3203dc00d81210a89008e003841f06ae0484153840e802b004c05483f88027001c0ec8466801f001c0ec84670026003c002800b00e6001c1d184cb207200ca007c013001e002c03983a2801f001c005801309e2009c29b87bb0e4a1ebc065800f1dfa02cc32b400f800a001c151800b0256003c273916b0309004e0028007002611e420e4013802a05740de80131dfa3af4011802d00961b7c047807700b600bc0bb816301e900be00284511bf63de420384d501ed00b600a80131dfa02cc1b08019001613c400380270a6e1eec3928f5f1d3a46ea011c36100323bf40ec80690122018403f8137104e276c7af814d23762af470882648027004c003850e802b002c09581d900290076003800b03ae3c2c2524013837a002c09581d9002600560d580cf00d2032401780070ac1004e0058007004e004c0758e570845004e009800522ba1e7400a800b09e2001c01385370f661eb4397898f00460a9413a801d00d63cd4211401d800a002c08a82ad0f5e04e43b087b3000e04ac20f80690846129435283a517b2107416f80bb2012096c15f4015800a1e7400584f1000e009c29b87b30f5a1cbc4c78023022a0ab43d8879702560b640c38891083e01a421184a51bd2107423083fd1c91004e00584f1000e009c29b87b30f5a1cbc4c7802302ba045415687af0ec204ac15582a905b2)) (q (ReplayFast.packedGroup 3 0x3ec35680c0800f00140018011006a01ec00780068023005c001400580060014005c07d00250016001802d001601cc0028fd100061bb448980430056239c0178110800b000c38e872101961e4c397800500621bb4489400b81de14c443680270dda2312001c0110006017c007800b00ee006a001c05f001e00a400f8025003a000c0bd8179156200fc03c80df1ba9000e02f854100050076005805f001e4532008c01d002100160ad800480130ba400440379c0a0012019cfdb001100c602d8004805f05a4002402b809e0012013c0750011008e1b38004803f0cdc002401d8012001403780130362166402f803d0052) (ReplayFast.packedGroup 2 0x1000a14c40f0800300be003c002800111ba068c0378ca08007017c0078029000600b400680330e3a1c84065872f0252008c7318008800b002c00140018006001400081a300150006002815d223e001c0028003002200d403d802100320cec271803f01d640440ae8015117601cc01b82d90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27647 : (runProg 6 (evenMask 217) (s27647,get4 s27647 0) p27647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h62 h64 h78 h87 h90 h94 h110 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1020,Z5769,Z1020,Z1020⟩,⟨(R u109 Z1924 109),(R Z7001 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z182,(R Z4972 u87 87),Z182,Z182⟩,⟨(R u90 Z1283 90),Z6062,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2068 8),(R Z7322 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5282,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1448,Z6550,Z1448,Z1448⟩,⟨(R u107 Z2273 107),(R Z7444 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3319⟩,⟨⟨Z724,(R Z5556 u87 87),Z724,Z724⟩,⟨(R u128 Z1671 128),Z6843,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u49 Z2531 49),(R (R Z7653 u24 24) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4388 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,(R (R Z5800 u62 62) u126 126),Z1037,Z1037⟩,⟨Z1973,(R Z7065 u16 16),Z1973,Z1973⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨(R u65 Z233 65),Z5018,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z6234 u16 16),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7339 u16 16) u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u107 Z551 107),Z5360,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1505,Z6702,Z1505,Z1505⟩,⟨(R u109 Z2327 109),(R Z7492 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3394⟩,⟨⟨(R u78 Z806 78),(R (R Z5661 u62 62) u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1772,Z6874,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z7682 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4614 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1103 22),(R (R Z5841 u62 62) u126 126),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2020,(R Z7139 u94 94),Z2020,Z2020⟩,Z2819⟩,⟨⟨Z344,Z5051,Z344,Z344⟩,⟨Z1385,(R Z6366 u94 94),Z1385,Z1385⟩,⟨(R u43 Z2212 43),(R (R Z7367 u16 16) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z602,Z5398,Z602,Z602⟩,⟨Z1575,(R Z6774 u16 16),Z1575,Z1575⟩,⟨(R u128 Z2481 128),(R Z7571 u24 24),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3467⟩,⟨⟨(R u90 Z923 90),(R (R Z5705 u62 62) u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1837,(R Z6926 u16 16),Z1837,Z1837⟩,⟨Z2648,(R Z7791 u94 94),Z2648,Z2648⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4928,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1171 u24 24),Z5978,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2052,(R Z7232 u24 24),Z2052,Z2052⟩,Z2870⟩,⟨⟨(R u1 Z414 1),Z5248,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,(R Z6454 u24 24),Z1421,Z1421⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7411 u24 24),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u127 Z1617 127),Z6801,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2514 113),Z7608,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩,⟨⟨(R Z988 u87 87),Z5738,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1876,(R Z6962 u94 94),Z1876,Z1876⟩,Z2669,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4200 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z5777 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1939,(R Z7006 u94 94),Z1939,Z1939⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z189 u72 72),Z4992,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1290 90),Z6082,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2078,(R Z7326 u16 16),Z2078,Z2078⟩,Z2942⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5296 u62 62) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1453 90),(R Z6582 u94 94),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2277 107),(R Z7455 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3326⟩,⟨⟨(R Z749 u16 16),(R Z5567 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6852 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7657 u24 24) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,(R (R Z5809 u62 62) u126 126),Z1041,Z1041⟩,⟨Z1981,Z7078,Z1981,Z1981⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨Z247,(R (R Z5027 u62 62) u126 126),Z247,Z247⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z6258 u16 16) u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2155,(R (R Z7344 u16 16) u94 94),Z2155,Z2155⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u107 Z558 107),Z5368,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1510,Z6725,Z1510,Z1510⟩,⟨(R u45 Z2334 45),(R Z7508 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3413⟩,⟨⟨(R u78 Z819 78),(R (R Z5670 u62 62) u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1780,(R Z6892 u94 94),Z1780,Z1780⟩,⟨(R u113 Z2603 113),Z7720,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4668 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1113 22),(R (R Z5848 u62 62) u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2028,Z7146,Z2028,Z2028⟩,(R Z2836 u87 87)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5197,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1395,(R Z6402 u24 24),Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R Z7373 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3089 128)⟩,⟨⟨Z608,Z5405,Z608,Z608⟩,⟨Z1583,Z6780,Z1583,Z1583⟩,⟨(R u49 Z2496 49),(R Z7575 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3495⟩,⟨⟨Z954,(R (R Z5715 u62 62) u126 126),Z954,Z954⟩,⟨Z1851,Z6933,Z1851,Z1851⟩,⟨Z2652,Z7803,Z2652,Z2652⟩,Z3799⟩⟩,⟨⟨⟨Z139,Z4932,Z139,Z139⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5994 u94 94),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2056 8),(R (R Z7295 u16 16) u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u128 Z2877 128)⟩,⟨⟨Z455,Z5258,Z455,Z455⟩,⟨Z1431,(R Z6470 u24 24),Z1431,Z1431⟩,⟨(R u43 Z2245 43),Z7417,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u109 Z660 109),(R Z5536 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1647 u24 24) u64 64),Z6812,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z7619,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3582⟩,⟨⟨Z993,(R (R Z5745 u62 62) u126 126),Z993,Z993⟩,⟨Z1881,(R Z6972 u24 24),Z1881,Z1881⟩,Z2673,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4248 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,(R (R Z5784 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1959,Z7027,Z1959,Z1959⟩,(R u113 Z2726 113)⟩,⟨⟨Z194,Z5002,Z194,Z194⟩,⟨(R u90 Z1336 90),Z6118,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2087,(R Z7330 u16 16),Z2087,Z2087⟩,(R Z2970 u26 26)⟩,⟨⟨Z512,(R (R Z5308 u62 62) u126 126),Z512,Z512⟩,⟨Z1466,Z6630,Z1466,Z1466⟩,⟨(R u45 Z2301 45),Z7464,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3337⟩,⟨⟨Z758,(R (R (R Z5575 u62 62) u87 87) u126 126),Z758,Z758⟩,⟨Z1742,Z6858,Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R Z7667 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4514,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5818,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R Z1990 u110 110),(R Z7098 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R Z2809 u63 63)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z5034 u62 62) u126 126),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1362,(R Z6278 u16 16),Z1362,Z1362⟩,⟨Z2178,(R Z7356 u16 16),Z2178,Z2178⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z587 u16 16),Z5379,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u94 94),(R Z6748 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2435,(R Z7532 u94 94),Z2435,Z2435⟩,Z3436⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5688,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1807,(R Z6908 u94 94),Z1807,Z1807⟩,⟨(R u113 Z2616 113),(R Z7777 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4704 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,Z5857,Z1160,Z1160⟩,⟨Z2038,(R Z7175 u16 16),Z2038,Z2038⟩,Z2846⟩,⟨⟨(R u8 Z357 8),Z5204,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1409,Z6418,Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z7383 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3102⟩,⟨⟨Z613,(R (R Z5415 u62 62) u126 126),Z613,Z613⟩,⟨(R Z1594 u63 63),Z6786,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2506 113),(R Z7588 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3503⟩,⟨⟨Z962,Z5722,Z962,Z962⟩,⟨Z1859,Z6938,Z1859,Z1859⟩,⟨Z2660,Z7828,Z2660,Z2660⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4942,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z6010,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2060,(R Z7307 u16 16),Z2060,Z2060⟩,(R u128 Z2881 128)⟩,⟨⟨(R Z483 u26 26),Z5265,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1435 u26 26),(R Z6482 u24 24),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2249 43),(R Z7424 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6822 u24 24),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7635 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3601⟩,⟨⟨Z1003,Z5754,Z1003,Z1003⟩,⟨Z1885,(R Z6976 u24 24),Z1885,Z1885⟩,Z2677,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1033,Z5791,Z1033,Z1033⟩,⟨Z1967,(R (R Z7059 u16 16) u94 94),Z1967,Z1967⟩,(R Z2755 u62 62)⟩,⟨⟨(R u65 Z226 65),Z5007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1347 90),Z6182,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2099 u72 72),(R (R Z7335 u16 16) u24 24),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u107 Z542 107),(R Z5335 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,Z6658,Z1477,Z1477⟩,⟨(R u109 Z2323 109),Z7475,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩,⟨⟨(R Z773 u111 111),Z5653,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1756,Z6869,Z1756,Z1756⟩,⟨Z2574,(R Z7674 u24 24),Z2574,Z2574⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4548 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1094 u87 87),Z5828,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1995 u110 110),(R Z7112 u24 24),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R Z2813 u63 63)⟩,⟨⟨(R u8 Z309 8),Z5044,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1381,(R Z6314 u94 94),Z1381,Z1381⟩,⟨(R Z2202 u110 110),(R (R Z7363 u16 16) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3052⟩,⟨⟨(R Z591 u16 16),Z5387,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R Z6767 u16 16) u24 24),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7567 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5698,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z6920 u16 16) u24 24),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2633,(R Z7783 u94 94),Z2633,Z2633⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4923 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,(R (R Z5866 u62 62) u126 126),Z1165,Z1165⟩,⟨(R Z2047 u111 111),(R Z7184 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z5225 u87 87),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1413,Z6434,Z1413,Z1413⟩,⟨(R u107 Z2234 107),(R Z7399 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z617,(R Z5524 u87 87),Z617,Z617⟩,⟨(R u127 Z1608 127),(R Z6794 u24 24),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2510 113),(R Z7599 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3553⟩,⟨⟨(R Z983 u87 87),Z5733,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1867,(R Z6947 u24 24),Z1867,Z1867⟩,Z2664,Z3828⟩⟩,⟨⟨⟨Z175,(R (R Z4950 u62 62) u126 126),Z175,Z175⟩,⟨(R Z1276 u26 26),Z6046,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2064 8),(R Z7316 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2885⟩,⟨⟨(R u90 Z488 90),Z5272,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1442 90),Z6514,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2269 107),(R Z7428 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3308 128)⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z5548 u87 87),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u128 Z1661 128),(R Z6826 u24 24),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2527 49),(R Z7645 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3615⟩,⟨⟨Z1016,Z5761,Z1016,Z1016⟩,⟨Z1889,(R Z6980 u24 24),Z1889,Z1889⟩,Z2681,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1021,Z5770,Z1021,Z1021⟩,⟨(R u109 Z1925 109),(R Z7003 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2712 113)⟩,⟨⟨Z183,(R Z4976 u87 87),Z183,Z183⟩,⟨(R u90 Z1284 90),(R Z6066 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2069 8),(R (R Z7323 u16 16) u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z498 78),(R (R Z5283 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1449,Z6554,Z1449,Z1449⟩,⟨(R u107 Z2274 107),Z7448,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3320⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5557 u62 62) u87 87) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1672 u94 94),(R Z6849 u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z7654 u24 24) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4398 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,Z5802,Z1038,Z1038⟩,⟨Z1975,Z7069,Z1975,Z1975⟩,(R Z2783 u86 86)⟩,⟨⟨(R u65 Z237 65),(R (R Z5019 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z6242 u16 16),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7340 u16 16) u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u107 Z554 107),(R (R Z5361 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1506,(R Z6715 u16 16),Z1506,Z1506⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7497,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3395⟩,⟨⟨(R u78 Z807 78),Z5664,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1775,Z6886,Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R Z7683 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4616 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1104 22),Z5843,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2021,(R Z7140 u94 94),Z2021,Z2021⟩,(R u127 Z2821 127)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z5052 u62 62) u126 126),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1387,Z6374,Z1387,Z1387⟩,⟨(R u43 Z2214 43),(R (R Z7368 u16 16) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z603,Z5399,Z603,Z603⟩,⟨Z1577,(R Z6775 u16 16),Z1577,Z1577⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z7572 u24 24),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,Z3488⟩,⟨⟨(R u90 Z924 90),Z5708,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1840,(R Z6927 u16 16),Z1840,Z1840⟩,⟨Z2649,(R Z7792 u94 94),Z2649,Z2649⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4929,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),(R Z5982 u24 24),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u8 Z2053 8),(R Z7234 u24 24),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u65 Z434 65),Z5250,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1422,(R (R Z6458 u24 24) u94 94),Z1422,Z1422⟩,⟨Z2242,Z7413,Z2242,Z2242⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5532 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1619 u87 87),(R Z6806 u24 24),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2515 113),Z7612,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩,⟨⟨Z989,Z5740,Z989,Z989⟩,⟨Z1877,Z6965,Z1877,Z1877⟩,Z2670,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1026,Z5780,Z1026,Z1026⟩,⟨Z1943,Z7012,Z1943,Z1943⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z190 u72 72),Z4993,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1296,Z6086,Z1296,Z1296⟩,⟨Z2080,(R Z7327 u16 16),Z2080,Z2080⟩,Z2946⟩,⟨⟨(R u78 Z503 78),(R (R Z5301 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1454 90),(R Z6586 u94 94),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2278 107),(R Z7456 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3328⟩,⟨⟨Z752,(R Z5569 u87 87),Z752,Z752⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6853 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7658 u24 24) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,Z5811,Z1042,Z1042⟩,⟨Z1982,(R Z7083 u24 24),Z1982,Z1982⟩,Z2787⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z5031,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6266 u16 16),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2175,(R Z7345 u16 16),Z2175,Z2175⟩,(R u107 Z3033 107)⟩,⟨⟨Z565,Z5370,Z565,Z565⟩,⟨(R Z1513 u94 94),(R Z6736 u24 24),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7509 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3417⟩,⟨⟨(R Z828 u72 72),Z5677,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1781,Z6897,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7737 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R (R Z4686 u62 62) u126 126),Z88,Z88⟩,⟨(R u22 Z1114 22),(R (R Z5850 u62 62) u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2029,Z7148,Z2029,Z2029⟩,Z2840⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5198,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1397,Z6406,Z1397,Z1397⟩,⟨(R u43 Z2225 43),(R Z7374 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3090 128)⟩,⟨⟨Z609,(R (R Z5406 u62 62) u126 126),Z609,Z609⟩,⟨Z1584,(R Z6781 u24 24),Z1584,Z1584⟩,⟨(R u49 Z2499 49),(R Z7576 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3496⟩,⟨⟨Z958,Z5718,Z958,Z958⟩,⟨Z1853,(R Z6934 u24 24),Z1853,Z1853⟩,⟨Z2653,Z7805,Z2653,Z2653⟩,Z3800⟩⟩,⟨⟨⟨Z141,Z4934,Z141,Z141⟩,⟨(R (R Z1249 u86 86) u87 87),Z6005,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2057,(R (R Z7298 u16 16) u94 94),Z2057,Z2057⟩,Z2878⟩,⟨⟨Z459,Z5260,Z459,Z459⟩,⟨Z1432,(R Z6471 u24 24),Z1432,Z1432⟩,⟨(R u43 Z2246 43),Z7418,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u109 Z663 109),(R Z5537 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6813,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z7623,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3585⟩,⟨⟨Z997,Z5747,Z997,Z997⟩,⟨Z1882,(R (R Z6973 u24 24) u94 94),Z1882,Z1882⟩,Z2674,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4258 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,(R (R Z5786 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1962,Z7031,Z1962,Z1962⟩,Z2731⟩,⟨⟨(R u1 Z206 1),Z5003,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1341 90),(R Z6122 u24 24),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2092,(R (R Z7332 u16 16) u24 24),Z2092,Z2092⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u43 Z519 43),(R (R Z5310 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1467,Z6634,Z1467,Z1467⟩,⟨(R u45 Z2306 45),Z7468,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3339⟩,⟨⟨Z764,(R (R (R Z5579 u62 62) u87 87) u126 126),Z764,Z764⟩,⟨Z1748,Z6863,Z1748,Z1748⟩,⟨(R u113 Z2556 113),(R Z7668 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4516,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5819,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R Z1991 u110 110),Z7101,(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2810⟩,⟨⟨Z300,(R (R Z5040 u62 62) u126 126),Z300,Z300⟩,⟨Z1365,(R Z6282 u16 16),Z1365,Z1365⟩,⟨Z2195,(R Z7358 u16 16),Z2195,Z2195⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R Z588 u16 16),(R (R Z5380 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1517 u94 94),Z6758,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2456 u64 64),(R Z7533 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5691 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6917 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z7778 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4714 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,(R (R Z5858 u62 62) u126 126),Z1161,Z1161⟩,⟨(R Z2043 u111 111),(R (R Z7176 u16 16) u24 24),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2852⟩,⟨⟨(R u8 Z360 8),Z5205,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1410,Z6422,Z1410,Z1410⟩,⟨(R u107 Z2230 107),(R Z7384 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z614,(R Z5521 u87 87),Z614,Z614⟩,⟨(R u127 Z1602 127),Z6787,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2507 113),Z7593,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩,⟨⟨Z970,(R (R Z5723 u62 62) u126 126),Z970,Z970⟩,⟨Z1862,Z6940,Z1862,Z1862⟩,⟨Z2661,Z7833,Z2661,Z2661⟩,Z3823⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4946,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R Z1253 u72 72) u86 86),Z6014,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2061,(R (R Z7308 u16 16) u24 24),Z2061,Z2061⟩,Z2882⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5266 u62 62) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1437 u26 26),(R Z6486 u24 24),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2250 43),(R (R Z7425 u24 24) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u78 Z702 78),(R Z5543 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1656,(R Z6823 u24 24),Z1656,Z1656⟩,⟨(R u49 Z2524 49),(R Z7637 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3610⟩,⟨⟨Z1004,Z5756,Z1004,Z1004⟩,⟨Z1886,(R Z6977 u24 24),Z1886,Z1886⟩,Z2678,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4376 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1034,Z5792,Z1034,Z1034⟩,⟨Z1969,(R Z7062 u16 16),Z1969,Z1969⟩,Z2763⟩,⟨⟨(R u65 Z227 65),Z5009,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1348 90),(R Z6186 u24 24),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2100 u72 72),(R (R Z7336 u16 16) u24 24),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2986⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5338 u62 62) u87 87) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1490,Z6674,Z1490,Z1490⟩,⟨(R u109 Z2324 109),Z7479,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3359⟩,⟨⟨(R Z774 u111 111),Z5657,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1768,Z6870,Z1768,Z1768⟩,⟨Z2575,(R Z7675 u24 24),Z2575,Z2575⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4558,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1100 22),(R (R Z5830 u62 62) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1996,(R Z7113 u24 24),Z1996,Z1996⟩,(R u127 Z2815 127)⟩,⟨⟨(R u8 Z310 8),(R (R Z5045 u62 62) u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1382,Z6334,Z1382,Z1382⟩,⟨(R Z2203 u110 110),(R (R Z7364 u16 16) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3067⟩,⟨⟨Z596,(R (R Z5388 u62 62) u126 126),Z596,Z596⟩,⟨Z1572,(R Z6769 u16 16),Z1572,Z1572⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7568 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5700 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6922 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R Z7784 u94 94),Z2645,Z2645⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4925,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1166,(R (R Z5869 u62 62) u126 126),Z1166,Z1166⟩,⟨(R Z2048 u111 111),(R Z7215 u24 24),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2867⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z5230 u87 87),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1418,Z6438,Z1418,Z1418⟩,⟨(R u107 Z2238 107),Z7401,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z634 45),(R Z5527 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1610,Z6796,Z1610,Z1610⟩,⟨(R u113 Z2511 113),(R Z7600 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3555⟩,⟨⟨(R Z984 u87 87),Z5734,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1870,(R Z6950 u94 94),Z1870,Z1870⟩,Z2665,Z3829⟩⟩,⟨⟨⟨Z176,(R Z4968 u87 87),Z176,Z176⟩,⟨(R Z1278 u26 26),Z6050,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2065 8),(R Z7317 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u128 Z2886 128)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5275 u62 62) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1443 90),Z6518,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2270 107),(R Z7429 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R Z5549 u62 62) u87 87) u126 126),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1668,Z6833,Z1668,Z1668⟩,⟨(R u49 Z2528 49),(R Z7646 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩,⟨⟨Z1017,Z5763,Z1017,Z1017⟩,⟨Z1890,(R Z6983 u94 94),Z1890,Z1890⟩,(R u49 Z2682 49),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4114 u62 62) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,Z5771,Z1022,Z1022⟩,⟨(R u109 Z1930 109),(R Z7004 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z187,(R (R (R Z4977 u62 62) u87 87) u126 126),Z187,Z187⟩,⟨(R u90 Z1286 90),Z6074,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2076,(R Z7324 u16 16),Z2076,Z2076⟩,(R u113 Z2928 113)⟩,⟨⟨(R u90 Z499 90),Z5287,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1450 90),Z6558,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2275 107),Z7449,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3322⟩,⟨⟨(R Z747 u16 16),(R Z5559 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6850 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7655 u24 24) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩⟩,⟨⟨⟨Z35,(R Z4400 u87 87),Z35,Z35⟩,⟨Z1039,(R (R Z5805 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1976,(R Z7070 u24 24),Z1976,Z1976⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨(R u65 Z239 65),Z5023,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z6246 u16 16) u24 24),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7341 u16 16) u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z556 107),Z5363,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,(R Z6719 u24 24),Z1507,Z1507⟩,⟨(R u45 Z2330 45),(R (R Z7503 u24 24) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3399⟩,⟨⟨(R u78 Z815 78),Z5666,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1778,Z6888,Z1778,Z1778⟩,⟨(R u49 Z2591 49),Z7718,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4644 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1105 22),(R (R Z5845 u62 62) u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2023,(R Z7141 u94 94),Z2023,Z2023⟩,(R u127 Z2827 127)⟩,⟨⟨(R Z348 u72 72),(R (R Z5054 u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1388,Z6382,Z1388,Z1388⟩,⟨(R u43 Z2222 43),(R Z7370 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3079 128)⟩,⟨⟨Z604,(R (R Z5401 u62 62) u126 126),Z604,Z604⟩,⟨Z1578,(R Z6776 u16 16),Z1578,Z1578⟩,⟨(R u49 Z2490 49),(R Z7573 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨(R Z932 u86 86),Z5711,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1849,(R Z6928 u16 16),Z1849,Z1849⟩,⟨Z2650,Z7797,Z2650,Z2650⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4930,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1173 u24 24),Z5986,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2054,(R Z7261 u94 94),Z2054,Z2054⟩,(R u128 Z2874 128)⟩,⟨⟨(R u65 Z440 65),Z5253,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1423,(R Z6466 u24 24),Z1423,Z1423⟩,⟨(R u43 Z2243 43),(R Z7414 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u109 Z657 109),(R Z5533 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,(R Z6809 u94 94),Z1625,Z1625⟩,⟨(R u113 Z2516 113),Z7613,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3578⟩,⟨⟨Z991,(R (R Z5741 u62 62) u126 126),Z991,Z991⟩,⟨Z1878,Z6967,Z1878,Z1878⟩,Z2671,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R (R Z5781 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1955,Z7023,Z1955,Z1955⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z192 u72 72),Z4999,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1306,Z6094,Z1306,Z1306⟩,⟨Z2081,(R Z7328 u16 16),Z2081,Z2081⟩,Z2960⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5305 u62 62) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1455 90),(R Z6594 u94 94),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2299 45),(R Z7457 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3333⟩,⟨⟨Z753,(R (R (R Z5570 u62 62) u87 87) u126 126),Z753,Z753⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6856,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7661 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4506 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1044 22),(R (R Z5812 u62 62) u126 126),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1985,(R Z7086 u94 94),Z1985,Z1985⟩,Z2797⟩,⟨⟨(R u78 Z282 78),Z5032,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1360,(R Z6270 u16 16),Z1360,Z1360⟩,⟨Z2176,(R (R Z7353 u16 16) u94 94),Z2176,Z2176⟩,(R u107 Z3035 107)⟩,⟨⟨Z579,(R (R Z5371 u62 62) u126 126),Z579,Z579⟩,⟨(R Z1514 u94 94),(R Z6739 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7522 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5678 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z6898,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z7772 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4688 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1115 22),Z5854,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2032,Z7160,Z2032,Z2032⟩,Z2841⟩,⟨⟨(R Z352 u87 87),Z5199,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1407,Z6410,Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R Z7377 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3091 128)⟩,⟨⟨Z610,(R (R Z5410 u62 62) u126 126),Z610,Z610⟩,⟨Z1586,Z6783,Z1586,Z1586⟩,⟨(R u49 Z2502 49),(R Z7579 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3498⟩,⟨⟨Z959,Z5720,Z959,Z959⟩,⟨Z1856,Z6936,Z1856,Z1856⟩,⟨Z2654,Z7819,Z2654,Z2654⟩,Z3811⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4935 u62 62) u126 126),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z6006,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2058 8),(R Z7301 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2879⟩,⟨⟨Z463,Z5262,Z463,Z463⟩,⟨Z1433,(R Z6474 u24 24),Z1433,Z1433⟩,⟨(R u43 Z2247 43),Z7419,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u109 Z664 109),(R Z5538 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6814,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z7627,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩,⟨⟨Z998,(R (R Z5748 u62 62) u126 126),Z998,Z998⟩,⟨Z1883,(R Z6974 u24 24),Z1883,Z1883⟩,Z2675,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5789,Z1031,Z1031⟩,⟨Z1965,Z7032,Z1965,Z1965⟩,Z2734⟩,⟨⟨(R u65 Z221 65),Z5004,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1342 90),Z6138,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2097 u72 72),(R (R Z7333 u16 16) u24 24),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u43 Z522 43),(R Z5329 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1468,Z6638,Z1468,Z1468⟩,⟨(R u45 Z2310 45),Z7469,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3351⟩,⟨⟨Z767,(R (R (R Z5582 u62 62) u87 87) u126 126),Z767,Z767⟩,⟨Z1754,Z6865,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z7669 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4542,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5825,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R Z1993 u110 110),Z7103,(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R Z2811 u63 63)⟩,⟨⟨(R u8 Z304 8),Z5042,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1368,Z6298,Z1368,Z1368⟩,⟨Z2196,(R Z7359 u16 16),Z2196,Z2196⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z589,Z5384,Z589,Z589⟩,⟨Z1518,(R Z6764 u16 16),Z1518,Z1518⟩,⟨(R Z2457 u16 16),(R Z7534 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5694,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6918 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R Z7779 u94 94),Z2626,Z2626⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4716 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1163,(R (R Z5860 u62 62) u126 126),Z1163,Z1163⟩,⟨(R Z2044 u111 111),(R (R Z7179 u16 16) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u8 Z366 8),(R Z5223 u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1411,Z6426,Z1411,Z1411⟩,⟨(R u107 Z2232 107),(R Z7388 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z615,(R Z5522 u87 87),Z615,Z615⟩,⟨Z1604,Z6788,Z1604,Z1604⟩,⟨(R u113 Z2508 113),(R Z7597 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨Z971,Z5728,Z971,Z971⟩,⟨Z1863,Z6941,Z1863,Z1863⟩,Z2662,Z3825⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4947,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1254,Z6022,Z1254,Z1254⟩,⟨(R u8 Z2062 8),(R Z7310 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u128 Z2883 128)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5269,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(R Z6498 u94 94),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2251 43),(R Z7426 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u78 Z708 78),(R Z5544 u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1659,(R Z6824 u24 24),Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R Z7639 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨Z1005,Z5758,Z1005,Z1005⟩,⟨Z1887,(R Z6978 u24 24),Z1887,Z1887⟩,Z2679,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4382 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1035,Z5793,Z1035,Z1035⟩,⟨Z1970,(R Z7063 u16 16),Z1970,Z1970⟩,Z2772⟩,⟨⟨(R u65 Z231 65),(R (R Z5010 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1349 90),(R Z6198 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2101 u72 72),(R (R Z7337 u16 16) u24 24),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z547 107),Z5353,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,Z6690,Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z7483,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3392⟩,⟨⟨(R Z776 u111 111),Z5658,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1769,Z6871,Z1769,Z1769⟩,⟨(R u49 Z2576 49),(R Z7678 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4582 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1101 22),(R (R Z5833 u62 62) u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2006,(R Z7114 u24 24),Z2006,Z2006⟩,Z2816⟩,⟨⟨Z320,Z5048,Z320,Z320⟩,⟨Z1383,Z6350,Z1383,Z1383⟩,⟨(R Z2204 u110 110),(R (R Z7365 u16 16) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3073 u64 64)⟩,⟨⟨Z597,Z5394,Z597,Z597⟩,⟨Z1573,(R (R Z6770 u16 16) u94 94),Z1573,Z1573⟩,⟨(R u128 Z2478 128),(R (R Z7569 u24 24) u94 94),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3464⟩,⟨⟨Z883,Z5702,Z883,Z883⟩,⟨(R u107 Z1830 107),(R (R Z6923 u16 16) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,(R Z7787 u94 94),Z2646,Z2646⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4926,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z5966 u16 16),Z1167,Z1167⟩,⟨Z2049,(R Z7218 u94 94),Z2049,Z2049⟩,(R u128 Z2868 128)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R Z5233 u62 62) u87 87) u126 126),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1419,Z6442,Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R Z7402 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5528 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u127 Z1611 127),(R Z6797 u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2512 113),(R Z7601 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3559⟩,⟨⟨(R Z985 u87 87),Z5735,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1874,(R Z6959 u24 24),Z1874,Z1874⟩,Z2666,Z3830⟩⟩,⟨⟨⟨Z177,(R Z4969 u87 87),Z177,Z177⟩,⟨(R Z1279 u26 26),(R Z6054 u24 24),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2066,(R (R Z7320 u16 16) u24 24),Z2066,Z2066⟩,Z2889⟩,⟨⟨(R u78 Z492 78),Z5277,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1445,(R Z6534 u94 94),Z1445,Z1445⟩,⟨(R u107 Z2271 107),(R Z7430 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3317⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z5553 u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u128 Z1669 128),(R Z6839 u94 94),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2529 49),(R Z7648 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩,⟨⟨Z1018,Z5765,Z1018,Z1018⟩,⟨(R u45 Z1892 45),(R Z6992 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2688 49),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4116 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5772 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u109 Z1931 109),(R Z7005 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z188 u72 72),Z4991,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u90 Z1287 90),Z6078,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2077,(R Z7325 u16 16),Z2077,Z2077⟩,(R u113 Z2937 113)⟩,⟨⟨Z500,(R (R Z5290 u62 62) u126 126),Z500,Z500⟩,⟨(R u90 Z1451 90),(R Z6574 u94 94),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2276 107),(R Z7453 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3324⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5564 u62 62) u87 87) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6851 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7656 u24 24) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4414 u62 62) u87 87) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1040,Z5807,Z1040,Z1040⟩,⟨Z1979,(R Z7073 u94 94),Z1979,Z1979⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨Z244,Z5026,Z244,Z244⟩,⟨(R u90 Z1357 90),(R Z6254 u16 16),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7343 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z557 107),Z5365,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1509,(R Z6722 u94 94),Z1509,Z1509⟩,⟨(R u45 Z2331 45),(R Z7507 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3412⟩,⟨⟨(R u78 Z816 78),Z5669,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1779,(R Z6889 u24 24),Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z7719,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4666 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1112 22),Z5847,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2025,(R Z7142 u94 94),Z2025,Z2025⟩,(R u127 Z2830 127)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5194 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1391,Z6386,Z1391,Z1391⟩,⟨(R u43 Z2223 43),(R Z7372 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3083 128)⟩,⟨⟨Z605,Z5404,Z605,Z605⟩,⟨Z1580,Z6779,Z1580,Z1580⟩,⟨(R u49 Z2495 49),(R Z7574 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3493⟩,⟨⟨Z936,Z5714,Z936,Z936⟩,⟨Z1850,(R Z6929 u16 16),Z1850,Z1850⟩,⟨Z2651,Z7798,Z2651,Z2651⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4931,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1245,Z5990,Z1245,Z1245⟩,⟨Z2055,(R Z7294 u16 16),Z2055,Z2055⟩,(R u128 Z2875 128)⟩,⟨⟨(R u65 Z449 65),(R (R Z5256 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,(R Z6469 u24 24),Z1430,Z1430⟩,⟨(R u43 Z2244 43),Z7415,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u109 Z659 109),(R Z5534 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1626,Z6811,Z1626,Z1626⟩,⟨(R u113 Z2517 113),Z7618,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3581⟩,⟨⟨Z992,Z5743,Z992,Z992⟩,⟨Z1879,(R Z6971 u24 24),Z1879,Z1879⟩,Z2672,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4246 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,Z5783,Z1028,Z1028⟩,⟨Z1956,Z7024,Z1956,Z1956⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z193 u72 72),(R (R Z5000 u62 62) u126 126),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u90 Z1335 90),(R Z6106 u16 16),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2086,(R Z7329 u16 16),Z2086,Z2086⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u90 Z505 90),Z5307,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1464,Z6606,Z1464,Z1464⟩,⟨(R u45 Z2300 45),(R Z7458 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3335⟩,⟨⟨Z755,(R Z5572 u87 87),Z755,Z755⟩,⟨Z1731,Z6857,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z7663 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4508 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5814 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1988,(R Z7095 u24 24),Z1988,Z1988⟩,(R Z2808 u63 63)⟩,⟨⟨(R u78 Z291 78),Z5033,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1361,(R Z6274 u16 16),Z1361,Z1361⟩,⟨Z2177,(R Z7354 u16 16),Z2177,Z2177⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R Z586 u16 16),Z5376,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1515 u94 94),Z6742,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7526,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5685 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6905 u24 24),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z7776 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4702 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1159,(R (R Z5855 u62 62) u126 126),Z1159,Z1159⟩,⟨Z2035,Z7163,Z2035,Z2035⟩,Z2843⟩,⟨⟨(R u8 Z354 8),Z5201,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1408,(R Z6414 u94 94),Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R Z7379 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3096 128)⟩,⟨⟨Z612,Z5412,Z612,Z612⟩,⟨Z1589,(R Z6784 u94 94),Z1589,Z1589⟩,⟨(R u49 Z2505 49),Z7583,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩,⟨⟨Z960,Z5721,Z960,Z960⟩,⟨Z1858,(R Z6937 u94 94),Z1858,Z1858⟩,⟨Z2659,Z7823,Z2659,Z2659⟩,Z3818⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4940,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z6007,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2059 8),(R Z7303 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u128 Z2880 128)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5263,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1434 u26 26),(R Z6478 u24 24),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2248 43),Z7420,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u78 Z698 78),(R Z5539 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6820 u24 24) u94 94),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R (R Z7634 u24 24) u94 94),Z2522,Z2522⟩,Z3599⟩,⟨⟨Z999,(R (R Z5750 u62 62) u126 126),Z999,Z999⟩,⟨Z1884,(R Z6975 u24 24),Z1884,Z1884⟩,Z2676,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4278,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z5790,Z1032,Z1032⟩,⟨Z1966,(R (R Z7056 u16 16) u24 24),Z1966,Z1966⟩,(R u22 Z2750 22)⟩,⟨⟨(R u65 Z225 65),Z5005,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1343 90),Z6154,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2098 u72 72),(R (R (R Z7334 u16 16) u24 24) u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u43 Z531 43),(R Z5330 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,Z6646,Z1471,Z1471⟩,⟨(R u109 Z2322 109),Z7474,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩,⟨⟨(R Z772 u111 111),(R (R (R Z5584 u62 62) u87 87) u126 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1755,Z6866,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z7673 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4546 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u86 86),(R (R Z5826 u62 62) u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1994 u110 110),(R (R Z7109 u24 24) u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R Z2812 u63 63)⟩,⟨⟨(R u8 Z308 8),Z5043,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1369,(R Z6302 u24 24),Z1369,Z1369⟩,⟨Z2201,(R (R Z7362 u16 16) u94 94),Z2201,Z2201⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z590 u16 16),Z5385,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u22 Z1521 22),(R Z6766 u16 16),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7535 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5696 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6919 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R Z7782 u94 94),Z2628,Z2628⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4724 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,(R (R Z5864 u62 62) u126 126),Z1164,Z1164⟩,⟨(R Z2046 u111 111),(R Z7182 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z5224 u87 87),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1412,Z6430,Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R Z7393 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z616,(R Z5523 u87 87),Z616,Z616⟩,⟨(R u127 Z1605 127),Z6789,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2509 113),(R Z7598 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3536⟩,⟨⟨Z972,(R (R Z5730 u62 62) u126 126),Z972,Z972⟩,⟨Z1866,Z6942,Z1866,Z1866⟩,Z2663,Z3826⟩⟩,⟨⟨⟨Z165,Z4949,Z165,Z165⟩,⟨(R Z1275 u26 26),Z6042,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2063,(R (R Z7311 u16 16) u94 94),Z2063,Z2063⟩,(R u128 Z2884 128)⟩,⟨⟨(R u78 Z486 78),Z5270,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1441 90),Z6506,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2252 43),(R Z7427 u24 24),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u128 Z3307 128)⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z5545 u87 87),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u128 Z1660 128),(R Z6825 u24 24),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2526 49),(R (R Z7643 u24 24) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩,⟨⟨Z1009,(R (R Z5759 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1888,(R Z6979 u24 24),Z1888,Z1888⟩,Z2680,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4386 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1036,Z5798,Z1036,Z1036⟩,⟨Z1972,(R Z7064 u16 16),Z1972,Z1972⟩,(R Z2781 u126 126)⟩,⟨⟨(R u65 Z232 65),Z5013,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1353 90),Z6218,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7338 u16 16) u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 Z548 107),Z5358,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1504,Z6694,Z1504,Z1504⟩,⟨(R u109 Z2326 109),(R Z7489 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3393⟩,⟨⟨(R u78 Z804 78),Z5660,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1771,Z6872,Z1771,Z1771⟩,⟨(R u49 Z2578 49),(R Z7679 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4584 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1102 22),(R (R Z5835 u62 62) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2018,(R Z7115 u24 24),Z2018,Z2018⟩,(R u127 Z2818 127)⟩,⟨⟨Z341,(R (R Z5049 u62 62) u126 126),Z341,Z341⟩,⟨Z1384,(R Z6354 u24 24),Z1384,Z1384⟩,⟨(R Z2206 u110 110),(R (R Z7366 u16 16) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z3075 u64 64)⟩,⟨⟨Z599,(R (R Z5395 u62 62) u126 126),Z599,Z599⟩,⟨Z1574,(R Z6773 u16 16),Z1574,Z1574⟩,⟨(R u128 Z2480 128),(R Z7570 u24 24),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3465⟩,⟨⟨(R Z907 u26 26),(R (R Z5703 u62 62) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1833,(R Z6924 u16 16),Z1833,Z1833⟩,⟨Z2647,(R Z7788 u94 94),Z2647,Z2647⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4927,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,Z5974,Z1168,Z1168⟩,⟨Z2051,(R (R Z7229 u24 24) u94 94),Z2051,Z2051⟩,Z2869⟩,⟨⟨Z406,Z5247,Z406,Z406⟩,⟨Z1420,(R Z6450 u24 24),Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z7406,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5529 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u127 Z1614 127),Z6800,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2513 113),(R Z7602 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3561⟩,⟨⟨Z986,(R (R Z5736 u62 62) u126 126),Z986,Z986⟩,⟨Z1875,Z6961,Z1875,Z1875⟩,Z2668,Z3831⟩⟩,⟨⟨⟨Z181,(R Z4970 u87 87),Z181,Z181⟩,⟨(R u90 Z1281 90),Z6058,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2067 8),(R Z7321 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2893⟩,⟨⟨(R u78 Z496 78),Z5281,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1447,Z6542,Z1447,Z1447⟩,⟨(R u107 Z2272 107),(R Z7431 u24 24),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3318⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z5555 u87 87),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u128 Z1670 128),Z6842,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2530 49),(R (R Z7652 u24 24) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩,⟨⟨Z1019,(R (R Z5766 u62 62) u126 126),Z1019,Z1019⟩,⟨(R u109 Z1918 109),Z6997,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2694 49),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27647 ok27647)
