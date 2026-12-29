import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s24818 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 200045) (lf 3589) (lf 3589)) (node (lf 5263725831013024772) (lf 17475986554910) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062723127) (lf 14311925768200) (lf 17062723127) (lf 17062723127)) (lf 26511909)) (node (node (lf 22720877189) (lf 17068649934900) (lf 22720877189) (lf 22720877189)) (node (lf 61699755) (lf 30109909036) (lf 61699755) (lf 61699755)) (node (lf 7614145052117128) (lf 6625951021549582) (lf 7614145052117128) (lf 7614145052117128)) (lf 122064)) (node (node (lf 6581131785) (lf 24196966416) (lf 6581131785) (lf 6581131785)) (node (lf 7932765715) (lf 38976) (lf 7932765715) (lf 7932765715)) (node (lf 6128138514200037396) (lf 16378094476330) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34291441343)) (node (node (lf 78361) (lf 34131213336) (lf 78361) (lf 78361)) (node (lf 14445097) (lf 14522669618212) (lf 14445097) (lf 14445097)) (node (lf 128735) (lf 8316453383075878) (lf 128735) (lf 128735)) (lf 203057))) (node (node (node (lf 99979) (lf 213919) (lf 99979) (lf 99979)) (node (lf 10351222039006754) (lf 7470929203451944) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 17480431529118) (lf 11014211902476) (lf 17480431529118) (lf 17480431529118)) (lf 16936995753126)) (node (node (lf 11279883) (lf 28496930880) (lf 11279883) (lf 11279883)) (node (lf 8200149517) (lf 47224884) (lf 8200149517) (lf 8200149517)) (node (lf 5984022775292528652) (lf 21513687060) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 33484564149)) (node (node (lf 28093784713) (lf 28491950096) (lf 28093784713) (lf 28093784713)) (node (lf 8527424074368146) (lf 28506630216) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 60951) (lf 16380510395452) (lf 60951) (lf 60951)) (lf 205711)) (node (node (lf 15482395) (lf 17066620905500) (lf 15482395) (lf 15482395)) (node (lf 31740441) (lf 15350794586154) (lf 31740441) (lf 31740441)) (node (lf 58833620) (lf 14317562913840) (lf 58833620) (lf 58833620)) (lf 200005))) (node (node (node (lf 43324037) (lf 26212335640) (lf 43324037) (lf 43324037)) (node (lf 6587436553) (lf 44073000) (lf 6587436553) (lf 6587436553)) (node (lf 13576213061) (lf 11288797267980) (lf 13576213061) (lf 13576213061)) (lf 65920747)) (node (node (lf 4830535840238408708) (lf 55617603) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31859235469) (lf 47743030) (lf 31859235469) (lf 31859235469)) (node (lf 107089) (lf 19891511316) (lf 107089) (lf 107089)) (lf 66974455)) (node (node (lf 11422413333) (lf 11565289984024) (lf 11422413333) (lf 11422413333)) (node (lf 30698005) (lf 8952252160589908) (lf 30698005) (lf 30698005)) (node (lf 23374409) (lf 12941289087012) (lf 23374409) (lf 23374409)) (lf 202005)) (node (node (lf 10069198377858070) (lf 30089975836) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33738290867) (lf 16795921606716) (lf 33738290867) (lf 33738290867)) (node (lf 15491736379552) (lf 8597929972496434) (lf 15491736379552) (lf 15491736379552)) (lf 213327))) (node (node (node (lf 43851399) (lf 26213908510) (lf 43851399) (lf 43851399)) (node (lf 22726396040) (lf 33330098216) (lf 22726396040) (lf 22726396040)) (node (lf 60657287) (lf 16236615327756) (lf 60657287) (lf 60657287)) (lf 66969323)) (node (node (lf 38084231) (lf 13763241588752) (lf 38084231) (lf 38084231)) (node (lf 25546017934) (lf 48797754) (lf 25546017934) (lf 25546017934)) (node (lf 54894225) (lf 11704364717092) (lf 54894225) (lf 54894225)) (lf 33484826840)) (node (node (lf 14592728181380) (lf 20421050392) (lf 14592728181380) (lf 14592728181380)) (node (lf 16792832795796) (lf 15352396292104) (lf 16792832795796) (lf 16792832795796)) (node (lf 65385161) (lf 8317002870458404) (lf 65385161) (lf 65385161)) (lf 198949)) (node (node (lf 21650550928) (lf 6556683935967262) (lf 21650550928) (lf 21650550928)) (node (lf 8740170269) (lf 5851894024521736) (lf 8740170269) (lf 8740170269)) (node (lf 118435) (lf 7331843934292030) (lf 118435) (lf 118435)) (lf 207763)))) (node (node (node (node (lf 4650039322884967428) (lf 205711) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30781297317) (lf 17063668127774) (lf 30781297317) (lf 30781297317)) (node (lf 17062196767) (lf 7330599735944200) (lf 17062196767) (lf 17062196767)) (lf 64342725)) (node (node (lf 27017945737) (lf 26220206134) (lf 27017945737) (lf 27017945737)) (node (lf 8200149547) (lf 24474840116) (lf 8200149547) (lf 8200149547)) (node (lf 14871377053832) (lf 6626913094231054) (lf 14871377053832) (lf 14871377053832)) (lf 65923827)) (node (node (lf 9575649051678728) (lf 7894100523119632) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5516420955041973266) (lf 54041664) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32939281045) (lf 25543343152) (lf 32939281045) (lf 32939281045)) (lf 17556546632894)) (node (node (lf 21649239701) (lf 41434140) (lf 21649239701) (lf 21649239701)) (node (lf 17067545) (lf 14523743364132) (lf 17067545) (lf 17067545)) (node (lf 128715) (lf 13491852304426) (lf 128715) (lf 128715)) (lf 205107))) (node (node (node (lf 68101) (lf 205185) (lf 68101) (lf 68101)) (node (lf 60641959) (lf 7471478959269928) (lf 60641959) (lf 60641959)) (node (lf 33343) (lf 6906326220285964) (lf 33343) (lf 33343)) (lf 6489412817325690920)) (node (node (lf 53287563) (lf 99904) (lf 53287563) (lf 53287563)) (node (lf 14645746213) (lf 28501387316) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853485732934) (lf 6625951826855956) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 33484548789)) (node (node (lf 14315164081288) (lf 34129116176) (lf 14315164081288) (lf 14315164081288)) (node (lf 13919781) (lf 17070110579788) (lf 13919781) (lf 13919781)) (node (lf 111303) (lf 11429457447972) (lf 111303) (lf 111303)) (lf 201993)) (node (node (lf 49100435) (lf 15417615608860) (lf 49100435) (lf 49100435)) (node (lf 8471737907) (lf 16246161070122) (lf 8471737907) (lf 8471737907)) (node (lf 48671) (lf 25260226608) (lf 48671) (lf 48671)) (lf 209221))) (node (node (node (lf 51714693) (lf 15419375140888) (lf 51714693) (lf 51714693)) (node (lf 14103629321) (lf 15415736571944) (lf 14103629321) (lf 14103629321)) (node (lf 5840189336935760900) (lf 8314800625960972) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 61707947)) (node (node (lf 19364385924) (lf 65073187) (lf 19364385924) (lf 19364385924)) (node (lf 16243074880652) (lf 17479207786550) (lf 16243074880652) (lf 16243074880652)) (node (lf 13040393801) (lf 6908388878345236) (lf 13040393801) (lf 13040393801)) (lf 64874167)) (node (node (lf 4974933053048890372) (lf 6415945641256984) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25414690469) (lf 33344778336) (lf 25414690469) (lf 25414690469)) (node (lf 31769177) (lf 16239836553252) (lf 31769177) (lf 31769177)) (lf 211229)) (node (node (lf 21650814607) (lf 17482429013020) (lf 21650814607) (lf 21650814607)) (node (lf 6697975103968410) (lf 6905775927597064) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 51779) (lf 7331431348993084) (lf 51779) (lf 51779)) (lf 211285))) (node (node (node (lf 5509489161) (lf 15419376713758) (lf 5509489161) (lf 5509489161)) (node (lf 44386440) (lf 12392611211308) (lf 44386440) (lf 44386440)) (node (lf 14114132549) (lf 7331287467587596) (lf 14114132549) (lf 14114132549)) (lf 62770895)) (node (node (lf 54338191) (lf 17474107488272) (lf 54338191) (lf 54338191)) (node (lf 31993711758) (lf 28502960186) (lf 31993711758) (lf 31993711758)) (node (lf 59089553) (lf 13491071125540) (lf 59089553) (lf 59089553)) (lf 33355323)) (node (node (lf 14430743) (lf 39878680) (lf 14430743) (lf 14430743)) (node (lf 16543283) (lf 14522663326732) (lf 16543283) (lf 16543283)) (node (lf 47643) (lf 16377276059684) (lf 47643) (lf 47643)) (lf 207141)) (node (node (lf 30107054224) (lf 12528171117598) (lf 30107054224) (lf 30107054224)) (node (lf 11122667829094444) (lf 7329637663262728) (lf 11122667829094444) (lf 11122667829094444)) (lf 124579) (lf 217441)))) (node (node (node (node (lf 83589) (lf 200053) (lf 83589) (lf 83589)) (node (lf 30783392389) (lf 27690310686) (lf 30783392389) (lf 30783392389)) (node (lf 34275686071) (lf 8316449356544008) (lf 34275686071) (lf 34275686071)) (lf 29151847)) (node (node (lf 7047339141565572) (lf 51211318) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6051088909) (lf 24179146804) (lf 6051088909) (lf 6051088909)) (node (lf 54367883) (lf 8316450161850382) (lf 54367883) (lf 54367883)) (lf 8813030826419378)) (node (node (lf 21647138445) (lf 17061789073424) (lf 21647138445) (lf 21647138445)) (node (lf 25146254995) (lf 55617600) (lf 25146254995) (lf 25146254995)) (node (lf 8599858840176788) (lf 31985818672) (lf 8599858840176788) (lf 8599858840176788)) (lf 33342017)) (node (node (lf 11015690987656) (lf 13766462820380) (lf 11015690987656) (lf 11015690987656)) (node (lf 17066537) (lf 14522670142502) (lf 17066537) (lf 17066537)) (node (lf 113245) (lf 6909079025907754) (lf 113245) (lf 113245)) (lf 210235))) (node (node (node (lf 5511685) (lf 13424763366416) (lf 5511685) (lf 5511685)) (node (lf 31052353159) (lf 8949360036965416) (lf 31052353159) (lf 31052353159)) (node (lf 17070641) (lf 12253578421260) (lf 17070641) (lf 17070641)) (lf 29153899)) (node (node (lf 7118946179815563) (lf 27700010060) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23264578189) (lf 34138553396) (lf 23264578189) (lf 23264578189)) (node (lf 28105870991) (lf 11289885689876) (lf 28105870991) (lf 28105870991)) (lf 8742593090398388)) (node (node (lf 40708755) (lf 13764315330584) (lf 40708755) (lf 40708755)) (node (lf 8201201173) (lf 65073228) (lf 8201201173) (lf 8201201173)) (node (lf 126675) (lf 11704335356964) (lf 126675) (lf 126675)) (lf 199949)) (node (node (lf 9996488740972556) (lf 26862452764) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5660817894048293914) (lf 28369254448) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114335) (lf 14319978842160) (lf 114335) (lf 114335)) (lf 216393))) (node (node (node (lf 6907426824589445) (lf 24470383644) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10766857) (lf 7895478133890088) (lf 10766857) (lf 10766857)) (node (lf 15694935983236) (lf 11701114131468) (lf 15694935983236) (lf 15694935983236)) (lf 12814616116631596)) (node (node (lf 23123270276) (lf 66668158) (lf 23123270276) (lf 23123270276)) (node (lf 62740135) (lf 33333768246) (lf 62740135) (lf 62740135)) (node (lf 10891858449) (lf 7331288541329428) (lf 10891858449) (lf 10891858449)) (lf 127609)) (node (node (lf 24333593221) (lf 24199063576) (lf 24333593221) (lf 24333593221)) (node (lf 32930883237) (lf 15343269451784) (lf 32930883237) (lf 32930883237)) (node (lf 31765017) (lf 6697284791723044) (lf 31765017) (lf 31765017)) (lf 218397)) (node (node (lf 7824008820896918) (lf 58769436) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8809174868251802) (lf 7328125834763272) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6381115388755739682) (lf 8387374836385852) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 221525))) (node (node (node (lf 4757210232804084740) (lf 51199006) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 10492233063875594) (lf 25009615916) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5912387943877872708) (lf 8597924872222732) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 122575)) (node (node (lf 54345359) (lf 6344751189086224) (lf 54345359) (lf 54345359)) (node (lf 10700453749739536) (lf 26863505472) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 42515) (lf 16377289169956) (lf 42515) (lf 42515)) (lf 65922747)) (node (node (lf 40185479) (lf 26883428376) (lf 40185479) (lf 40185479)) (node (lf 25683650215) (lf 16385202773004) (lf 25683650215) (lf 25683650215)) (node (lf 38427) (lf 12941557522470) (lf 38427) (lf 38427)) (lf 202023)) (node (node (lf 26147) (lf 25005945886) (lf 26147) (lf 26147)) (node (lf 49640620) (lf 6626087655197704) (lf 49640620) (lf 49640620)) (lf 30724709) (lf 204131)))) (node (node (node (node (lf 83591) (lf 203659) (lf 83591) (lf 83591)) (node (lf 8034428933981316) (lf 33327476766) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 50163359) (lf 14311932076040) (lf 50163359) (lf 50163359)) (lf 62770887)) (node (node (lf 7048439728771716) (lf 48842298) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14641550861) (lf 47218740) (lf 14641550861) (lf 14641550861)) (node (lf 10891859469) (lf 11703824700436) (lf 10891859469) (lf 10891859469)) (lf 6705586425683814452)) (node (node (lf 28093784719) (lf 17061789079568) (lf 28093784719) (lf 28093784719)) (node (lf 32664020627) (lf 66649152) (lf 32664020627) (lf 32664020627)) (node (lf 45591) (lf 13081975487548) (lf 45591) (lf 45591)) (lf 199555)) (node (node (lf 14864921996424) (lf 45111324) (lf 14864921996424) (lf 14864921996424)) (node (lf 31746585) (lf 14525087119402) (lf 31746585) (lf 31746585)) (node (lf 24422989) (lf 8386822664648746) (lf 24422989) (lf 24422989)) (lf 203069))) (node (node (node (lf 18098693) (lf 26212317208) (lf 18098693) (lf 18098693)) (node (lf 10767909) (lf 22568534056) (lf 10767909) (lf 10767909)) (node (lf 102083) (lf 16239308101644) (lf 102083) (lf 102083)) (lf 62773995)) (node (node (lf 10346570253) (lf 54101582) (lf 10346570253) (lf 10346570253)) (node (lf 31855040141) (lf 24447582262) (lf 31855040141) (lf 31855040141)) (node (lf 7825252091006094) (lf 6907839122527252) (lf 7825252091006094) (lf 7825252091006094)) (lf 31780407)) (node (node (lf 11415071251) (lf 6414433812757528) (lf 11415071251) (lf 11415071251)) (node (lf 16017941) (lf 33340059726) (lf 16017941) (lf 16017941)) (node (lf 102039) (lf 11704350037028) (lf 102039) (lf 102039)) (lf 213265)) (node (node (lf 5119330265992800268) (lf 33317486620) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25685227163) (lf 58511408) (lf 25685227163) (lf 25685227163)) (node (lf 30255981217) (lf 32779587632) (lf 30255981217) (lf 30255981217)) (lf 216397))) (node (node (node (lf 37556871) (lf 99868) (lf 37556871) (lf 37556871)) (node (lf 27550249) (lf 8740315387177000) (lf 27550249) (lf 27550249)) (node (lf 20746823) (lf 8315212942824460) (lf 20746823) (lf 20746823)) (lf 122479)) (node (node (lf 10611335695) (lf 20438855696) (lf 10611335695) (lf 10611335695)) (node (lf 50155151) (lf 17067426218042) (lf 50155151) (lf 50155151)) (node (lf 54894281) (lf 13488908961812) (lf 54894281) (lf 54894281)) (lf 62057)) (node (node (lf 12389946041476) (lf 24467500056) (lf 12389946041476) (lf 12389946041476)) (node (lf 32932981397) (lf 15347295998984) (lf 32932981397) (lf 32932981397)) (node (lf 56994457) (lf 7331290688813092) (lf 56994457) (lf 56994457)) (lf 215327)) (node (node (lf 21650813585) (lf 11566095290398) (lf 21650813585) (lf 21650813585)) (node (lf 8740173341) (lf 11703821554696) (lf 8740173341) (lf 8740173341)) (node (lf 117443) (lf 16243057807420) (lf 117443) (lf 117443)) (lf 221527))) (node (node (node (lf 20573393543) (lf 44123688) (lf 20573393543) (lf 20573393543)) (node (lf 45438603) (lf 45127724) (lf 45438603) (lf 45438603)) (node (lf 28104298181) (lf 16786373267468) (lf 28104298181) (lf 28104298181)) (lf 62773969)) (node (node (lf 6581132813) (lf 6415394811697168) (lf 6581132813) (lf 6581132813)) (node (lf 20899323727888) (lf 52465728) (lf 20899323727888) (lf 20899323727888)) (node (lf 108179) (lf 12942120613930) (lf 108179) (lf 108179)) (lf 33355375)) (node (node (lf 41758343) (lf 8740313239693336) (lf 41758343) (lf 41758343)) (node (lf 16929599868054) (lf 14522665423892) (lf 16929599868054) (lf 16929599868054)) (node (lf 113355) (lf 6697972254930982) (lf 113355) (lf 113355)) (lf 199979)) (node (node (lf 91811) (lf 14589757521950) (lf 91811) (lf 91811)) (node (lf 8740697655) (lf 6626362533106696) (lf 8740697655) (lf 8740697655)) (lf 28625477) (lf 202089))))) (node (node (node (node (node (lf 5637) (lf 203117) (lf 5637) (lf 5637)) (node (lf 5263726380768838660) (lf 8739489411272734) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17062723103) (lf 18280898568) (lf 17062723103) (lf 17062723103)) (lf 64346853)) (node (node (lf 22722974341) (lf 51210292) (lf 22722974341) (lf 22722974341)) (node (lf 8245948021818506) (lf 33331146796) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14320680929416) (lf 6626088460504078) (lf 14320680929416) (lf 14320680929416)) (lf 121040)) (node (node (lf 10876099081) (lf 24465402896) (lf 10876099081) (lf 10876099081)) (node (lf 5514450355327091730) (lf 14596199980096) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6128983214411523092) (lf 16790411339818) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17557085609182)) (node (node (lf 3361483273) (lf 11566088993820) (lf 3361483273) (lf 3361483273)) (node (lf 14445081) (lf 15347303339044) (lf 14445081) (lf 14445081)) (node (lf 108235) (lf 8386822127777830) (lf 108235) (lf 108235)) (lf 204081))) (node (node (node (lf 83603) (lf 210303) (lf 83603) (lf 83603)) (node (lf 10351220159693830) (lf 8737566608087080) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 17071677) (lf 6624438924614668) (lf 17071677) (lf 17071677)) (lf 16267907625)) (node (node (lf 37558923) (lf 28505319488) (lf 37558923) (lf 37558923)) (node (lf 14645748269) (lf 17478939351092) (lf 14645748269) (lf 14645748269)) (node (lf 5984585725245949964) (lf 16376749153300) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 32947153589)) (node (node (lf 11014615144584) (lf 30102568976) (lf 11014615144584) (lf 11014615144584)) (node (lf 8527424342803602) (lf 30117249096) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6165082517612825622) (lf 14319194513470) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 206083)) (node (node (lf 41760403) (lf 47212572) (lf 41760403) (lf 41760403)) (node (lf 10985779033040936) (lf 14527771484202) (lf 10985779033040936) (lf 10985779033040936)) (node (lf 49759) (lf 23918044208) (lf 49759) (lf 49759)) (lf 202053))) (node (node (node (lf 51712645) (lf 13770107686936) (lf 51712645) (lf 51712645)) (node (lf 14105727527) (lf 7895065817026600) (lf 14105727527) (lf 14105727527)) (node (lf 10353936901) (lf 6625950753114124) (lf 10353936901) (lf 10353936901)) (lf 62772939)) (node (node (lf 23257750155) (lf 55674452) (lf 23257750155) (lf 23257750155)) (node (lf 12942525941900) (lf 26891292726) (lf 12942525941900) (lf 12942525941900)) (node (lf 10892384841) (lf 16787446980628) (lf 10892384841) (lf 10892384841)) (lf 65400551)) (node (node (lf 11422415381) (lf 7892864646271000) (lf 11422415381) (lf 11422415381)) (node (lf 8201194005) (lf 33341632596) (lf 8201194005) (lf 8201194005)) (node (lf 31765077) (lf 13491046998052) (lf 31765077) (lf 31765077)) (lf 205077)) (node (node (lf 10069198377858062) (lf 38940) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25684698795) (lf 31733897320) (lf 25684698795) (lf 25684698795)) (node (lf 15491735330976) (lf 13492935493682) (lf 15491735330976) (lf 15491735330976)) (lf 215375))) (node (node (node (lf 52240007) (lf 13770109259806) (lf 52240007) (lf 52240007)) (node (lf 44387492) (lf 34135407656) (lf 44387492) (lf 44387492)) (node (lf 8106588688450694) (lf 16786373238796) (lf 8106588688450694) (lf 8106588688450694)) (lf 62772943)) (node (node (lf 27821153927) (lf 15412515321872) (lf 27821153927) (lf 27821153927)) (node (lf 31993713830) (lf 8739905486232634) (lf 31993713830) (lf 31993713830)) (node (lf 59089609) (lf 22053675044) (lf 59089609) (lf 59089609)) (lf 65400024)) (node (node (lf 77335) (lf 14176633782296) (lf 77335) (lf 77335)) (node (lf 16791892478100) (lf 29966258184) (lf 16791892478100) (lf 16791892478100)) (node (lf 56988313) (lf 8387371615160356) (lf 56988313) (lf 56988313)) (lf 199973)) (node (node (lf 30107057304) (lf 24200636446) (lf 30107057304) (lf 30107057304)) (node (lf 8740166173) (lf 5992631513925640) (lf 8740166173) (lf 8740166173)) (lf 124651) (lf 211297)))) (node (node (node (node (lf 69253) (lf 209263) (lf 69253) (lf 69253)) (node (lf 30783394469) (lf 41457694) (lf 30783394469) (lf 30783394469)) (node (lf 17062194719) (lf 6909074462504968) (lf 17062194719) (lf 17062194719)) (lf 64342693)) (node (node (lf 27022140041) (lf 14594749278262) (lf 27022140041) (lf 27022140041)) (node (lf 6588487181) (lf 12806001816628) (lf 6588487181) (lf 6588487181)) (node (lf 104011) (lf 6909075267811342) (lf 104011) (lf 104011)) (lf 64349875)) (node (node (lf 9575653213215756) (lf 8738525459543056) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 25146780339) (lf 17482429013056) (lf 25146780339) (lf 25146780339)) (node (lf 8600134121530564) (lf 26348652592) (lf 8600134121530564) (lf 8600134121530564)) (lf 8989227831901374)) (node (node (lf 20574972553) (lf 17475986537500) (lf 20574972553) (lf 20574972553)) (node (lf 31752759) (lf 14525085546532) (lf 31752759) (lf 31752759)) (node (lf 104091) (lf 22844301354) (lf 104091) (lf 104091)) (lf 198969))) (node (node (node (lf 3412485) (lf 13420736819216) (lf 3412485) (lf 3412485)) (node (lf 48057991) (lf 8738116363905064) (lf 48057991) (lf 48057991)) (node (lf 17071665) (lf 11291505739788) (lf 17071665) (lf 17071665)) (lf 12674634408824872)) (node (node (lf 44899979) (lf 26894702664) (lf 44899979) (lf 44899979)) (node (lf 14641547789) (lf 30112006196) (lf 14641547789) (lf 14641547789)) (node (lf 6020121941324106766) (lf 6696320571557908) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32943483573)) (node (node (lf 14315164080264) (lf 11565283686424) (lf 14315164080264) (lf 14315164080264)) (node (lf 13919765) (lf 54041676) (lf 13919765) (lf 13919765)) (node (lf 126681) (lf 6626091413294116) (lf 126681) (lf 126681)) (lf 206089)) (node (node (lf 49100427) (lf 47737884) (lf 49100427) (lf 49100427)) (node (lf 8471737899) (lf 16247771682858) (lf 8471737899) (lf 8471737899)) (node (lf 115423) (lf 16243057784880) (lf 115423) (lf 115423)) (lf 211273))) (node (node (node (lf 43330181) (lf 51195928) (lf 43330181) (lf 43330181)) (node (lf 12866085) (lf 17065010305064) (lf 12866085) (lf 12866085)) (node (lf 28641168005) (lf 8385169370662924) (lf 28641168005) (lf 28641168005)) (lf 8812479994762410)) (node (node (lf 11839114384516) (lf 65095288) (lf 11839114384516) (lf 11839114384516)) (node (lf 16243074877580) (lf 27696602166) (lf 16243074877580) (lf 16243074877580)) (node (lf 10892382737) (lf 7330601346556948) (lf 10892382737) (lf 10892382737)) (lf 66973415)) (node (node (lf 24333593235) (lf 12389923711000) (lf 24333593235) (lf 24333593235)) (node (lf 25414690453) (lf 8953903038656608) (lf 25414690453) (lf 25414690453)) (node (lf 25473561) (lf 16377276031012) (lf 25473561) (lf 25473561)) (lf 212253)) (node (node (lf 21650812559) (lf 17070915889180) (lf 21650812559) (lf 21650812559)) (node (lf 8809175004832938) (lf 7327988395808776) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 51747) (lf 7331843665856572) (lf 51747) (lf 51747)) (lf 212309))) (node (node (node (lf 9804456457) (lf 17063668106782) (lf 9804456457) (lf 9804456457)) (node (lf 87595) (lf 24204306476) (lf 87595) (lf 87595)) (node (lf 10890807817) (lf 12938079401996) (lf 10890807817) (lf 10890807817)) (lf 122599)) (node (node (lf 41754251) (lf 8736601314180112) (lf 41754251) (lf 41754251)) (node (lf 6588486161) (lf 30113579066) (lf 6588486161) (lf 6588486161)) (node (lf 15421268398224) (lf 14315704852516) (lf 15421268398224) (lf 15421268398224)) (lf 66975475)) (node (node (lf 14433815) (lf 17475181248536) (lf 14433815) (lf 14433815)) (node (lf 14444071) (lf 29967278092) (lf 14444071) (lf 14444071)) (node (lf 42571) (lf 16789594492964) (lf 42571) (lf 42571)) (lf 208165)) (node (node (lf 18979) (lf 24469072926) (lf 18979) (lf 18979)) (node (lf 11122667827517468) (lf 11288275077128) (lf 11122667827517468) (lf 11122667827517468)) (lf 8530729332999330) (lf 220075)))) (node (node (node (node (lf 99973) (lf 202101) (lf 99973) (lf 99973)) (node (lf 6345029317903492) (lf 8951007962242078) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 50165407) (lf 8386818101245960) (lf 50165407) (lf 50165407)) (lf 27577895)) (node (node (lf 7048438653193348) (lf 17480967322678) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14641550885) (lf 14592710311988) (lf 14641550885) (lf 14641550885)) (node (lf 61707915) (lf 8386818906552334) (lf 61707915) (lf 61707915)) (lf 125557)) (node (node (lf 28089589389) (lf 37781520) (lf 28089589389) (lf 28089589389)) (node (lf 32664021683) (lf 58769472) (lf 32664021683) (lf 32664021683)) (node (lf 8600133718083732) (lf 32791128112) (lf 8600133718083732) (lf 8600133718083732)) (lf 31769153)) (node (node (lf 7610840062175368) (lf 44060700) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17066521) (lf 28364529706) (lf 17066521) (lf 17066521)) (node (lf 25475669) (lf 7331291494119466) (lf 25475669) (lf 25475669)) (lf 219451))) (node (node (node (lf 9705989) (lf 26210238480) (lf 9705989) (lf 9705989)) (node (lf 8104935117636742) (lf 7894103744345128) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 33329) (lf 12940773193740) (lf 33329) (lf 33329)) (lf 28628523)) (node (node (lf 72205) (lf 83532) (lf 72205) (lf 72205)) (node (lf 31855040165) (lf 25012237366) (lf 31855040165) (lf 31855040165)) (node (lf 32132931215) (lf 8596276678510612) (lf 32132931215) (lf 32132931215)) (lf 16868812368052)) (node (node (lf 47000211) (lf 14588952197144) (lf 47000211) (lf 47000211)) (node (lf 7126927893) (lf 17488066179148) (lf 7126927893) (lf 7126927893)) (node (lf 108183) (lf 6626366291203108) (lf 108183) (lf 108183)) (lf 206093)) (node (node (lf 9998687764228108) (lf 19955740) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5660817894048289818) (lf 29979867184) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 115297) (lf 16244131530800) (lf 115297) (lf 115297)) (lf 211277))) (node (node (node (lf 3936775) (lf 26220194844) (lf 3936775) (lf 3936775)) (node (lf 27546149) (lf 8739903070313512) (lf 27546149) (lf 27546149)) (node (lf 8036632260609156) (lf 6626363069977612) (lf 8036632260609156) (lf 8036632260609156)) (lf 62248621)) (node (node (lf 73231) (lf 66684542) (lf 73231) (lf 73231)) (node (lf 50157199) (lf 34139077686) (lf 50157199) (lf 50157199)) (node (lf 13040392721) (lf 12939153143828) (lf 13040392721) (lf 13040392721)) (lf 31779433)) (node (node (lf 28628560517) (lf 12527362665496) (lf 28628560517) (lf 28628560517)) (node (lf 32930883221) (lf 14519709476872) (lf 32930883221) (lf 32930883221)) (node (lf 59093717) (lf 7330603494040612) (lf 59093717) (lf 59093717)) (lf 220445)) (node (node (lf 7824008820896910) (lf 65073180) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 96829) (lf 6624850704607240) (lf 96829) (lf 96829)) (node (lf 118501) (lf 14318911397948) (lf 118501) (lf 118501)) (lf 210263))) (node (node (node (lf 4758337232222555140) (lf 17476666063902) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5372024290913567754) (lf 45121580) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5911824443228325896) (lf 7331424906542092) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 66969323)) (node (node (lf 7258857692533894) (lf 11564216242192) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20899323729960) (lf 14183076237376) (lf 20899323729960) (lf 20899323729960)) (node (lf 109267) (lf 12941583743014) (lf 109267) (lf 109267)) (lf 65918651)) (node (node (lf 48050839) (lf 17062862821400) (lf 48050839) (lf 48050839)) (node (lf 13081309170838) (lf 14522663851022) (lf 13081309170838) (lf 13081309170838)) (node (lf 6237280849675981850) (lf 14315952300070) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 207143)) (node (node (lf 84643) (lf 8949633572697118) (lf 84643) (lf 84643)) (node (lf 25416001708) (lf 7329775102217224) (lf 25416001708) (lf 25416001708)) (lf 27576901) (lf 207203)))) (node (node (node (node (lf 99975) (lf 215971) (lf 99975) (lf 99975)) (node (lf 8034429470852228) (lf 8953894180286494) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 66944695) (lf 8317823746088968) (lf 66944695) (lf 66944695)) (lf 62770855)) (node (node (lf 71179) (lf 51213370) (lf 71179) (lf 71179)) (node (lf 8200149541) (lf 26890768436) (lf 8200149541) (lf 8200149541)) (node (lf 10891856397) (lf 21513658388) (lf 10891856397) (lf 10891856397)) (lf 13096641922902068)) (node (node (lf 21647137417) (lf 37787664) (lf 21647137417) (lf 21647137417)) (node (lf 6556824359486610) (lf 17069305272392) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 42567) (lf 13494292351036) (lf 42567) (lf 42567)) (lf 199939)) (node (node (lf 14864921995400) (lf 12531118139420) (lf 14864921995400) (lf 14864921995400)) (node (lf 17060377) (lf 15349720840234) (lf 17060377) (lf 17060377)) (node (lf 24422941) (lf 7331841249937450) (lf 24422941) (lf 24422941)) (lf 209815))) (node (node (node (lf 18106885) (lf 13421544225816) (lf 18106885) (lf 18106885)) (node (lf 5513169417) (lf 14178781265960) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 16376747056140) (lf 104131) (lf 104131)) (lf 65919723)) (node (node (lf 10346576397) (lf 17070935568468) (lf 10346576397) (lf 10346576397)) (node (lf 25412586125) (lf 14592978747446) (lf 25412586125) (lf 25412586125)) (node (lf 8389164252632206) (lf 12251944214548) (lf 8389164252632206) (lf 8389164252632206)) (lf 33353319)) (node (node (lf 11416119827) (lf 10878095211544) (lf 11416119827) (lf 11416119827)) (node (lf 30702133) (lf 8953900622737486) (lf 30702133) (lf 30702133)) (node (lf 126615) (lf 8315216164049956) (lf 126615) (lf 126615)) (lf 216337)) (node (node (lf 9998691925764108) (lf 32796) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 33738816187) (lf 16795918985266) (lf 33738816187) (lf 33738816187)) (node (lf 15491736383696) (lf 6697973865543730) (lf 15491736383696) (lf 15491736383696)) (lf 218445))) (node (node (node (lf 39654023) (lf 12528863702046) (lf 39654023) (lf 39654023)) (node (lf 14105727497) (lf 28498241576) (lf 14105727497) (lf 14105727497)) (node (lf 54366919) (lf 12938067861516) (lf 54366919) (lf 54366919)) (lf 17074804303)) (node (node (lf 9505142734590982) (lf 11564209944592) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62750375) (lf 48791610) (lf 62750375) (lf 62750375)) (node (lf 28105872017) (lf 8387369467676692) (lf 28105872017) (lf 28105872017)) (lf 33484826840)) (node (node (lf 14588969297028) (lf 7894101596861464) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930876053) (lf 29966229512) (lf 32930876053) (lf 32930876053)) (node (lf 59093705) (lf 12941300627492) (lf 59093705) (lf 59093705)) (lf 217375)) (node (node (lf 30241275545) (lf 22590017566) (lf 30241275545) (lf 30241275545)) (node (lf 8202775069) (lf 21510512648) (lf 8202775069) (lf 8202775069)) (node (lf 117411) (lf 16380497285180) (lf 117411) (lf 117411)) (lf 210267))) (node (node (node (lf 22720877191) (lf 51204136) (lf 22720877191) (lf 22720877191)) (node (lf 61692587) (lf 27693980716) (lf 61692587) (lf 61692587)) (node (lf 28104297097) (lf 6624851509913614) (lf 28104297097) (lf 28104297097)) (lf 122092)) (node (node (lf 6581132809) (lf 11839097296912) (lf 6581132809) (lf 6581132809)) (node (lf 10700453749739536) (lf 27669338176) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 109141) (lf 13491876431914) (lf 109141) (lf 109141)) (lf 33353279)) (node (node (lf 48053911) (lf 28494047256) (lf 48053911) (lf 48053911)) (node (lf 16930540702870) (lf 14526155098132) (lf 16930540702870) (lf 16930540702870)) (node (lf 128733) (lf 6909078489036838) (lf 128733) (lf 128733)) (lf 203051)) (node (node (lf 84517) (lf 15414394388510) (lf 84517) (lf 84517)) (node (lf 8740697631) (lf 7330049980126216) (lf 8740697631) (lf 8740697631)) (lf 28625445) (lf 207209))))) (node (node (node (node (node (lf 5639) (lf 207213) (lf 5639) (lf 5639)) (node (lf 24338846373) (lf 26885001246) (lf 24338846373) (lf 24338846373)) (node (lf 8471211551) (lf 16236078456840) (lf 8471211551) (lf 8471211551)) (lf 62245573)) (node (node (lf 27017941637) (lf 13425310200886) (lf 27017941637) (lf 27017941637)) (node (lf 88621) (lf 34136456236) (lf 88621) (lf 88621)) (node (lf 14870436743304) (lf 6626363338413070) (lf 14870436743304) (lf 14870436743304)) (lf 30729779)) (node (node (lf 10884489741) (lf 8949356815739920) (lf 10884489741) (lf 10884489741)) (node (lf 5516420955310679586) (lf 15420836846656) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 29718055573) (lf 23932724272) (lf 29718055573) (lf 29718055573)) (lf 17557085600958)) (node (node (lf 6564361) (lf 14589757504540) (lf 6564361) (lf 6564361)) (node (lf 31747637) (lf 28362956836) (lf 31747637) (lf 31747637)) (node (lf 128723) (lf 8597928361883686) (lf 128723) (lf 128723)) (lf 197939))) (node (node (node (lf 99987) (lf 211867) (lf 99987) (lf 99987)) (node (lf 48059047) (lf 23129511976) (lf 48059047) (lf 48059047)) (node (lf 17071677) (lf 11015017211916) (lf 17071677) (lf 17071677)) (lf 12674634408839208)) (node (node (lf 40704651) (lf 30115938368) (lf 40704651) (lf 40704651)) (node (lf 14642600461) (lf 27696077876) (lf 14642600461) (lf 14642600461)) (node (lf 5984586550283113484) (lf 11289871009812) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 33484557013)) (node (node (lf 14313150027912) (lf 33323806736) (lf 14313150027912) (lf 14313150027912)) (node (lf 92725) (lf 33338486856) (lf 92725) (lf 92725)) (node (lf 111315) (lf 14319999819844) (lf 111315) (lf 111315)) (lf 207763)) (node (node (lf 41760395) (lf 17478939338780) (lf 41760395) (lf 41760395)) (node (lf 10985779032510488) (lf 28364558378) (lf 10985779032510488) (lf 10985779032510488)) (node (lf 48719) (lf 13494268229680) (lf 48719) (lf 48719)) (lf 204101))) (node (node (node (lf 39131781) (lf 26212341784) (lf 39131781) (lf 39131781)) (node (lf 10767881) (lf 8739490753450024) (lf 10767881) (lf 10767881)) (node (lf 5840188786643076100) (lf 7329638200133644) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 62772907)) (node (node (lf 23257750149) (lf 58803808) (lf 23257750149) (lf 23257750149)) (node (lf 16243074880676) (lf 8950598866604086) (lf 16243074880676) (lf 16243074880676)) (node (lf 13040393805) (lf 6626913899537428) (lf 13040393805) (lf 13040393805)) (lf 65400503)) (node (node (lf 4973805503337735172) (lf 22588444696) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15719492133) (lf 8953901428043860) (lf 15719492133) (lf 15719492133)) (node (lf 23374361) (lf 14315683864612) (lf 23374361) (lf 23374361)) (lf 213273)) (node (node (lf 10069198377856014) (lf 34124371996) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25145726619) (lf 11013942417416) (lf 25145726619) (lf 25145726619)) (node (lf 52837) (lf 8387373494208562) (lf 52837) (lf 52837)) (lf 216399))) (node (node (node (lf 52252295) (lf 26213914654) (lf 52252295) (lf 52252295)) (node (lf 22726396040) (lf 6415948325611564) (lf 22726396040) (lf 22726396040)) (node (lf 102985) (lf 6697968765270028) (lf 102985) (lf 102985)) (lf 122603)) (node (node (lf 41755279) (lf 17061789054992) (lf 41755279) (lf 41755279)) (node (lf 31988468878) (lf 27697650746) (lf 31988468878) (lf 31988468878)) (node (lf 30253879953) (lf 12254120535076) (lf 30253879953) (lf 30253879953)) (lf 65399000)) (node (node (lf 6565395) (lf 14588952215576) (lf 6565395) (lf 6565395)) (node (lf 16792832788628) (lf 15343538936844) (lf 16792832788628) (lf 16792832788628)) (node (lf 65385113) (lf 8317827504185380) (lf 65385113) (lf 65385113)) (lf 202021)) (node (node (lf 30107057296) (lf 6556821374921758) (lf 30107057296) (lf 30107057296)) (node (lf 8201198109) (lf 11288260397064) (lf 8201198109) (lf 8201198109)) (lf 120515) (lf 213345)))) (node (node (node (node (lf 71301) (lf 218023) (lf 71301) (lf 71301)) (node (lf 24338844293) (lf 17475986561054) (lf 24338844293) (lf 24338844293)) (node (lf 50165431) (lf 7331286930716680) (lf 50165431) (lf 50165431)) (lf 60132005)) (node (node (lf 27022144137) (lf 15417633194038) (lf 27022144137) (lf 27022144137)) (node (lf 14642600491) (lf 25011713076) (lf 14642600491) (lf 14642600491)) (node (lf 20748875) (lf 7331287736023054) (lf 20748875) (lf 20748875)) (lf 64874163)) (node (node (lf 9575653213214728) (lf 13763241607184) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 24609384083) (lf 15421642156096) (lf 24609384083) (lf 24609384083)) (node (lf 7755433910044820) (lf 41996336) (lf 7755433910044820) (lf 7755433910044820)) (lf 33354337)) (node (node (lf 21649238665) (lf 12392068042780) (lf 21649238665) (lf 21649238665)) (node (lf 14438937) (lf 15349719267364) (lf 14438937) (lf 14438937)) (node (lf 128667) (lf 16240641859626) (lf 128667) (lf 128667)) (lf 205113))) (node (node (node (lf 9703941) (lf 26210220048) (lf 9703941) (lf 9703941)) (node (lf 60649127) (lf 24203257896) (lf 60649127) (lf 60649127)) (node (lf 17070641) (lf 11703822603276) (lf 17070641) (lf 17070641)) (lf 12674634408300584)) (node (node (lf 53288587) (lf 14183106911304) (lf 53288587) (lf 53288587)) (node (lf 14645746189) (lf 8952247865622580) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853485732878) (lf 6907426805663764) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 17075377129652)) (node (node (lf 13380115) (lf 12389920552984) (lf 13380115) (lf 13380115)) (node (lf 30698035) (lf 55617612) (lf 30698035) (lf 30698035)) (node (lf 111255) (lf 7329778860313636) (lf 111255) (lf 111255)) (lf 208137)) (node (node (lf 12803069781130) (lf 17479207775260) (lf 12803069781130) (lf 12803069781130)) (node (lf 8202774059) (lf 16383600024618) (lf 8202774059) (lf 8202774059)) (node (lf 114383) (lf 16380497262640) (lf 114383) (lf 114383)) (lf 213321))) (node (node (node (lf 51718789) (lf 26213891100) (lf 51718789) (lf 51718789)) (node (lf 6587435529) (lf 44079144) (lf 6587435529) (lf 6587435529)) (node (lf 15696547384002) (lf 8596275604768780) (lf 15696547384002) (lf 15696547384002)) (lf 121453)) (node (node (lf 23123270282) (lf 65073219) (lf 23123270282) (lf 23123270282)) (node (lf 50157223) (lf 28501911606) (lf 50157223) (lf 50157223)) (node (lf 13040393745) (lf 8597238751192084) (lf 13040393745) (lf 13040393745)) (lf 66973367)) (node (node (lf 28628560531) (lf 7049264343574552) (lf 28628560531) (lf 28628560531)) (node (lf 32932981427) (lf 34150087776) (lf 32932981427) (lf 32932981427)) (node (lf 31765065) (lf 16789594464292) (lf 31765065) (lf 31765065)) (lf 215325)) (node (node (lf 25677872783) (lf 55617564) (lf 25677872783) (lf 25677872783)) (node (lf 8809175004828826) (lf 11014210853896) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 54887) (lf 13494277670972) (lf 54887) (lf 54887)) (lf 214357))) (node (node (node (lf 9808650761) (lf 17063668123166) (lf 9808650761) (lf 9808650761)) (node (lf 10488934528992266) (lf 12530050165804) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 14112033289) (lf 8316449893414924) (lf 14112033289) (lf 14112033289)) (lf 66969295)) (node (node (lf 54337163) (lf 21244165136) (lf 54337163) (lf 54337163)) (node (lf 8737020433) (lf 33334816826) (lf 8737020433) (lf 8737020433)) (node (lf 43603) (lf 22053703716) (lf 43603) (lf 43603)) (lf 66975467)) (node (node (lf 40185491) (lf 7895063669542936) (lf 40185491) (lf 40185491)) (node (lf 16543271) (lf 13075512851468) (lf 16543271) (lf 16543271)) (node (lf 42523) (lf 11704603792422) (lf 42523) (lf 42523)) (lf 197927)) (node (node (lf 20003) (lf 8949358694788126) (lf 20003) (lf 20003)) (node (lf 25416264365) (lf 8314800089090056) (lf 25416264365) (lf 25416264365)) (lf 117349) (lf 221537)))) (node (node (node (node (lf 71303) (lf 205173) (lf 71303) (lf 71303)) (node (lf 8034429471640226) (lf 28495620126) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 66944699) (lf 7331424369671176) (lf 66944699) (lf 66944699)) (lf 29150791)) (node (node (lf 7048439726935172) (lf 26221248570) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8199099917) (lf 15417347178548) (lf 8199099917) (lf 8199099917)) (node (lf 16108059722890) (lf 8599299530203150) (lf 16108059722890) (lf 16108059722890)) (lf 16271059509)) (node (node (lf 21647138441) (lf 17474107506704) (lf 21647138441) (lf 21647138441)) (node (lf 25146779283) (lf 65073216) (lf 25146779283) (lf 25146779283)) (node (lf 45651) (lf 12943194355762) (lf 45651) (lf 45651)) (lf 51571114048)) (node (node (lf 14864921996436) (lf 17477328719900) (lf 14864921996436) (lf 14864921996436)) (node (lf 31752757) (lf 29975142442) (lf 31752757) (lf 31752757)) (node (lf 25475661) (lf 12942105933866) (lf 25475661) (lf 25475661)) (lf 198973))) (node (node (node (lf 18094597) (lf 42803216) (lf 18094597) (lf 18094597)) (node (lf 86569) (lf 25008567336) (lf 86569) (lf 86569)) (node (lf 35395) (lf 13490529011724) (lf 35395) (lf 35395)) (lf 29152811)) (node (node (lf 6047408653) (lf 99916) (lf 6047408653) (lf 6047408653)) (node (lf 25412589197) (lf 8949636793922614) (lf 25412589197) (lf 25412589197)) (node (lf 32132402831) (lf 6626089265810452) (lf 32132402831) (lf 32132402831)) (lf 17075373451444)) (node (node (lf 7400970914441363) (lf 39860248) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717393957) (lf 66649164) (lf 15717393957) (lf 15717393957)) (node (lf 126687) (lf 6907841270010916) (lf 126687) (lf 126687)) (lf 206095)) (node (node (lf 9998691925767188) (lf 27669331996) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25685227187) (lf 28371355696) (lf 25685227187) (lf 25685227187)) (node (lf 12391577405141072) (lf 16245742149680) (lf 12391577405141072) (lf 12391577405141072)) (lf 212301))) (node (node (node (lf 10228231) (lf 51150876) (lf 10228231) (lf 10228231)) (node (lf 14103628297) (lf 27692932136) (lf 14103628297) (lf 14103628297)) (node (lf 15696546595972) (lf 6907838048785420) (lf 15696546595972) (lf 15696546595972)) (lf 62245549)) (node (node (lf 10607664651) (lf 10464704606224) (lf 10607664651) (lf 10607664651)) (node (lf 62750379) (lf 24984453178) (lf 62750379) (lf 62750379)) (node (lf 13040390673) (lf 8386819711858708) (lf 13040390673) (lf 13040390673)) (lf 62069)) (node (node (lf 28635902613) (lf 7893826718952472) (lf 28635902613) (lf 28635902613)) (node (lf 25414683285) (lf 15346490689544) (lf 25414683285) (lf 25414683285)) (node (lf 56994505) (lf 8597240898675748) (lf 56994505) (lf 56994505)) (lf 210207)) (node (node (lf 7824008820894862) (lf 66649116) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8740173365) (lf 7328538151626760) (lf 8740173365) (lf 8740173365)) (node (lf 120549) (lf 8317830725410876) (lf 120549) (lf 120549)) (lf 214359))) (node (node (node (lf 4758337233298133510) (lf 12392071981096) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 10492234942923786) (lf 26888671276) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5912387943877872648) (lf 7331837223405580) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 62770895)) (node (node (lf 74257) (lf 22586347536) (lf 74257) (lf 74257)) (node (lf 20897309151248) (lf 15420031537216) (lf 20897309151248) (lf 20897309151248)) (node (lf 108227) (lf 22858981418) (lf 108227) (lf 108227)) (lf 17488499299514)) (node (node (lf 41758355) (lf 39884824) (lf 41758355) (lf 41758355)) (node (lf 16930540709030) (lf 29967802382) (lf 16930540709030) (lf 16930540709030)) (node (lf 114397) (lf 22307430438) (lf 114397) (lf 114397)) (lf 208167)) (node (node (lf 85667) (lf 21226356766) (lf 85667) (lf 85667)) (node (lf 49637548) (lf 11425714031624) (lf 49637548) (lf 49637548)) (lf 27576869) (lf 199017)))) (node (node (node (node (lf 75403) (lf 199555) (lf 75403) (lf 75403)) (node (lf 85543) (lf 34132786206) (lf 85543) (lf 85543)) (node (lf 34275683999) (lf 8388192490790920) (lf 34275683999) (lf 34275683999)) (lf 64868007)) (node (node (lf 3938827) (lf 26894700608) (lf 3938827) (lf 3938827)) (node (lf 6588484109) (lf 14592710318132) (lf 6588484109) (lf 6588484109)) (node (lf 14649952781) (lf 12253580518420) (lf 14649952781) (lf 14649952781)) (lf 13096848483985460)) (node (node (lf 28089588361) (lf 8739899849088016) (lf 28089588361) (lf 28089588361)) (node (lf 8527424343074466) (lf 52467784) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 42519) (lf 25274929212) (lf 42519) (lf 42519)) (lf 201607)) (node (node (lf 8141339) (lf 24175994908) (lf 8141339) (lf 8141339)) (node (lf 31752745) (lf 14525355555882) (lf 31752745) (lf 31752745)) (node (lf 24418845) (lf 12943168136240) (lf 24418845) (lf 24418845)) (lf 222127))) (node (node (node (lf 37032581) (lf 13424765463576) (lf 37032581) (lf 37032581)) (node (lf 14103629349) (lf 14591099699240) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 16789063919628) (lf 100933) (lf 100933)) (lf 62248651)) (node (node (lf 4829408839209325572) (lf 55617571) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31859235493) (lf 15417615614006) (lf 31859235493) (lf 31859235493)) (node (lf 8389164252630158) (lf 12939141603348) (lf 8389164252630158) (lf 8389164252630158)) (lf 33353271)) (node (node (lf 7121154581) (lf 21246262296) (lf 7121154581) (lf 7121154581)) (node (lf 13912597) (lf 34145369166) (lf 13912597) (lf 13912597)) (node (lf 8670640303869078) (lf 8385584908751908) (lf 8670640303869078) (lf 8670640303869078)) (lf 220433)) (node (node (lf 81439) (lf 34124365852) (lf 81439) (lf 81439)) (node (lf 25416263339) (lf 28369276988) (lf 25416263339) (lf 25416263339)) (node (lf 7931769028452512) (lf 12943179675698) (lf 7931769028452512) (lf 7931769028452512)) (lf 221517))) (node (node (node (lf 43848327) (lf 13424767036446) (lf 43848327) (lf 43848327)) (node (lf 27546121) (lf 30108860456) (lf 27546121) (lf 27546121)) (node (lf 60658375) (lf 13487825772556) (lf 60658375) (lf 60658375)) (lf 17074802255)) (node (node (lf 21378702987) (lf 12388846811152) (lf 21378702987) (lf 21378702987)) (node (lf 62738063) (lf 26892341306) (lf 62738063) (lf 62738063)) (node (lf 59089615) (lf 8598475701782548) (lf 59089615) (lf 59089615)) (lf 65400052)) (node (node (lf 14592728181394) (lf 25004373016) (lf 14592728181394) (lf 14592728181394)) (node (lf 12943601780884) (lf 13074975980552) (lf 12943601780884) (lf 12943601780884)) (node (lf 65389273) (lf 8316453114640420) (lf 65389273) (lf 65389273)) (lf 218399)) (node (node (lf 30241275537) (lf 8948396622106654) (lf 30241275537) (lf 30241275537)) (node (lf 8202770973) (lf 12940772145160) (lf 8202770973) (lf 8202770973)) (node (lf 120551) (lf 16792815718460) (lf 120551) (lf 120551)) (lf 212315))) (node (node (node (lf 22722974343) (lf 45172268) (lf 22722974343) (lf 22722974343)) (node (lf 25144153739) (lf 8740315924047916) (lf 25144153739) (lf 25144153739)) (node (lf 29178038921) (lf 21512085518) (lf 29178038921) (lf 29178038921)) (lf 62511312)) (node (node (lf 10876100105) (lf 23123220496) (lf 10876100105) (lf 10876100105)) (node (lf 91699) (lf 30089975872) (lf 91699) (lf 91699)) (node (lf 15725791765) (lf 22859010090) (lf 15725791765) (lf 15725791765)) (lf 33349183)) (node (node (lf 48049799) (lf 30104666136) (lf 48049799) (lf 48049799)) (node (lf 8668436843023510) (lf 28364587050) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 113307) (lf 7331290957248550) (lf 113307) (lf 113307)) (lf 198961)) (node (node (lf 5262036981152760836) (lf 17063668121630) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17062723131) (lf 12937530990600) (lf 17062723131) (lf 17062723131)) (lf 30722629) (lf 209257))))) (node (node (node (node (node (lf 34315) (lf 197999) (lf 34315) (lf 34315)) (node (lf 23264053893) (lf 8950595645378590) (lf 23264053893) (lf 23264053893)) (node (lf 17062196791) (lf 6626912288924680) (lf 17062196791) (lf 17062196791)) (lf 62245541)) (node (node (lf 22722978441) (lf 13770115551286) (lf 22722978441) (lf 22722978441)) (node (lf 6588487205) (lf 8738255413472308) (lf 6588487205) (lf 6588487205)) (node (lf 14871377054856) (lf 12938336296974) (lf 14871377054856) (lf 14871377054856)) (lf 64875251)) (node (node (lf 10884489737) (lf 12801166832656) (lf 10884489737) (lf 10884489737)) (node (lf 5516420680164066322) (lf 17070110579776) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32941386389) (lf 25274906672) (lf 32941386389) (lf 32941386389)) (lf 17557083503806)) (node (node (lf 9857674860046344) (lf 15414394371100) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17067561) (lf 29973569572) (lf 17067561) (lf 17067561)) (node (lf 108187) (lf 12942094393386) (lf 108187) (lf 108187)) (lf 202035))) (node (node (node (lf 6836920372497540) (lf 219519) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 44387975) (lf 7260372725164072) (lf 44387975) (lf 44387975)) (node (lf 17071665) (lf 6624851241478156) (lf 17071665) (lf 17071665)) (lf 12673603213496360)) (node (node (lf 44898955) (lf 83520) (lf 44898955) (lf 44898955)) (node (lf 8199096845) (lf 8740316997789748) (lf 8199096845) (lf 8199096845)) (node (lf 5984586550283110412) (lf 6274108103346196) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 33484556981)) (node (node (lf 14315164081292) (lf 8953892301238288) (lf 14315164081292) (lf 14315164081292)) (node (lf 16017971) (lf 34143796296) (lf 16017971) (lf 16017971)) (node (lf 114393) (lf 16795511613520) (lf 114393) (lf 114393)) (lf 209815)) (node (node (lf 49102491) (lf 24444431388) (lf 49102491) (lf 49102491)) (node (lf 95803) (lf 29975171114) (lf 95803) (lf 95803)) (node (lf 65119) (lf 14318905096240) (lf 65119) (lf 65119)) (lf 206149))) (node (node (node (lf 43326085) (lf 14594741413912) (lf 43326085) (lf 43326085)) (node (lf 27546151) (lf 26887622696) (lf 27546151) (lf 27546151)) (node (lf 5840189336398889988) (lf 11288811948044) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 65918635)) (node (node (lf 11839114384516) (lf 58820192) (lf 11839114384516) (lf 11839114384516)) (node (lf 16241060825228) (lf 47749174) (lf 16241060825228) (lf 16241060825228)) (node (lf 10892384785) (lf 6697282644239380) (lf 10892384785) (lf 10892384785)) (lf 66973427)) (node (node (lf 4974933052512019460) (lf 23125317656) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15719492117) (lf 34146942036) (lf 15719492117) (lf 15719492117)) (node (lf 25473609) (lf 22038994980) (lf 25473609) (lf 25473609)) (lf 214297)) (node (node (lf 5155429569463331854) (lf 54041628) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33737762475) (lf 6624300948789256) (lf 33737762475) (lf 33737762475)) (node (lf 54885) (lf 6909218880781372) (lf 54885) (lf 54885)) (lf 221519))) (node (node (node (lf 70153) (lf 14594742986782) (lf 70153) (lf 70153)) (node (lf 44387464) (lf 12392608065580) (lf 44387464) (lf 44387464)) (node (lf 9816541705) (lf 6909074999375884) (lf 9816541705) (lf 9816541705)) (lf 66969319)) (node (node (lf 27824824975) (lf 37763088) (lf 27824824975) (lf 27824824975)) (node (lf 31993713806) (lf 8951011720338490) (lf 31993713806) (lf 31993713806)) (node (lf 54891153) (lf 12941315307556) (lf 54891153) (lf 54891153)) (lf 128635)) (node (node (lf 8139287) (lf 17062862815256) (lf 8139287) (lf 8139287)) (node (lf 93751) (lf 21511579148) (lf 93751) (lf 93751)) (node (lf 47691) (lf 16239836581924) (lf 47691) (lf 47691)) (lf 204069)) (node (node (lf 15414813339792) (lf 12528167971870) (lf 15414813339792) (lf 15414813339792)) (node (lf 5694805928496355356) (lf 6625950216243208) (lf 5694805928496355356) (lf 5694805928496355356)) (lf 124611) (lf 215393)))) (node (node (node (node (lf 75397) (lf 199029) (lf 75397) (lf 75397)) (node (lf 30783396517) (lf 8739901728136222) (lf 30783396517) (lf 30783396517)) (node (lf 25684700831) (lf 12937542531080) (lf 25684700831) (lf 25684700831)) (lf 118375)) (node (node (lf 5921439234722948) (lf 15419383005238) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8199099941) (lf 13768073445428) (lf 8199099941) (lf 8199099941)) (node (lf 61710027) (lf 12938347837454) (lf 61710027) (lf 61710027)) (lf 65922739)) (node (node (lf 19499129481) (lf 19347308560) (lf 19499129481) (lf 19499129481)) (node (lf 32662973107) (lf 17070915889216) (lf 32662973107) (lf 32662973107)) (node (lf 8600134121530516) (lf 31717382192) (lf 8600134121530516) (lf 8600134121530516)) (lf 33354305)) (node (node (lf 29167530645) (lf 22565376028) (lf 29167530645) (lf 29167530645)) (node (lf 31747609) (lf 16795915315236) (lf 31747609) (lf 31747609)) (node (lf 8811378329097370) (lf 16378081337386) (lf 8811378329097370) (lf 8811378329097370)) (lf 208185))) (node (node (node (lf 18092549) (lf 13421542128656) (lf 18092549) (lf 18092549)) (node (lf 60640903) (lf 24471694376) (lf 60640903) (lf 60640903)) (node (lf 33341) (lf 21511561228) (lf 33341) (lf 33341)) (lf 120427)) (node (node (lf 53302923) (lf 52528712) (lf 53302923) (lf 53302923)) (node (lf 25412589221) (lf 33333243956) (lf 25412589221) (lf 25412589221)) (node (lf 6020685853485730830) (lf 7329639273875476) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 17075377121460)) (node (node (lf 39660179) (lf 20417886232) (lf 39660179) (lf 39660179)) (node (lf 8201201189) (lf 58769484) (lf 8201201189) (lf 8201201189)) (node (lf 108231) (lf 11429472128036) (lf 108231) (lf 108231)) (lf 198925)) (node (node (lf 8194894349) (lf 48788508) (lf 8194894349) (lf 8194894349)) (node (lf 8471209515) (lf 16795916888106) (lf 8471209515) (lf 8471209515)) (node (lf 130783) (lf 16792815695920) (lf 130783) (lf 130783)) (lf 214345))) (node (node (node (lf 51726981) (lf 24176781340) (lf 51726981) (lf 51726981)) (node (lf 14105727525) (lf 17477328738344) (lf 14105727525) (lf 14105727525)) (node (lf 14595424355460) (lf 6626088192068620) (lf 14595424355460) (lf 14595424355460)) (lf 25028547102764)) (node (node (lf 23122482308) (lf 65111672) (lf 23122482308) (lf 23122482308)) (node (lf 44912271) (lf 30112530486) (lf 44912271) (lf 44912271)) (node (lf 13040392777) (lf 6697969839011860) (lf 13040392777) (lf 13040392777)) (lf 64868023)) (node (node (lf 28635900563) (lf 8738114216421400) (lf 28635900563) (lf 28635900563)) (node (lf 24340417173) (lf 34156379256) (lf 24340417173) (lf 24340417173)) (node (lf 23368217) (lf 6626916047021092) (lf 23368217) (lf 23368217)) (lf 217373)) (node (node (lf 7821947101064334) (lf 17483234322460) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8809037429298330) (lf 6624438387743752) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 58987) (lf 8317006091683900) (lf 58987) (lf 58987)) (lf 217429))) (node (node (node (lf 9808654857) (lf 42810398) (lf 9808654857) (lf 9808654857)) (node (lf 10492234943190562) (lf 24472742956) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 14114132489) (lf 8386818638116876) (lf 14114132489) (lf 14114132489)) (lf 130799)) (node (node (lf 41754247) (lf 8947707548285968) (lf 41754247) (lf 41754247)) (node (lf 8737018385) (lf 34140126266) (lf 8737018385) (lf 8737018385)) (node (lf 58963) (lf 16239850215460) (lf 58963) (lf 58963)) (lf 66975419)) (node (node (lf 41759383) (lf 8739488605966360) (lf 41759383) (lf 41759383)) (node (lf 8470160935) (lf 15350786721804) (lf 8470160935) (lf 8470160935)) (node (lf 63051) (lf 6626366559638566) (lf 63051) (lf 63051)) (lf 200999)) (node (node (lf 22051) (lf 8738527338591262) (lf 22051) (lf 22051)) (node (lf 49640628) (lf 11425699351560) (lf 49640628) (lf 49640628)) (lf 28627557) (lf 197987)))) (node (node (node (node (lf 75399) (lf 209269) (lf 75399) (lf 75399)) (node (lf 8033879178167428) (lf 30106239006) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 34275686047) (lf 7331836686534664) (lf 34275686047) (lf 34275686047)) (lf 29150759)) (node (node (lf 7048439728771718) (lf 26221254714) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14645746219) (lf 17066620911668) (lf 14645746219) (lf 14645746219)) (node (lf 10891859525) (lf 11291507836948) (lf 10891859525) (lf 10891859525)) (lf 13096848487663668)) (node (node (lf 28089589385) (lf 26881331216) (lf 28089589385) (lf 28089589385)) (node (lf 32664022707) (lf 17488066179136) (lf 32664022707) (lf 32664022707)) (node (lf 45639) (lf 14317583900722) (lf 45639) (lf 45639)) (lf 197891)) (node (node (lf 14863981684872) (lf 12530044393500) (lf 14863981684872) (lf 14863981684872)) (node (lf 13914649) (lf 14523744937002) (lf 13914649) (lf 13914649)) (node (lf 25475613) (lf 8316453919946794) (lf 25475613) (lf 25475613)) (lf 199997))) (node (node (node (lf 9710085) (lf 51191824) (lf 9710085) (lf 9710085)) (node (lf 6587436581) (lf 13766462832680) (lf 6587436581) (lf 6587436581)) (node (lf 101059) (lf 21511589900) (lf 101059) (lf 101059)) (lf 28087851)) (node (node (lf 10342375949) (lf 34142485580) (lf 10342375949) (lf 10342375949)) (node (lf 31859235499) (lf 13768341880886) (lf 31859235499) (lf 31859235499)) (node (lf 8389164252632262) (lf 6626364143719444) (lf 8389164252632262) (lf 8389164252632262)) (lf 33354359)) (node (node (lf 76309) (lf 17475181230104) (lf 76309) (lf 76309)) (node (lf 16017957) (lf 28508203086) (lf 16017957) (lf 16017957)) (node (lf 126663) (lf 7330053738222628) (lf 126663) (lf 126663)) (lf 211217)) (node (node (lf 9998691925767180) (lf 28476211228) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 25685227179) (lf 29981968432) (lf 25685227179) (lf 25685227179)) (node (lf 30257029793) (lf 31703748656) (lf 30257029793) (lf 30257029793)) (lf 215373))) (node (node (node (lf 10231303) (lf 83484) (lf 10231303) (lf 10231303)) (node (lf 12866057) (lf 7895890450753576) (lf 12866057) (lf 12866057)) (node (lf 101959) (lf 11701128811532) (lf 101959) (lf 101959)) (lf 31871060140)) (node (node (lf 10607664647) (lf 8736188997316624) (lf 10607664647) (lf 10607664647)) (node (lf 62740111) (lf 14181197185082) (lf 62740111) (lf 62740111)) (node (lf 30253883081) (lf 8597925945964564) (lf 30253883081) (lf 30253883081)) (lf 31779433)) (node (node (lf 28635900549) (lf 8738251655375896) (lf 28635900549) (lf 28635900549)) (node (lf 32932981413) (lf 14522662278152) (lf 32932981413) (lf 32932981413)) (node (lf 65385173) (lf 6909078220601380) (lf 65385173) (lf 65385173)) (lf 213279)) (node (node (lf 7824008685366414) (lf 6415121812836382) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740173357) (lf 11291504691208) (lf 8740173357) (lf 8740173357)) (node (lf 124645) (lf 8599305704218684) (lf 124645) (lf 124645)) (lf 217431))) (node (node (node (lf 4758337233298133508) (lf 26216529960) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 49109675) (lf 17065547175980) (lf 49109675) (lf 49109675)) (node (lf 5912387943877871624) (lf 14312468946956) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 66969295)) (node (node (lf 2285640201) (lf 6345026066995216) (lf 2285640201) (lf 2285640201)) (node (lf 20899323729936) (lf 17069305270336) (lf 20899323729936) (lf 20899323729936)) (node (lf 124627) (lf 12254925841450) (lf 124627) (lf 124627)) (lf 130687)) (node (node (lf 48049811) (lf 27688737816) (lf 48049811) (lf 48049811)) (node (lf 16930540709014) (lf 29967831054) (lf 16930540709014) (lf 16930540709014)) (node (lf 113363) (lf 6626916315456550) (lf 113363) (lf 113363)) (lf 197931)) (node (node (lf 87715) (lf 14177439088670) (lf 87715) (lf 87715)) (node (lf 97855) (lf 11700577260552) (lf 97855) (lf 97855)) (lf 30726757) (lf 201065)))) (node (node (node (node (lf 83595) (lf 201607) (lf 83595) (lf 83595)) (node (lf 10347921624810502) (lf 11842315376680) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 66944671) (lf 8599298724896776) (lf 66944671) (lf 66944671)) (lf 60657319)) (node (node (lf 11278859) (lf 51157056) (lf 11278859) (lf 11278859)) (node (lf 14642600485) (lf 17066620917812) (lf 14642600485) (lf 14642600485)) (node (lf 5984586550283113540) (lf 12940775290900) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 33484564181)) (node (node (lf 28093784717) (lf 27686640656) (lf 28093784717) (lf 28093784717)) (node (lf 8527149196461202) (lf 8739907365280840) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 36375) (lf 16243071440956) (lf 36375) (lf 36375)) (lf 203659)) (node (node (lf 15481371) (lf 14180391872540) (lf 15481371) (lf 15481371)) (node (lf 31752729) (lf 14526160865322) (lf 31752729) (lf 31752729)) (node (lf 59095765) (lf 13492926047280) (lf 59095765) (lf 59095765)) (lf 198981))) (node (node (node (lf 39129733) (lf 21917368344) (lf 39129733) (lf 39129733)) (node (lf 12866087) (lf 15415736565800) (lf 12866087) (lf 12866087)) (node (lf 11428729413) (lf 5992632050796556) (lf 11428729413) (lf 11428729413)) (lf 62248619)) (node (node (lf 4830535838627795972) (lf 55658068) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31855037069) (lf 17066889347126) (lf 31855037069) (lf 31855037069)) (node (lf 8389164117101710) (lf 13488899514388) (lf 8389164117101710) (lf 8389164117101710)) (lf 65400563)) (node (node (lf 11416121877) (lf 6344752262828056) (lf 11416121877) (lf 11416121877)) (node (lf 30698021) (lf 30120394836) (lf 30698021) (lf 30698021)) (node (lf 25473621) (lf 12254091698212) (lf 25473621) (lf 25473621)) (lf 198933)) (node (node (lf 10069194215795726) (lf 52465692) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25416263323) (lf 29979889724) (lf 25416263323) (lf 25416263323)) (node (lf 15491736383648) (lf 8386823738390578) (lf 15491736383648) (lf 15491736383648)) (lf 210255))) (node (node (node (lf 52236935) (lf 21918941214) (lf 52236935) (lf 52236935)) (node (lf 22726658697) (lf 8952246255009832) (lf 22726658697) (lf 22726658697)) (node (lf 60661447) (lf 18817769484) (lf 60661447) (lf 60661447)) (lf 25168269071462)) (node (node (lf 38084235) (lf 12801165244432) (lf 38084235) (lf 38084235)) (node (lf 62750351) (lf 17067426224186) (lf 62750351) (lf 62750351)) (node (lf 30253883025) (lf 8599300335509524) (lf 30253883025) (lf 30253883025)) (lf 33484826840)) (node (node (lf 14592727393412) (lf 13764315349016) (lf 14592727393412) (lf 14592727393412)) (node (lf 16792832795812) (lf 14527762571272) (lf 16792832795812) (lf 16792832795812)) (node (lf 59093657) (lf 8597928093448228) (lf 59093657) (lf 59093657)) (lf 220447)) (node (node (lf 30241272465) (lf 23126890526) (lf 30241272465) (lf 30241272465)) (node (lf 8740170285) (lf 21510541320) (lf 8740170285) (lf 8740170285)) (node (lf 124647) (lf 8390123615475772) (lf 124647) (lf 124647)) (lf 221531))) (node (node (node (lf 20573393541) (lf 51206188) (lf 20573393541) (lf 20573393541)) (node (lf 31590275755) (lf 28499290156) (lf 31590275755) (lf 31590275755)) (node (lf 14871377054916) (lf 12940773718030) (lf 14871377054916) (lf 14871377054916)) (lf 62511312)) (node (node (lf 10884489743) (lf 12388853114896) (lf 10884489743) (lf 10884489743)) (node (lf 7933291059) (lf 33317492800) (lf 7933291059) (lf 7933291059)) (node (lf 6128983214411523140) (lf 16240655521834) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 6885977045520137278)) (node (node (lf 6414433838244998) (lf 33325903896) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17067573) (lf 25274918460) (lf 17067573) (lf 17067573)) (node (lf 114379) (lf 12941569062950) (lf 114379) (lf 114379)) (lf 201009)) (node (node (lf 5263726381306497570) (lf 41451550) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8740695583) (lf 13074970468360) (lf 8740695583) (lf 8740695583)) (lf 30722597) (lf 199021))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71f856615e98125fd875a6064c6319284620f98e4a10c80965ea808e5e5805230c850a401982e21a82fa2fe868e606855e15e97f660d8c6204f893a1389c963974e4b30c8c1660f8e4a5e5857673b4e4b30c850a1188c0e39297f660d8c622f6864a401982e0be96c304f893a47dcca23d1cffe38c8eee1384c33118864a60083e610a8426303808e60d9cd23d144630be84e61d3864a0f9846230c98125b0983e1a091f55b0c3e671a51f75ea809609984362eb8641402c3e671744635b098120be84e61d3864a0f9846260d857a606867219d97aa60f826671f446340297f614296c2604846260685765e5813e31982fa47d56c30be850a40284e65fd875a60685765e5813e15e98365fd8c6647ddcc2138500b157981a11896c26044463118826647d44630be84e61d3864a0f984611e2d03a3b642fb19283e60f783e25fd98124029c6e104855e606867219d97aa60f826671f8d1613e84fe1e1878e1e282f971bc3e260483de5fd864a0f99c6e5ea809609984362eb8c161909cf260f500b0f797f619283e64028e4a303856610a500b0f898120f797f60f9850a7338425392c1823d18e4a60f44e719298020f984e6402850a10a8426303808e60d9cd31529795402c64a13983e64028c0e10a843215e809660691f719c97a9402c4e6060983e3d18e4a5fd98362fb9bde3ff8e323bb9cc5401c3e60278c1a10c4f47060983e19283e610980961a097a9318c18260f983619298020f98c62319983a5fd8e4a71e842660b808e5e585ae399c93a47d4e4b1579ced060d83619283e6305842a10c8052023809e025979660b97aa0608c66734418360d8bf224e886a32890064028e3e3928f4639988920a1818204f9cd373497f5139c4e6604864e195865a5b08c3260697aa60f97f6142840e15d857a731979660d8eee3198e323ff9cf63288bde60c4ee338f8ee130cc64a0f9865619697aa30c983d73dc93a739cc8660b56c319283e61938656196981a5ea983e1578c330258c1610d496b21c80c625a8c3223144e719298020f984e65ea809609996c210d8bae3038c16190983660f9ce673d9c73146854671c97f573dc46a1798efa38c8eee73a97f673cc77a73bc6766065ceb31984dd739c4e65ea83e619280965b084362eb8c1660f8266190980219d981a1da884e60a5ce33bb8e323be85e5737cc7631e8b1d5b0d6c25fd9cc63bb8e323be9ce2142846a6009ce6606876a7375ce7142846a72e9801731c50a7319801738c4e65ea826619283e671f983e19d87de6065cdf72d98295b0c4e65ea826619283e6157981a5b0846371f84615b0c55e60684121e1878e1e284fa13f96c23458461736c5e6735ceda40e8ef95b0d81a19282fa118c67660f42fb0f99bce09980965af96c20be88762c78a0e0af42fb2f5804e1188bd60138d9e0be86f5139c4e65fd9c6e734c55e19c981971bc3e61929c6d733c08e5e5801a60083e6150854a6069836727c77a7275ccb3458d5972ec86217944e71399cb9731dcbe1379796319857e60d44e71428672606857615e979660d813e31984e6730ceee38c8efa11a980221985e572ec6721a0981a72e983d72fc13e14584d972ec46a19298020f98c1610d801e0239c7e5e5876a04f851660a84da3bb8e323be9cb721385e572cd03e3bc5caf1d5875e6048692606460709686053c4ce423c45cab0d7813e14a87ce1368f177258f291d1c7463c2903a3c55c630f986927185ca721b809e30688a1728c9f627e982e229c86e0278c1a2295c9f31f8505726caae2885c9740e8eed724cc263125c8f7129c8b3b68e323fa8c49721cfc23995c8340c8f4571fcd161905c7b0f9809e306842d71dd0323b25c731de981971bc6721958682606981260f877a71acc1634586420078435397ce5e3cf81820a18891719cc0e33e5c631da9c5f18d863a0078bae10d5c5b1ab983260f8be2715cc2231251f75e597a209281f247d5c532cf8aa62de5c4f24e95fd712c3de02b8445711ce6e710d04a3aa5c3f2918eb240d8fa970ec0aa30984452dccb562dc8e062c4896d3d8d01a3d85c372d589e62a98a7970ccb562ae8b7d5dbcb5a6fd576b5db976a29e5c2f1e79c2b3798de22f55c276f683ae244c34a01349072448a522414c8721b8a1230488a9320cc863208b1d708cac60cb5c1f2b18331706cfca316d0423e54c573168b8a3155c170d28161704cb362808366703cf9a40d8e99702cb2e0d98b6a701ce964108fc9700c91a2505bff248897d6fccab62d589ae6fc8af22dd5bfb13b85cd6fdc8b625e5bf322d8b5626b89716fbcdde3835beb5f7848e6015be72b283316f8ceba3f5904d1e5c33e1ed87610cdcc922c743230cd8a5a0c847931e58b1a1e45bdf3198c9d6f6c2ea0d183ad6f5cb520ce92ad55fc34e0e8550f29b8a5604689094abc7fe6f4529f4a7950e55f870654b529f4b392ae1bf929d543c7261c4950d6f4c2d60e0415305281522c75bcf099863d6f2c3d61005bc70228191) (ReplayFast.packedGroup 6 0x2e3828a60c82fa11a98021798f0238f8db23fc8c49003c28a3ca98320038c2260e8b965fd83de0be846a60085b616e982a5e8884e0509ce2138475b16d9829060cdba2958dc9003c75a60681821a4800e60441830a28f2a6008f2e60a884e2e597f60f782fa11a818211294ca1b49812402874e3cf47d72e597f60f781821aa86ae5ea983e0968d0a1f58c513cbcf2a1d6981a3cb98120f9800e16c85b638e808e7198435003d8322e597f60f782fa1aa86ae5ea983e3428be23148e323bb8fde138800e2e84c530a2983236b8be211a81823fa901e3148d322329ca13cbc6e2718475b0a298320be846a600885a3cb875a1a8983e2f88dae1798c4a409cf023ffd0323fc475b2e597f6604875a0a298022168b965fd83de0be846a3cfdce213743570d583520134f2f600885a0be81825334f2b13382893c5c3de3b68eee1118f0f00284e1398d03e3984e8360e85be5e84e673bd8ee27124e2f38b8011397c1f21784e3b5e582fa06098025e8824a07c91ed2e5c28a13385a234047472e780ae60a8b96111460b0f6844211186de02b982a16997a10bed8020be8c0e60d8546606851a5fd8baa14283e6152979605385061db982a71c98121d38c1660f98320a2846a0608dae182884e1b487452e5cc2e16a98390bec50a0be981a600854660d85122e54b9f0f686da110843e30b80ae60e85ae5e8460b0f88d0a2e78609318c08e0674b9f1b486d660a859a5f942fb14298020be850a2e7979632797aa02383e610d86ae60f8c621ab983e1a49812342828a11a818232b8c7260e98322f88dae34c9c5a408903e3fb4d3721a8bfa27e8891327c3e602586aa10d4b9f14298021458b971f397f51f5ce323c2860d1b0c50a32b428b60083e60a2850a1b0842e0239796145854a5fd87ce60d46c30a2850a6008c0e0bed836152851a5e597f6023814e067428f40e8f090a2c28e606828a60f98022168c9e5e58d060be8b8e2e58bfa60b9c7a40185665fd813e1388eee38c8f2a1f597aa1a786c11f5d79660681820d787d50becd063038c9e5e598020a3981a216828a60f81820f986c238e82fa10c85661a797f65ea83de04f835e1f58f2a3cc8e3238f8eee40984e22e78c6234d4e3b3279796600828e606885a0a2983e060809e025982e5ea835e27e87d63cc8e3e4098daa34e46c33418c0e0a3828a0f9981238e82fa10a80961b04e3b0f88d06600828e606885a060856638e97f5392c0ca29e4e433d2901240a4e3b1d69cc63c587d1327c08e0be857e3414c6327d89fa60b8c3321b88a9118cc9e17984e640042fb0f9842e3038d050a3c28a60f98025af82fa1aa97aa0a3857671e982e60c89fa12c8dae5109c9a511428f0be869260486aa5ea828a60f81825e580621189c7a60b886a2fe89fa18188920a3893a60d8bef30387cf31f8cad0a3d7961189c7a60b828a60f8bfa0be86aa5ea806221a89fa06086926048606224825a34298025fd87ce38c8e7e3be901e0a3829234c816e1d0873e17847cf04f82fa1aa97aa1a49812096828a60f8d0a0f881826008eee3c29cbe138860e72b8c6a1b5982a60e85b65f946070968d0a0f88f3e3d28e323908f0a3a1902a181860d118c2fa1aa97aa0188692604825a0a2983e34283e2060855e15e841a10797f660d8c6604f8bee1388eee3bd8e3238f8e7e3ff901e3c3860e118893a60b886e22a89f6181cd321c7828d118cca260d42fb0a2983e060900660b8bfa0be8c0e60d86065e5893a534855e11897f5181c3e60238576109446331983de5b042fb0a2983e401982e2fe886a0f9842a10c855e15d857a01480965fd979660d97aa0f7813e319893a27e84e22248eee40e8f3d0a2c3e630582fa0a2981a1ab855e10a428b0be846215985625e58c320a284ee318428b06098021ad86a25ea98120d7806221683e209687ce3ca8f2e3cc8e3238e8e3e3c28efe3a08606179871a0a24c635e59836060900660b893a5454c330be846215897961599836305818260083e61d38c32401843260b801e24e9c7e604875260a85a65e8824a07c91fd30cd79660086a2604885a1d4982a169859a5e8824a5f981f211f91e5139d03e3bf44630be8c1606098020f99c7a10a842e1ad86a2006805202397aa60497960d7885a118979660b98020f9874e1d4850660a8c7e1698e6660d44630f8825a1f38f2a3cc8e3238f8f0a3a086060a2871a50f42fb305818260083e65fd83de0be842a10b86b61a886ae02397aa604981a5e5885a1d69ca90bed7f60f798020be84e660684627318eee38c8efa21685e612c9831139d7f60be983631983de1ab8576401979660b813e24e8bf247d44635fd8c160f987a61d68592604808e1a884310bed7f630583e615e981a0be874e1d698121a89c7e00784310bec57e5e5857a60697f60f7818260084621ad82f9118c57e5e5857a60697f60f78c1606098020f9843202582fb5ea886272a41830f9864a0be84e61d3846230c850a39284320078c6260f8182)) (q (ReplayFast.packedGroup 6 0x2e7d0363e64b973e590423a24b933e590423ab4b8f28187d73e690363a683691f4c2e60ca47873f58eb91d7d0423a547530ce9bd61d1c36a1b7ceaa4128e911a6c2de55f46972d59c5119acd82184cd52182caae36f46030d283a1100c07610044e730f8c3a29e443f37782fb3668e09032c3ea30f80c9003c4e6604800e5f483d6600843e0be850a143853e14e97f660d979631f814e18097aa01b8666096874618284063b0903a3c286123428c5260f460b600800e5f482fa14f983614397f61428c7e2f68cad180c08a06744f713d8bd50bec2fa600860a60a800e5f484962138e3e1a542fb13982fa604456b053818d10fd80200397d21259802139981215a979600397d214e869a600860a60a84e6604875e5fd843e16797a215a979607c800e5f4853a3b1903e3bf85e915ac60a60a84e6604875e5fd8752606874e15a87e110fc60a60a84e6604875e5fd83ee1d3980200397d20f597e61b7846e10f97a216b983a30b84423b6903a3b086025e588aa60d8bf614f8669180c00e5f4853a1e1443f600800e5f497e611b84e6604860a60a86de1d4981a1d797f61d383d606980ae174843e3228eda3b7903a40f8ec238d87d21a586021f59796019813a1008b9200447d70fb814e15a85051f4c3ee00397d214e8b9605397951e1c4e6604800e5f4865211c8695182c60a1d1c00e1f597d1182c4e6604800e5f483d618297e616685b616c98025fd983a5e8850e3728ef640c8eca1a6466b139981200397d21a5866a60f86665ea83d6100805201d9ce5182c4e6604800e5f48746194860a5fd800e5f486962e38ec25e8903a16f8f1660e474718297f600397d21439801182c4e6604800e5f483ee16a980260e8c2e1828eda40e8ec21d1853a14d853e5e5981a60d876e22a4747139981200397d21a6c6521a5c00e5f483d60fe83fe014807601b8bfe60b97aa321983d139c00e5f483d660084961a6902e1e186963b0903a3b684e65f987d260a8b9e5fd85a61d197a12e7c7d260a84e65f9869a40b87861a58ec240e800e5f498021258f162e38e811f4c4e65f9869a40b87861a58ec240e8eee3b6800e5f4980212583d61b68b9e110843e5fd8b9a3c344e7139982a1a6902e1e186963b0903a3bb800e5f483d616685b616c8ef25fd4787600800e5f4853638e9819139d802213869a40b800e5f484960fc83d61e197f616797a21f4979622a98362fd853e17984e60ff47d31a6902e00397d260084961f448ab31f814e15c85051e1d802213869a40b800e5f4849614387851f4c53a07c8696178c4e6178478738f8695139c4e63b1469b00397d2600874e1e1982a213869a5fd877a606866e14d88aa3b290323cc87d11a6d8021e1982a213800e5f48496143869a6068e3e22a469b1e1982a600800e5f4850e213874e12583d61a686963b08ec640e903e3bb8efe72f9cea178979660d81ea16081991a6d80200397d214384960f5864a19e867e5ea983e38c869a1008ec240e8eee72f9cea137979660d8c5e1608c533018cad1a6c00e47d97d11a5c8aa606800e5f4980212586961a648ab00397d2600849619b88a91e1c74e00397d260084960f587861da97f6606850e19b88aa3b0903a3bb8c5260e8c6a1374c5300397d26008496606866e5fd850e22a8ec240e83d616d8c525f941a336c8c49066c19a00681a150fc2b60c0874947fcaca0cb51f7300828a60b469b00397d20f583fe0fe8bfe38c983d1a5c00e5f483d61a6869660f97aa2ff806e1014d1b3468a7947bca760cb502f00397d219e867e5ea983e3d3c3f240b4f1731a8f153bcd83a5e88dcb31a902922ac00e5f483d622a4b8f02b83d62e384462e28b9a0ff8f4e40a4b8f0f58eda3b7903a40f8ec23bc83fe2e3902922ac3fe37283fa2fd983e22a98352dcca522958b7140bc2661a99c7d40ac1421384f1730b8f15402cb3e2874ff32b08dc13d3dc963b04f3f3f08f4d3cbc78a3b04f2b099808a0ac4e4f21a89fa2234e3f3b184e61794e3b0fc800e5f4850a14e850e14f97965fd98360539c9d38cc00e5f4805201d806e60b97aa28482660af48ab301800e5f4805201d806e60b97aa21b8a1222a4dcb0f58bfe1a283fd05ec13a07c8179314ceee3b684de1368b9a00284452e5c00e5f4850a14385065fd47d712598011d6c09a28482bd1d5cca62f542fb00386525f440cb03284650a2c09a321400f600828a11a82fa2e597f60f7800e1d6981a21687d660a87567389cc51f5d8020a2875a606885a00398322e597f60be846a1f5979615f98363198bde11847d7600828a1d6981a2168b965fd82fa11a813e7388f2a2e597f60f782fa1388c6a16d98391d6c28a0038f2a2e597f60f782fa11a980215e857660d9796319813e1388eee38c8efa17985ea21381f260a85b25e8400f3ca8b965fd83e60038c6631a983660e8c0e1d6843602385ba38e475b3ca8b965fd800e31a983a2e68c52606869260487d61b4875936ece4e40b4c53600885a0038b9a) (ReplayFast.packedGroup 6 0x22c8955756c0862275d573018dc1754c1460675d4f2ae8b75752c2ce0ce837d24fc87e734893e751cf723e75d430ba804d74fcb1625f5d3b3b58fc23124d6b30488a1357cd6a2eb8d5d74dcaba2e145e31789bc974ccae22555d2f2fa9bc974ac2ea09a5d173e98f913eec83217440130048fb9740cab62dd4b972e5830d174c44a1745cbf11286f570ecb3e2a98b75709c09e3068435254c91a2545c132cb9d21702c6161b95bdf29b8dc55afc09a22854d33548181414c44a1b9504b22d88fd410cb3e2df503f04a903b01f808628650373018c0a36d8a6e23f50332d29d1540acab274050232b29cf12e3cb362e347472d487453d6cb363d646071968605406cb6270950172769c112d1cb4670248ef2a088ed404cb5a5af500f2d194d1100cc0210050030f690293f5c49270e43df0f79cbd0e1cb520e1460f0f8860d111c3da11144430f68441138c3de13844db0f784d9137c3de13744eb0f784e9222c86a222488f21a888d224c86a22443ff0f583fd255cb4a2554a072768a0527fc9da27f438f2d4838d0dfcb520df438b2d4838937fcb4e37f495f2d2895d254cb4a254495b2d28959101c3d610143fb0f583f93a8cfd63a84e5340c8e513fed03e4084f4340f8f413b1d03e3b14fe740f90013dcd01a3dc4e774068e753ead0363ea4faf4108fad3dad0423da4fb74128fb53c8d04a3c84f373cd90153f0cf363fe4f533cd8f5139acfc239a4e573f08e553f8d0124144f1b4048f193a1d0123a14fbf40e8fbd38bd03a38b4fdf40e900d2e8cfe22e84fbf3f78ba13eecfe62e84ae73ef8ae53edcfb62b94faf3ee8ae5291cfae2914fb33ec8a453eacfaa2914f4731983de3d19bdd749c2d60e0cb520e05d232a58b6b2d18b694abcb524ab5d1f2b297a16fdc9b26fd46032d8860134dc07234d4dcb0f78dc971fc3f271f5bef2d79bed6ffcb5a6ff44370f9843510cc3e610c489b21b8899348c9ee348426b27c826910ac3e610a442f0f9842d109c3e610944670fa84652e0cb562e04b7f2d58b7d2decb562de4b772d58b75289c9e62894a1b2798a19288c9e6288492b21d8929227c86e22748a321b88a125ccb5a25c4b872d58b85231c87223145070fb850525dcb5a25d496f2d6896d25ecb5a25e497f2d6897d385cb5e3854e072d78e05383cb5e38346430fc8641191c3f2191463f0fc863d18dc3f218d463b0fc86396f3c3f26f35be70b99be50eacb620ea439f2d8839d55fcb6255f43a32d883a10e9cb620e94e0b2d78e09384cb5e384583f207983d511cd8e51148ab0fb88a96f6cb626f648ef26888ed746cf9606043af2d883ad745c37e2b88955744c07a0475d0f2cf97d1742d78e62784926355d073608131740c32a0cc829a03f4ecb2d88ec973fc81e0bd86ed3ddcfd63dd5cfb34981812ffc8b270088e62ff8f6973dc2e60cb5cf33608dc55e5c2de5e55cef0ed832973ac3b6321469b2d583b61a658370aa9835718cb520b383813d7cb3609f902d3ced0363d74a03276827e40b9c0e2804ea73ce8ea56fdcce26fd57ab20f9c615e8cd8a371480f374880e5e84c472d583ba5ea48ef31180da21f88ed0becb6220e82f9739cf7e3d55bf72d881e26fd5cd32768a01733c16e0db5cc72d58b7e2dd9cc327483c172bc0da0865cab22c88e9728cf7e39b46eb2ce86e92e3c2862e35c9f3608dbd391c2860da40130048fc239154db04489ce09451f347c816e5365bd32d488166f4443f2d7843d726c75e39c4e7b3ce8e793dfd04a3df58132d583b66045c632d79c6171cc99a2cb8b462469c6a39b8e76412901a3df8fd22558a2e2da5c6f2768a860a18d2a2cd8a0571ac16e2638215719cc462a680da22c899623a5c633378e0d717c1ca0f441bb0b78b620ec839e0cc832a06e9c5d6fadaea12e9be9717c29603f5c5b09f8369287c9e62875c530ab829e013583f2d882f60d383ad60eca7229b86ed1bac16e0d946e71b98a761ba58370b98ab20ca4c872d88c853bbcb566044aeb2be8aea3bb58330449c1d03fc0fe03c804d60bc9da21f89fd60ac07a06558132af8b7d339cce65f957f722c8fa74128fa629157e73638d962f557d32d589c62ad8b753e2d01a3e257ab2748b815e8c5fe1e557972d8882e55f4a1f0aa8a1d5b0c9ee2c756bf2708979545cd8a36f54d32a389aa2da500b27990093afcf3a3af54cf20c86ed3a3d0363a34ef33618d7e2f54eab3bc8ea9532cdda3758bd5511c9ee3758d21510c9e672651f72798a1d411c85a6844a172798a1540bc33e1ec83693a2c75e3a247470ce82ce1d183813e6c2ce30f41332d7883e3378e1104bc12e00581313e5cd423538bd53d6c27e2e3c9da2e34ebb17f8eba1e58fd63c94f3317f9b753c5ccc23c3ccce2f54f0b2b283293bcd04a3f14eef0bd83a13b6caca1f44ecb0d281ba0e74e973628e832b08dc538fd04a4114e3b07b836538dcd8a0bd8e3318586ed321c81e0bd957d208c45a1be443f208843d30fcb521fd83420e04bff4108f59))) (q (q (ReplayFast.packedGroup 6 0x20842d735c51673556ab30d84652c0cb025c384a25ad4b0312b84965aa4aff2c08afe7ef5ff702e80b21725ff302e8465138cc661385fe32d78b567fc9fe25a78e225a45ff32d78b5658c962638696297fbc07e0495feb07b80a603853cb6f88dfd200c80620087fa4f25fe738894b97f8cb5e2d58e1e7f7ce265a65fbb2d68b620519fb97f6cc6a1385fbb0879fb97cccbea3089f320ff5fd73088c4d7f3c0ae7f35fd373684417f3cc2e1115fcb3088cbd7f1c33a2cb83657f0cd525455e8b29f9e897efccca3255fbb02c81e57edc0660fe5fb319c867a6af43172b08aca04a425f0c5825d735c13e7355faf0199bc97eadca622880861345fa723d9ca5735cc6a17a98421384f5302b8c26328c5ea73584452e2cb8a2e68ca1396cf523965fa322c89922555f9f29d8e0616d8e097e6cd1618f5f9701e821e7d75aa719e865669f59977e5999619e9aa57e5c652195995d545caca5455e6b2639e69751ca827515f932708cf97e3d8b66a085566d54c631588c617dadf6a697848a5f55f6b11c84a25fa5eff008803e06357df2679efd5f0d7de127848612d97c15f7df6a12a847a5f75f6b7da97c9631da9a15398c5623d88e6ad98d614e9b51623df8e62f85366235f8f15385426a35f8b3369f872758d057e0c07e04a5f7f1b282661915f7b006803a0ad5f77303842d777ca7e77751f347c932d0b0ca7e0b05f731ed8b8d7dbc16e086442b30584297b2deca3ab5c07701836d7dac492694599b00e82bd2b4cad26aa86826534ad319f867a666437702282bd0dccb3a05d83710d8c3622b483757d9c95a2b38b697d8ce0e3848d965325f5f05181917d6c14e0644967341896633d5f57025809e2865f5333689c23405f4f3358d012b5ceb63e28eb22d481b222c8faa2b589557d2ca1647d809a0ac5f47273890d7d0c4523105f3f3378e123838a563658af628691f630494c97cec97a25d8a722c583ad31ecc7a24a4913022809228641c37c883aa0e982f224441bf5f98e11040c1be070804d03dc10203d804d7b7c08e7b74ce73828ce63835f3726c8cda3405f333139f2f3f08ed57bfc87e22c8b267bf5f2b0d383a57c9ca5a29c89097bcdf267bc866619899cd7c9d93a68a86866725f230d182ea0e85f1f798888974ac34674a45e32fa85e17c6d2b217f92b97c5cc4e0398ff73958ff57c4c07a064585305b887e6145f0f13b87917c2cb123835d430bc9d417c1c16e6125f0307283a95fdcb4a5fd5eff7009e463db88e33ce8da62384a473d88a457bec33a7185ef724a8b1d751cb3221f9d457bcd93e197992d61fc9ce2414b7f2968b7d0bfc2fe7bc987e6c3854e6285ef3143853a14d98a561fc51e14898b50bfc2fe6a0988214a9a610bfc2fe61f85426995eef143853e14d9b2d149c51e1499b550bfc5161449885097c25e0bf5eeb0259ee730584357b8cb2628152db29f8a8a2a092d97b7cc0e15f84357b6c1ce0e75ed721f9cd17b4cce225b5cb326e8b8163ec4ee1e6584372c8efd5e6d8425e6820263e5ecf22d89b22435ecb1d7836d7b1ccb233d5ec32ae97a17afccde3844eab3a88f250b0ceaa7a242bb0b0801e0ae5ebb269816e2d15eb72b088fd7acc62e1858d657abcd262ae951538ec2ce0ce8a8a09f8b362e58a063e48fa27108ea638e837d7aacfb63a4493f2a0893d7a9c1e225f5ea326e8ce23405e9f2bc8b757a6cf163815e970218c317a4ccde6fb5e8f3608e817a2cb262da5e87336896d7a0c87e6e55e7f5328e0579ecc0e023843579dc44a1315e7311384c176fdc4276f5e6f3018c722f55dd706c9dd62564503140879979ac1b20845e6706c837d76fc34276f5e633d48ed5797cc0a2285e5b21f82864055e433818e0a32c87ee790895d795c33a6f45e530ce8381793c8c629e5e4b06c9d5d751c9fe751894d791cb327009d4627f5e433e38ebe0e15e3f3a49c423df9ddb776837d78ecbbe3565e37304889978ccdde3855e2f0b9833178ac8b625b5e273b29029788c33a0da5e1f03e82e247f5e1b2468fb5785cd7e3485e13024889d0cacaca7818a760ca5e0f06c8385782c8b22545e072b28dc5780c3ae77fc1d6077804d118ccb61185dfb3aa8b6977dcd823815df32948a720cb5def2738906134809a306cc1a30c5deb2698b693f4cf8a3f45de70b78331777ddde2815de37349ddf3168fca2da5ddb28f8955749c80a0d09d25775cae20df50432a99041774c0ba1315dcf2ad89c62e15dcb29b897d771c83a0e85dc321e894176fc8127185dbb02488a176dd03a1345db3051819576bca760e85d6326c9d6123ac8b206c88ea40c4b972e58a0523acf3a23a5dab0218121769cd9a20e8e15768c94a767cf723a75d9b02c8121765c82e7635d93048802e0ac5d8f3778e09762cf8a3ad5d870698211760cae22505d7f20c9cbd187cd921878d2175ecbd62478cc625b5d770d383ad75cc07e0485d6f00e82b140cceb23e1903175aca3e2395d6701e819600a8121758c8b625c5d5f) (ReplayFast.packedGroup 6 0x33accea25f61b357c8e2259361af1c9870656061ab58a9e33388969d20ac82a78c61a73379df5868cc16359619f1529885866cd8637161971da86f5864cc06359618f27c89ee18f5d3384b8d2d55acd8a55a8dc128fcf7e71081b20e2c38a0e18a3e74c49b708d890522dc9b622d6103023a101085c5da085618b0c684cd3f5c2e63f5618711685c5860c1a683e5e877a1920585fc452131617b3d08fed775c1b27758a3e25761770339cf585cc99a2ca8b6a3f19c423dfa16d77acb2a77a56c32f59c2a5b0616f2469ddb06c9dd97d9ceb67108f8a3f19f657a1c70a4805be32709e850e3dbe20e3616b1ee94e5859c26e73448232068821281c27e281404700880460ac6163054819d289d1f62898aaa729615f02582bd3cdc5a608785853bacf363ba4d6b2868d6a47d615b2069bf9188c296188604f0b587fe0e25f0f0fc83ea1be53db20193d9213c6167c34847211884e683539f4119a3122dc8b6813534b4d282824e761571f1a129239c8b226188e5071c1c606161530308465853cc0a3018a15221cf8e3af837d004c886004614b3378e05770c91a77042570438255187cd46187614702c804d850c2ce0b592b184fc16e21f901584ec33a40561374e6937e21f938584cd24248b887e48d46230d4862184bcfbe407612b2ce81760db5c477118385849c0f2061824d456c342456612305a836d7c3c81a7c3611f04582557c3c7da7c349ff21f89fe782611b2448191336c89640e89127d580a12dccb7233689ba2bc8af625b8a6e3815e0b2619e09767c91a7678941845ccde83761131f0935d320cb1e3208929843c9ce3415e3f06c891a78f836d842c4ee16360cf2748b85768c16e7689ccd4a4c7161ca873e4a4545b1ce872a51649ff83389fd841ce7a3e849ff2a18b3227f5d8b06c891a76261031588569226cc0a22660fb3388975762c38a762a0f9324cc9224a60ff2639c0183ec98e2555e4b268891a79260f72988e057a4c82a7a4500b2a9900983ccab622d89ae24060ef2688219702c44a70260eb21e9ff9839caa6244a0ad838cd9a20d9ebd72ccb9e27f5c4771182152dcccda26e9cb22dc8b75836cb5283660df3668e05836c91a06c898e81a837e28da0d73eb8ead834c91a03b60cf3e28f9d356c91a3df8fb628d89512f4cbb62f48d59832ccaa305858d831c08e8225e3b2e99e3980cc4e61194bcb2f38bca21da031830c09e30660bf33c8e0582ec09610c60b710286c97dfdf7e1af60b3099864182bcaa64028d6a7fe48a323d903a22860ab31f8505253c3e60fb8585251c9462b3894d829c40a16160a33038431827ca5629686ed37acd1237a4bab2ea8bc6356609b02c811d0bbc6e61bd82ee1906097304809230c60933668e1181bcd1681b5def0459ded823cc0e10d608b3058431519c0d2519608733881d225d608322ca06981fc4ee1715dd377484d15dbd586035920526cc9b25db5dd377481217e2df8a33d607b1029e75761c0ce761605b26ca05981dc1b2790607302e812581bcc16356556b2958a5a5cd53e740e83254f6c7fe1fd9569200c8024f693e581ac91a06c837e7628955702c81a70260676a485266c64d2b54c8d2a588418b21c89ea29e4187061818a013462318882da09a5b676d29a861549b65818c3f20fa86f1817ca6227b86421bc53db1fd93d9428c0b201e812503bc9da2cc8fad03ad0a6428804d000c0ea00080ed816cce278a5cbf20d8d9a0b99cbd6ffc6ca1ae8d1619150bb0769bfd42dd0b642e804d437d0de438804d815c8267ca557f209957d2dfc3a60ea8afa2df576f338976d814c2f620c83a9813c1d233b89792dec9be2de8a5229689722c5839d7b5cb327b553db1fc87fa4f65f331279f313d4c4863d45ccf2ce9ccd777cb267775fb31a09fb1149c50e1495e232cb9e2180fcb5e80f425f02d825d771c2f677144030f58401778ca7e2c99de17fecaa67fe5eeb1ad9ee9812dc3670e89c625a60470ec82de0cc8eca03f60434548e26467603f27a88722b28d8229e5047211904564ac1b264a603b2a98b3e285603721b8bce2ec8ab22868a160aa8d5980ccdea2c751772a08a9a45d601f2b486526595f6b273a0317c9d7c27da5e0f7c99c1d76fddbe3e45163366a01d456c8127835157455898a2679159455d162264915580cc86e21c81122b1890180bc9c280b5e832619e8180bc87621c9e857adc86e21c9eb5701cb267019e8980ac33e3d660272ab8a19808caca27a8872362a01f0b98a79806c2de3c242c30b08381804c7c2804601710284d1804c2862cd8751803d13e21f9145412c9b24125ffb2cf8a195cdc44a20686f55cac82a7634f5b2a28f595c3caba73c57075c3972a5cd85365c1572b1449ff95c3d7665c3851e5ca600b024a0073028c31800ccd63328bd53f5c44a1bc4c630538c61328c0ae32843db0f68fd57ffc0ba0475ffb14397197ddc08e7dd5fe331a84dd29ad5023889509293ca6a2938dc67f85c630d09c615f7ca9a5f75fbf)) (q (ReplayFast.packedGroup 6 0x148d8661449859018c50a61c8c0e10b846a823864a67fa2a61a4806261e986234283e27298c1a23289f661b8be236b87e631543e361e86926188d0a0f88c0e1428c9e32b987a61a8bfa61289fa21a8c7261d8c5e192986e36a8c2284b406361c850a8238c0e327a2a610b84ea1459a0664c829231c9a0201889f627ea2a10a4c50a096cc0e32b406313a85161a499ee61c8c0e1428c9e64c9a06192825a34283e20188c0e1428cae317852272999f621a8bfa1818d3605d829239f8fbe30899f9148c46a23299fa2f88c2236b87e631344eb67f987214299ea617852a1489a0e6718c0e32799360188cae31c9a228ab9a2613a9ca671e809e30688ca11aa08e27d9a1a19286922f88c226828c4e3428dae1f9cfee3fe8d3113ac50a14a9a0e14899c63038c9e64d806232ba2ae6898c5e68589fa13a924205a817234d8f4a3a187e61a095391f9c64a1a482920969a0913ada266858bfa14899c614a9a0e1428c0e327993627e806204f8a222ab84ea8238692682860634d817205d8daa47244eb2fe8c0e327993627e80825ed84ea1a49a0a1818e4d13ac0825ed8bfa3038c9e64d87e61d384ea3bd9c82393ce4e2369a198abcbc61ab842a8a98baa359846a027808236889f668597b6686a17b2f988da223a17a31562ab2f18cad67fc50a066587314299fe06698718a9c6ae7b962a330699f567fd9fe152853267a59ff67f85166875873617987214698598a7c3ba8a5501b77f90195cdc2e65cd5e2b0aa900926bcab626b9e9e78a438b3e08eae0e25e63300888e79884018a3e28e7b5629b7718b1a0be6297072a05175dc3d20f282de75d62932cd827e1fd87b21d15d437508a791a6c8261a65cd309f9cd18a3cf923df9e097c2c34e2c74a072cd8a05772df0a772623b05b8b3e2a99cce3a68e8e0c3826e88ea0e65e35e6b05b9d9e39b9e698a2c82675d628700a81910d9cb3609f83658a0cb3a05ba0fd765cd827655eab2d38b36276833e3d78dd27aa5c5371491f589fdc42794622b2b281b985bc3be88a5caf263a16d175c5d672b61df041832d03fc2de0ec8eca87780fd78fc33a05b898e78f627b7678e9189dc54a6086273043832d815c1ca81560bb0b68f09243cac22435c4b305a0b91b9c3f20fa86e520bc34e377882e1e650031e29c967128b9a4005c8b722844589bc8060b39d89728c91a7288955385c83e0788e162c48b1a25f8a720eb626b2679e89707c11a70742970b682963c2626707b830d898c7ee7af414b0528191897c3f20fb87a1896c2de0e7625761781ee5ed51632d7916134acd2a58a61770fa83ee1725abb09ba17538dc81e38d5a6736286113ecc9da3d78ea63ec4fd37828a8e2ca8fd1149da667bb85266c35a676a09aba1469a65894c01e1915bbb36c9bb9893c65a19f9a9d6eecdaa6ee40f30b9832e1bd80f20449e4d391cb36391624b0eda229891cd8a1bb5be73b69be601f82bd890cd663704fd33f48b6984be12e34c4e333628e3188fd03a35a623b2cf903a82b62370bd939d717e1d23f1539f0e89c5e0eb4847211939d85ac7b285a4e67399900188ccd82384622f3898e225419df65424e432fe8e4188acabe2e14e4327e8e4e3908d39889c9fa3938e4234c6043810918d888c02a0068125887cd0a183621b2fa8405885c47210162132c683ad883c83e33b81e27ce620b2018745740c9ca74062070ef8eed880cb2a2699d2187fc26e7b861fb3388cfd877c22e0d1839d767cf7e710833a85b49bf2ce900a80e826e21e9d9e0d841cf26f81cd763c6a66f3426309883596fbcb3a5974b470ce8b45624e1de6244e5b20b834e7639bee29d85ae0eb488b2f988da0008e5a22261f78288592109510380f910187cc9f227982bd4f9cab20a993e587bcd1618e60bb1ada0b987ac0a601581ee0394f432f983da2228f423b761e708097b976fdc52402588371b82863e88ea60d8454f15398816e0c3ba7734a1f2ac8a1d336caaa3364c8f2a28b3636a9dbe281450732385056aae1e66aa866e6e061e719386526af61e324e813a05f619f02b84457e3c0ba12f8129624d9c612c99d9153d892153853614e98d9153d892630854e7e35893154855614f98b5620d89286798821569f8d867c54686758936a498921509ab9877c4961299a19793c4e679361db8008cf5875c27a1d161d32d28b2a7865ca37289c69873c9e627b8d65872c1ca0eb824a6f682f20614b7b3668e15073c1ce2de83ba2bc8afa25c8a720e743ab0b783b60ea61c7007801618f8bbe1195f730cf9f71870c9d274d41bb06e8346811606309f8745585c3421fd8385573c2e6362a06156bd5ae20487f658555af56b88065735f675888e225a353db3df9c42775495f3ad9f663e28a2e25748034f688012dec3ba2de50372b090357b8ca7e7b85ed72a09ed5428c21e4284ad72658ad5796ca827964b972a28b952ffc9862ff5dcb7728e1186fccca3e561bb1a89bdf3458d65256ca526f7488706c888625661b73779df5) (ReplayFast.packedGroup 6 0x417c33e1ec8026010916a07a8b4a2468b3a733816e0648e925b38fb52f2cdd2469435b42494f6728986241c9056422908642387b20cf9cce21f8e9e3dca2810c4d17226490d23e69076012802600d80422d5a02242d8da21d3886e27a9ca254e90ca431905e0d6909a2ce816e1ec833e0db8e9e3dca28221f90ce7fe90422cf82aa0c48bca1bf9101264dcc24389d361fd834238889927639d7e4695d8f0b082c680f91a575fe03e0b18d821fd886e85291862bda02642c826e1ec838174dcf9a4255cc338891a63e69096441c2de80f499345c89922609eb64574f9b74d8f9a730918e38891a61c991064615d7b1d7a155441cd82184910574dd0b274cc7b2739c33e73e8f59730c3026188aba06294f672880ea73087124435cc31c49116418901644440eb009804a01080361c480e9239cf622395ca32719eb53e6c3024388f9a61890b28a491853e6cf9a7108fc645c918e2a5916a2eac98a2ea54df0c09ca261890b25379185728ce224635c8f2739eb5618c86e009804a7fe986280e54d735494d5722cb3e80d5c8305a9865535cab253556772b48656807418b3628b620bd8189599d4365998e8659d5b7306c8e6e71a56976dca1aa5a55b737f796316b5c23e06658f336a9b7236c9ad614e98f16dccdb26dc475732a8755088c2220665c5b305a1b96b9c20a17d58732468fb63a49ccd5e2c1f25e2557f22c887e24688e67398955542cf722504a4722c8a4623950170cf8a9e21f816e09f9015120d7ce1209a5504ac08204a550705b9d4553fca067348bfa74c54f320e82f64e78b1a84554eb21ea281535c2aa28853bf0b783b255f53332ae8dc54a3cd5240251fb2639e693efcf662524f4b0b7957d04cc1323688fbe3d294e523ac0d62a682ce36c88e9393c9d285b4a3775698e904cca36541813253d928e04c9d36260904230494f24cc94ea47e94fe393818205b93bd4a3c13253d94d60ed928d53dc3ba87054d7535813230494e653c933253a91fa53f89a22199871535c132304904270e83ba26e94e653c933253a91fa53d8b3a05b8a9e0358bfe21ea03a35494d54efcd2621f8a82791532f0bd8d8a75f4a3754193be28d94f137cc33a2e34adb2b58faa2b69e6528dd32e5398a364a3950a04c8c9e4cc94de53f4a3704c953a47e48872ce833a2d3891a263a06a799888628d8eae37c8fad4cbc132304932d1bac33a89e86e9304caba5f489c63a08b3e0608a6e304532f53a950a04c89a24cb93320ce816e539880653d89ba7538af2219a0fa0699c45393c1323939d35696c9ba74d532f7928f8e3af94e606c950a04c8aba201a04e0e1833a5e8932d68dc8b289b54df2cd827e217a2093efccde3ef9a3647e4fbf04c94de6968b76295882a5398c463ef93bd68dc1325379a5a2dd8abe2958e122e081ea68d5a5b04c94e653797d22dc94f626089d247e94f26b99a5a53a88b2716873e4a35c7b20ea091716d4e604c8b7253d83b64cc93be2ce9e3e06c88627285c2305b83623a78e762199f6d6b9cdee54281325378eee4a395061cf94e5537caf683794de5398716696cdee542950568dc83e0f05a277d59ee567ecd7267ea04d685c84a7115a0b0fa83e61315a072cd9c59680cb3a05b833a7b292ad67ec2d62b559eb2178f3100cc03200f81e685d550b67a9509304c8fe2438c127a559ef29b8d7e75e59eb5c38131392ce4a793587b21f9a3561cc27e0359ed68419f6d540c33a3d64047008804682b43830ce9e221b78381538c33a05b9e563ab875e7f1867273343370cd87a129acd16763413304c8a6a53950ff3618d7e30650fb43e9a8a11f9a5943ec4721259ae53a2ca76543811a0a29c21306cd0679b8d010c3ce8a0c34b2701f9d9104cd50261c8b265398c1a3608e8253a818243e91fa4038fc67108cde408882a4a394e23e681324ef50fb54098725398c1a3609e064a390fa61e94e143ecd8243e90fe20a8cce3308f96535c726535587b5398d82781928e3718a523498e8253a90fa43f8a7e61e8d423538f1688b8b126f894f62649dde09f933161ed4d67dc933161dcd827af587353994fe3068f873609859238c8e23e1586f04383c9618cd520ac585b2ab8dc50dfc37e3f18a322da57b321f8bfd227c09a227553b0efa1c1472c27a7c147871e19d253fec80e0cf87b63c98ea23914fbf2749c3a85b928e53893328a494fd3d2d50a38795053cccb368184e872ce9e3d39fc7f23cc4e4f26e94f534cc9823404c9f4109cc270e4c4f2a68ad5306d50238995052eacb2a2da486b232889a7a047e702988da0398ff6315452336c8c5513acc261239c8d10ac78a40743e33099c89027c086797406367f84ea14887e6018808202785165ec8202473817648d409f67f84ea1f985220188082027805261c8c0e142986a5e283e261e86ae10a8cae11a8bc62ea8d6636889f685e986d0f8d9fe13a87e61488062027850a61c8d260f887e91f9c7e6616850e61547e714e85166704523148854214599f1)))) (q (q (q (ReplayFast.packedGroup 6 0x5cf41af09f827246e9d624cf81ae4278e2d3afd172038478b000972612596f201b843a5d2a21a3b38f1a5c9874b5d2855736c88661d2427700096f201b9726125843a5d2a21a3b080525c8817e5ab80ba0fa83f60f58b0627a89e627c90ea51486da45c975214f944a163818601e9176478804e04996e64c681367588276155944d1b6d74a2988a4a5d78dc236b9455155c1ae38b417f10e8a4a0008a66033832e5bc830a128927e0fd80ce13440e31638131000c43a27982ba0c08a6629289f20af807e0cc96ae128809a5cf8c0211096d201984063b48e5672187ea44396e6279850a5c98202038800200288d605f974621f8edd10ec64a19e867e19496f25d7972e5d284a611096d227c875a1a9973e10e96ad110c08a87c443b45c97525d288da1558ebd014c43a1b68052192866e194919e42397321da972d014c47201486da11086d65cb89ee1b389f2191876a5cc8ec63bf9726216853617944430148ec21e284411a9c9e627c807e1a982bd4f6c31a5be53cb01fa1f14abc9e634d89fa24d9242090974539ac9e627c807e39a4edf08c9241014c05211c89e64f246db11c843a2798a6229986f646786da3b78ec64ab93cb3008bf65cf975280296d27ed853a5c952af1b68ede3b18a62299843a1bd919e014e216014805a01b96ae5bc8ee73b996f9467c64a194a18e5cb46db5ce86da110c4721108c265d2517701e89ea27c81468514ee727989f239ac31a0ad424f0ec824d06dcee639a81b5156c512636453345d8532628852e62d453315685326c351776309b1a14a9b55285dca67128a1545ccc068734e1b368969644e8e1a589516f2a0982d457c26e7b5515744e9629452caf225b513b5a58e22387969144dc85e6e5512f5578e1e558467719d9fb2654867e66b512757c887e588512338793a9447d55221f953519ddfb219b86766594ebf24e8ebd445de3636d51130c6a28675c4e4301c8e413d0c05e3d0488b01788893afc0763af510f0159fe9442c07679850df2a29cd1423c9f242341431468141281ca8a28150b70209f8d42acb2e6fb4c9315f9f75057c15e32450a780b8025356cb4a3565093263a069423ca66817493f2cc893d422c1167d148233678821421cb3e839507b1b79ccd41ccd8678150636168d652f2cb2e2f2505b11686f5415c7c68484fd301e9db13e3c54e16581313afcc027c78401050c1421384e173859bea12c84ae5fa4e1711f848e122980521bc86e11c847e1239a8d21bc86e12584a66ba486f69484b2697437f04391fd0d6ccee0b7883e0788e160eb8a6e74f402700990de4549e92424418b28586b628640ef0b790b5012dd767ca4027009835a454919e3f49ec24678fd203b9172012910a0629e92449418b4449ca2443837e06290610dfd53a5379079062c80606c9e4a3e38ebe42980eb0ce8385012cfd2467917242c9bd63ad8f8a012906e54e90a9012dca245a9e4a45740372058d7a4f29e55009c37e4638036447919e45c91222ae818a0ed9056618802641c908e7288b36422908605b887e2a0905a2ff40272ae818a03a8aba0629056009804a61882b621b80421c49116728827e0649112614910d448c03646780ee44d8aba0628f4a44890ab1c4909500dd11e467912e21b802601080367288192419913e44e90aa05b914a0ed90826188122035a00e5e4514b419913e05b886e410a00e61a512f0df9149447d19e53d8fd3463837f03b919e0df8fd244b510712c84a65f24fd33f480ee4478e2244f4fd3723915645c8cb23f49c8e457437f46780ee41b910644b8cb245c837e0d6512f44da1b641d511f44b90c645b42133f68e7a0845107467907676590dd440cac2242437f0df90b1437c0ee44d50d329d9e05431cd825ca50774548e22469495f2749c390dfcb2e0ce899a06c895e4f6837d03bd0d241d915203b917238990b24409106440873e4478b361ec8026012804200d89c64319f6a892906e45a9e3e437511f441911e743908d447dc8a46151071c5911d440d0c627a88722b1916242450cb0ec82de43250e30ec82de60c50d303b919d432c83e7c050b70ec9f0141dd15203b917241d915e42c90ca42d50cf072a259432c9d245a9c3a45da16e4259c3a4618b3a21f8a0142dd19e45a90b672290c5415d0561c49061431c73e42550b70cf87b241b9cce3a78f72461887e8a0509b2ce9da1424ce1e469507703ba04106adffa7baa039004c1aa06b8882004505f2968dc5416d096035915d3e6c18a4474ad359d865a2b44b2b0809cd528adaaa19da24d0e2cb2a246899a2d2834206c838a85c8a2a3eb4bcb77e9e51264c6b2060435b009804a010803643740ef03b91510c4c2ce83640ef3e6909603b89922d5a02244840ef45c8f9a0d68312264909645a83424ab80ee373a1a62f240ef54e9ca224683422d28eae3ad80ee4578f8a42c9e4a1ec8b3a490886e7fe8b3e09ba2061d49059264c992463435b2648f9a45c835a46390b244183b62f2905e53d906d) (ReplayFast.packedGroup 6 0x5c08222026830a5d7974a36b8a4a2988dc201c96d20fe973e020843610c857a12f975209c893a5cb865a54f430b27b89e62988a4a30586ae0f542b7000970227b89e62988a4a0c282b65d78c160f5cdc635842b70fe973e02696fa39a96f227e8d260c2974a2798a622928dc20ad430b02682225c980725b496fa39a96f20fe973e01a974a2f980025c089e62988a4a1ab86925d78dc25cb89fa12c8dae18194b234d840a05c94f901cc0025c0822215d830a01c81ea066430b0009702026808208885768a9975e0fe973e5d289e62988a4a11096f237089fa0adc68236b954d01cc0025c0809a020822215da2a65d7974a0fe973e2f989e619286aa1a496f25cb8dae27e80723429242889823a234974509dc93a222409b5ab822200097022998a4a09d96f20cb830a5d282b60fd96d202385760f5809a8a9929a1a0975d0fdc0025c089e683097265ab82020ad974a000970208882765bc830a2928a660cb84ae297973e242888a236893a4a697521a091725d742b75d296ae000970208882765bc830a2928a660cb89e629886ae5d78dc236b92f227ea0c25cf427727989f202586aa0af427327b89f22988a66190a19618f4223000970208882720ad840a09d83fe5d2427709c80025c082760238ee50adc3f6000970209c97325c98c925d485460ad43f711a97325c980025c0822209d885a1ad975e1a7972e3428272023864a27989f25d28be236b8d2e36e8f1e50f427708897325c980025c083f65d4854621694e6102972609d94810ffd6ae5c980025c084b602683d652343f709c80025c08c9208897325c98a62299885a0fd86a25cb83fe12f97221bc86d656043ff5bc97325c9885a2998a4a5ab832e0c292d10fdd7325c9885a09c89e6802973e000970232496f22998a4a5d783f627e8bfa4b2832e11a8272088864a00097020f9917612f96e65d2972236b81ae10a8d390fec0025c089e683043f75d782725c980025c083e62798a62292830a5ab96fa45d82365b983f65cf88a623d974a370974636b81fe49243f75be82720c296ae08d83025d780025c0808e08897325c989e627e83f65d4854604c840a04794b602e847e5c843f7000970209c830a5ab96fa08d8302088864a15f9d665d288ca36b8e410add72609d944909cd7265cc96d21508222000970209c841a21694e509cc9e627c82720ad82725c997325b4854208880025c083e62c38b0627a89f25bc835e21694e6497840a0c2931e5ab96fa11f972202e804e047822a05842735cc96d209c96f20d797261508222000970221694e6102931e09dc4b25d242735b493da000970208897265cc854221694e610296ae12b9481088c0025c089e627ca15e5cc89f227b8b0a2c382221e7863e1b3879a1b8972209c96d25c9885a5bc86720d7933909cd726216847e00097027b79752151974a3099fd1088c9ee27c864209c82765b4972e5cc80025c08a62299864e1bc82225ab808212fa1f509dd72e5cc827619383f509cc9ee27c86425cb973219389ee27c86425cb82725b482760fdd6ae00097025d2809a54d83d72798a5e292a0c224242775c9973200097027b79752151808e5d2864e21684b209d84be5c88c261b59fd109dd7265d284b2000970282286d909cc9ee27c86425cb9732000970205982725ab808287d84be5c886d619397324f296f20d7933509cc9ee27c86425cb97321938223033973200097022998a4a08896f20cb835e0c29259088c9e627ca15d06bcc26867417f021a00505ec23a163409b279817d01dce1a45540532368f41000c0025cc972614d84960148ec63bf972672e9731014d72612580025cc853610e83fa0ff80522fd9751014c9e601d80665cfa00a5b440035be9726000809a08d99fe39a96f201b849610e83fa3b58fc2014974a1258521014ce6a5bc806e10e84960fe8ece3c680525c880ba01e823623281220c08749026c0025c9849610e89e65ab809a5d2817a05fc8ca2369e125cf417b016843a12583fa3b48e5601497227cc80a65d685ba5b9409b01689e6142853e5d4a00a026973e5d18c0223584063b48e5602982225b940a702981f6039409b1609ad5000d6d2019843a5c9849614e83fa3b38f1a5d285565d2972612580020fd89e627c8a5e2988a4a0c0817a5ab84d20c296f21ac82b65d78dc20268dae5cf890a236948905ec3025b480525c883ea2c38b0627a89e627c80ba05e817e5cf8086013816208a9d9a49088f6082974505fcbea5b4806610e849614e83fa3b48f3e279910a22488ca2349746090924205ba13505ece6a5bc8bea019843a125853a0fe8ec63bf8ed63f08ed272180525c8827e05e96e616e975a3088c4a1cf85e5000c43a2798a6229280025bc878a5d2817e5d78dc236b954e09f934105fc0025bc806e1e296fa5c9849610e83f6014972205f96ae5d2a21a3b48f3e3b08bea09d830202e83ea0f58b0627a89e627c91725d4853e3af807a45d82360139dd25b9813623281ae825888e)) (q (ReplayFast.packedGroup 6 0x50fc2de8a253db0cf87b20db53cb1f181314d0c3922c74c970eea055247c91e32543337d685890b8c2e20cc533f1d58cfd4cec9c282148a72ae88a54cdccaa341531b005a2853efc16e2ce891a7678fbd4bcc98e35652af267898a5909f3659b529b0608d7e359527f0d08dd2204838d339c1b222c899679044931248ce5086c3627268219497cb62573a02288a525b5669d2650a51e301e812146ece82590519f374968d45cc7c2554515725f802520bc7da13b882d396ce5a20b51333bc8e812f4d686389962123ac99623a4a17285818b7298189289df5676d4a177d58a168228a252edcbb62f48891446cabe0ed82de0c9510f44c90ae1ec914d442d08e54c46372d8863e18da18e3479f0943ac2fe1619449427c9c2883508f4d187b254646db4ce9296548952a547952609f8dad0a0c6da0a0925d41ed4827f994c53c9ce225584ea37d996190ddcea20dd4ec33b0846e11d8f25403cafa1e74f773dd900e14d853a638500f6319b5d3dddabe6a68542626468f652868e6a64f43005802a0674f3f02a8c267c54f275fe851e5fb4be32f88da60f84f1f2948a5631047e701787e539fc87639f452b6c598be14a9b513c6db4a62e852a6c44f0f40985f13b9c5161509b293b7cebe171496f21c887625b802514bc132149c5263b7852e144854669d452f6a4852e6984edf1499eee154a06514cc53204c4ed32cc916d3b3cebe33f4ec33b09ade1439ae13b0c5361479ad939fc87239f80253afcce2009a0013aeca062e49ef93aacb4a834455b2678bc914cc5323aa8eba14585593aeceaa6cb854262c4eab151854a14698a53a8c03a007819d39fc9c225c4e6b00b80160af41c377f81c1395c0827b98181390c8123cc4e3304684d138bce2e19e865265d4e2f6a99949386c01a666465b1969711377c31a376c07e0ac4dbb0b9a2451b5cdba1b5998d36ec652195995536bc87e2679de1358c4ee04c4d3b0b38a962f24d37675865268b4d2336082ee3824bf71898d212c3c4a212b9a8d2c1d07a7954a670b5a08128ccaf6381438f25b897232c81a60e38dfd175c16a17542130849e890c8c32e0c882de0f249fb05b8ea23dd9d8273349eb39286f123dc2f620c9e01229c18243f8dc5224e03a5af9009223c3b6806488b1f08286391885b7039ed51fccbea12a9bc91eac51a07d81421e6d84217a478b0fa83ee17144933758dda12447873a48a3289f474b57391191b6c28609e92c91aac01a75b460713986f910ccaae3528db50a0c2824db42ef10c82ee4dd443310c90220bb86aa337962a1c2958220da09110cccde1aa82ee37786da1d286062cb95b64ff87b61c1a1d610c9581181c74a1aa86da0bb96262bd873218196291d2c6da33786aa71ea1ad1b6c2ee4b446d719e9aa11aac2ee54c469f00781251a4cb2e40342ef0bb93461a492021a795561aa86d6380a0e24f18b2e5449bd67108d023f189822738b6a2a395351b5c2ee1a79556389987655746ab3899d06557469f0bb86924808af631182ee1a49202377951a4d187b24f187f64f1934639392a23278f3255446930bb8dde54693460cf87b21a4883620f95124f19bd63ab875e73395411a4c2ee4d181ea377951a1ec87de1a493c61fd9a320f28b725508e8655246930bb9d06557869238995551a4c2ee741955e2bd98121cf92a10f8c0ae0f8456f30594c9124cf0e06f443b32782b910cc7ee82443a30b783b60e842ef12484320bb8dde10a87de375843a15b88361a487267c6863a68a469310c82ee1248af60f186072ae9cc515bda325c383c510ec49237787ee10e87f61c992b9124d0220bb443b10c8dde4f8842a1f78dd6838863a39f93d50bbc43237782ee10e93e21fc93d6366a26110ec7ee37787f61ff843a55942ef10c82ee3778dce15b872a576849220d95a23ae9bd5124cdde1ca95da1f7842a375858e124863a39f95a1124dcbe124458f1c992fd15ece86565456f1ca9431157c586155c2fe04c4523162852604c44931c8945a530443310c883a10ecd9a7af443320f8dde375863a10e842a1f784921488dde10a8e7e10c45233778dd618e8e7e0ed959e3899d065684493377849110ecdde2c69dc610e84931bf956510ecdde3758b1a771863a10a87de68a85fe10e883e0e8443b0b784331c992b10bbcdde10a87de375935e0bb863a4d587f217f9b7610c883e4c44433377935e17f87f210a8dce0d087621e18f250bbcd9a3778dd620d84320bb44375fe84926d4443311287224c9442b1eaa111106c81a38c44073aa87610ffc826780439b0e682320f243fb23d9d590fdc56e04c429331f82910f5c56604c430b5c5849e5de41af12181ad0adc55e04c427307c8f51088cb0a83d409b106813101cc57a04c40030009702088809a0c2975e0ad83fa5cf80725b4806a5d28be60f582721aa86925bc972e27e86064ab96f90f5c0025c082220c2975e5d28dae5c984b22928a6237080725b483fa5cf8c0e5d4854a24e949610494ed09cc002) (ReplayFast.packedGroup 6 0x24c85fa1ab93028a495dd2e5ce2250b493302c85fa73e952917ec0b21ab8b9638885fa24c8d8a4cc909525dc1a625d50974be873652e49331ab80b217e8b9627694de2ae8c127318af224c973e4ac92e22a0969622b88b24bb89ba7b4493324c871249e493324c92712e5d43a4c0874709f874517ec0b21ab85fa3888b96414d3023fec7263c94b972e58ffa4c099ea50e4ffb1858d8a1fb8f638278dc52e5cb664c0888f1c4973117ec5fa27d888e55a881a79d9c5a414488f68280b227d94de2ae81824cc9cc67a8a19a35f80263598c1a3058c062db84c633d85b651647973d890962748c1917ec0b27029a0a5378aba30481827a8a19a3498d4e35080263af8c1a33d89d21d58f624f2871254091f24f4440705b88590e8ce4a0789bd906ecebe21d9ea600940b32e581ba0ed80b23d287de54892a902cc2de0ed98122be839e0e89dce53d8aca2239de602c9f967fb81821ac92aa4f285a682941bb2e586ae54381ba10185fa3888a7e55895de0a1833e7ae966917ec406388956249482860ec81ca536975e59a440754882de5a695d6555833e37487fa3fe8e465678e923628f221e585fa53341bb06e950e2e58e220b794fa575918e462833e37487fa88a9246541959e36288321bb965e17e84067335507463918a88a924654197471c394b9541d18a4639e060608d7e3498d4e43f8ebe2608cf63268e8a597950659151a71779c9a40641bb2e5950e1ab974657787b20cf91a22b291a606e92525b996695d1c6ae5a6550f2e59d1e5d18b961ab9752543977b388959e5d6c6fe555550f5a6925254394c6177943e5c481a659e9c7259a550f55887c20a18a7e2b28b3650f9712069967a2668b6a7779de23f18fca349887a3df875e3708e465438ae27e8964d5d4d7462e586ae5d6971200997525dbce2252e870e567575b5c497595d7cdae593575b5a6975a50f81a6494966a59e94c61779c715d6c0265d4c6220d382de2b296ae68283fd5d2d66a388965d5d1d3be2e5528b4ac870e4a24f633d89749406c9a20369f6d2e5d01a7b08b9640697465d2d2b21bf92a1216c85a0d8574730494f63d892ea04b8b3646c92e24a2816e2a0887e26885de0368bfe4bb89ba6004f632ae81823498d4e371a19a68292ea46c90964b8816e2a0887e2689e464bb89ba67b4b974069ec209f901a53d8b360608d261c48a063e78f625638c124818a8a5db95862e5887e2689d695cfc7121cd945d47cc27e47c83623a68b9e7b5958547cc17647c55c72b09049406c6ae40695c6388901a53e92fa73995d5571d5de74c9301406c6ae406834e5be9731406c6ae40695c55cec7124be57335ca95a55cbd01a5cace22567501b1c489eb38892f9214c2de2d88aca0eca04627a83467b6474767a884a2cd88521d1461b20c86ee1bd861a11590190a5caba0b783b62239812779829601f8afa77f839d5c9c33a102855e059885e0db511f2cd89f605b911e250441b0b984195c8c34e20998f95c4c1e250f525f4ed870e4f549eb0b78aca362925e3b69be643889f209989e95bec83288d47d71f59ed55a5cd7a2d39e560b59c3d571c7124c055bf0d388264e750570bb97a91f1d5c63a195bd1abe0e21ab46df0ce9bd61b790551abc6ae1f19e925b347c71ab95a21f186ae5be969649294325c0da02598569751596955bec7c639396955b4ca8284f56cf1ec95d922dcb4a61c47ff0ed97951f1d6ce1ab87c656894320ce9bd60b587fe71082c23f196d24928a7e598a26a2ea964a22d96715bcca5629da2715b9c9a605b9c055b4c9a659856cf1ab96911f1d6961ab96921f1835a009883e4658cde1248caa33d47c75a5835a43286ae04c87c67a4924a59c95da05a899a0cf9c05084c0ce08456af0a8a1dd5a5e0e21ab92fe1ab96771c495a1516c8662149a11384ce123838a7688453af20f85cd4b6cd2672c8e993efc98e3ef50a701ea2220644e3b2f983e11abd0221ab452f162852d1abd70e1ab49331cd93ad1abd286838945a43190a607a8e3a52c818224c8d823a0a14a2c483d23718a523379ebe34092aa1ab84c627585b225f4e3b73e8e394aac86668350a742992870bba1a5429d45a838818234990c659d8d4235390a624ccd823a092da34995028528dce0ce8b522cd89da7af87ee4a1a1422f29e523ab875e3eb836e24c92e94a1d2864aa552b54a927a3d6833e4f856771ec94b21c49565586c75633d50a73608e824b690a62cd89da3718a526828f1677d8dce2c494de58691b24ae9be20cf8d024bb89822da9c5e4ba561b09f8d3277750a7429906d537d4de4be52871c39285516e0e27418b8f51692791e1c33a39187862e3554f480a0124814cef33b80263c54aef2b28d822d782de6048aee2568a7954fd4ca77d552b1ec93e1348c83e34855231f09109547cafa0e754fb1ec95d553bc71248154df1c4959d52cc7b24ae54971f093c5522c7c2555545b1c493d5515c83e514d8122be83a1513d686588873e4bd544b1ec95d1))) (q (q (ReplayFast.packedGroup 6 0x5f49c3220989e60d38aba2d884ee17383961bd47d71c995111d2d1b2481870648046f733d9cde3bc8cae392a07d184c69a4bd86025668e361c99551180c7124bd43a31a69d964c083a270e89821f58b3e76597d2534964e55887c209e80d6708872655143a3765968d042c612388810a00d85fe1848ad62ab89e62d886020b789721d2972a36288321bb86f65458e820e89c7d1d2cdee25e460353e8aae0f4874a3e6972a36282f620c932e8149f221808aea7c381de77f903a22287de68c97ba1fe921251992b5222caae3549c511d2c6ce22392f9042c61200d85fe3888ad622289721d2959e5c480262ab8d8a0b7881e1bb862a1bd89e62d88a7a60f834e5c488f60a98e4a0429df125cd4d25d648970d3882689783fd222cdee0f48c865ce9731184c88a2ab861225c88952c5c722531497b7f0973125cc88a18494d21bf9561225d7a25cc46133608612348488b00d9d065a342a70a682a677f47d7765925118dc89628845ff53d897200d888a2b5897a37b8b621f589ea0b783b23b285fe22d973117fc3b254887de1b390ce2be8b160d1863668a8e2257585fe55547d72b587d627a497b38893be4be488b00d897225e83022b58b86222888d2e1cad6699888f37b888d25ec03625c8ad60c089792b5cdee280df6659f497353d9d0600d89725a690764688a024c094d23fe4a030b783b2789497b2ab95be29d8dc525cdf665a048b7573a02240a488b0bd8d8a2ab81ca20c96fa6f68afa7d29c7e1bb47d70b783b20aa8f091cdc97200946af0fa83ee170438f0bd8d8a186428f1f0956102ccb361f5403700d86ae1cd8b960e38b4e03a80b20a38e4e2cd89da5b3943249295da5988dd23a19cce59c8e9226e9c423ed8386245a1811abc0b20a3a24a26e80361cd96ce39386ae2cd89da5a7924a576966259c833e37488b50a3c73602c8036222897a03a83c2773828e1c991ae4b792e605b9e5925ec28e27d864a0ae87c20a18b961cd803657692fe1f787fa59d8832667428f2e5873600d95da4bf9192466828d222c03622280b20b2803650c488b1d192fd0a3c7120a342cb27481ca31183ba2be8b86296839d0a3deaa1fe8dd20cf87b23d78e923c8876631b8f5a1d88d0a3a68b9e38f8b362a28a022fe8b4e34b94fe4078d760a38dfe8878c2a0b28fb11cdc0b225e8e4e1a687361f0803650c924a598833a2228e865928e4659c497b1cd803616347371cd8036557885e2e5803602c869a50c88060ce9662393924a6809cce3a195a23a49672185881a71089ba338983a25e83851cdc03655792fe2b59c0a1cd94c1391cce226b4b9700d86ae5a74adf2a0898655f497b06989792b5c03624cd6764bf410300981011e1d15e44645fb2d29e190e3c7fa20193dd03ac33a0cf93dd02cc6ae44e803702c85fa3ae803624c953a2e5833a201838e1f087863918d263a4951671080ea06987c20ce8e463a48f7e710a012553958e72b888a5659bf2561438f2e5838e74795110e3c80654e8d7a6f582d655092023048eae3da8eb20ce8b4e27695362a089a22b58faa447954a22b8ade24589ba0e34b974f187c20a1953a50591da05b885a30494092e4cd8a2b28fd63708d1682c8eda61b9cf5251c2e6362875320686ed00dc5fa74780b217e8eba1d48932251833a2b2a19a304953a2cd93320608d7e3498d4e2e487b23748b9600d92065619cce703916d00dc33a1b780362c1813232c906a41b96192e5d58e459916a1b780362f5813232c8ca633d4b932cd956656e95c26f58b9245b494754e8c122cd93e250591da502833e1ec81827338a8221f92d924cc5fa7478eba1ab89325cc8e225d1493324c80b21ab85fa5cc8b36217918924cc0b22e58eb91d4c5fa3ae80b21d489321068c1254e86b62519206561958e51780da47e9ea256549473049bd63ab8eb63da8f8a411909605b870e52389a221f9e4a25191f252a50976f582d635e89da58e8a825a58ad622b965626e8ce24529d4d411c70e47a46df0ce9bd61b78eae75e923524cdd1e1ad925d1d4c5fa1068eba02c85fa2e58b361d4893238883ca56797466f58eae1d793ca1e9840a41184c6166972524cc5fa02c8eba1d493ca24c976d1d4cb962cd8e22567875209b90965d152736809251482c70e5274ebb1ab80b23ae85f91dec7b2577476f1db877a1bb4ebb747943a2cd8eba54e8c12569966a494964e6f5816e268887e3ab8f6a700894659e91f332689ba87e51a70ce9462564920a56291a67334a4f3bc8dc51adcaca4cc8a765ab81823538d7e298a19a54e8a4e6829ea23af80263408cf63e58ca631f81320188b6e737835678780fa1ad9e713aed43a5a695a66f58eae3168eba1c394c53aede060608a76349a1fe3ae518b1d4826e425d0d23aecaca89c83ca3c24933043a0151e5cd8635f875517ec7967b085fa24c90963ae89e91e5c5fa24c90963ae972e4a28aba8668c124cc81826828d7e1e54ebb2018b3609f8e228a487128828eba5599eae53e5097) (ReplayFast.packedGroup 4 0x5bf8ae5011c03617f810a0e8860e6188b3e2798aba2d897d2184838e10c8046190864a52c92ba4ac92ea0cf9cce5348e924a88f22203464b10c8aba1848b3e5f4864a1ec952257095ba5728d522ce816e0358a9e80e887a2ff464b10c8b3e75389822ae86125f4864a0cf94d21f787d61c182d254d95420358a9e88e464b55995c2572816e1c189be3549519190cb3e5f4877a5779302569966a593833e0b480d62a794d21f7a23910cdec253b91b1011cb3e5f498622ae8d8219a84320bb9c9e0118d3e7a6438f36282f620c838e10c8e4a22486fa34f8f4e190801e35a438f36282f620c9f0e354838e0ab9009183c03617f810a0e8924257492f6512860e1f782ba554827a1928706566464b5c388325a387fa667460f574833e460917a5128aba1929d0659686125a3919e2ce816e733966e1fe8e923a7891a2638f224bc85fa3dc8942252876232d8cba27789e22fc8ba23c48712183461326e81e27a7a0f90e8c6122cf981218483a253498622cf89e60d38aba2d8882675397d226e80461d28d8a0bd983e10c9c3625a86f51d2d4d22cf97d20118826618818234f8d4a3af874a22393ca04c819a1fa816a6378dfa632488f3528d3e3af8b3e75389ba)) (q (ReplayFast.packedGroup 3 0x52f460f18383a25de460f04283a21838f863c986fe5cc464300989c225b460f3e1969910ccd8a5cd8b910e3cf860e38432388905210cd69a4be880652284310e3cf860e345ff2619d5d10cd55642aa1d50e3c38e50b43a353481090e3ce2250e429733b8829042c04600d967e04290227d9410b59f965a0a5810a362942a57492f61fd8d3a26791b90a5c10a10f8a01042c10a59f8b2e59695d27d9925a71090223f192f64ab9d21042d0c6280404704285fe00d80460ed90422bb92420e8944a0ed918645f95d25a3833e4678b4e70c9a5a59682962c8966e73387de2468ea6) (ReplayFast.packedGroup 2 0x52d9bd61778eb63048e7640696411c1c33a5968b0656646f718090225a346032ae97a23278602566464b208833770a83362f5460f2cfa20648144332cfa2050e8cb3a596438f3889251042c04604283a20e3860e1928e2210c94ba1c89555192cf860e384321928b163c9464b5568722))))) (ReplayFast.packedGroup 1 0x1adcaba5e886f6180942a1c1917251286b61d2470754e8706490474b54e9242596959a))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(3,27952979976),(4,72387552851818996855695739462159),(9,105667),(12,16382927125648),(13,16128442909),(17,17132521816605),(18,7894381188948110),(20,7225763712521),(24,22859030573),(28,31859231276),(29,66711776),(38,24336730668),(39,31862131337),(41,4758337853920645636),(44,1533938094539289620),(50,26757124263),(56,16240656586796),(58,8738527338576411),(59,25543127697),(60,595841864648239324768577681),(61,3500750621911618697),(63,3771846210603000457),(64,7259132839403140),(66,17141245968925),(74,7048441475699334),(75,13766483845257),(76,88108),(80,20493046666767),(82,20841568900),(84,8811378329066123),(87,54105771),(94,4258763493333869193),(95,31865277065),(96,127732),(97,3500891359399975558),(98,7755433907415717),(102,45162637),(104,24753131276328),(106,15490522110117),(107,20217631886863),(109,10384752036811782),(110,8530312712504479),(111,4602061611485199522),(112,3501489495608206468),(113,1912738902988338568845),(115,30253334161),(132,2471391331789052940),(133,4902735617156455436),(134,738952317704364890120),(136,66968787),(147,7329296364674188),(149,7329984501064332),(150,31871031461),(151,12528190827145),(152,12803069782666),(154,12252775786643),(156,3697732239498765),(157,1007241494334344796681),(160,14588946967061),(162,64326293),(163,8949216944880157),(164,31854512685),(165,8988952414484130),(169,3843903804640930447),(173,25412061740),(174,28501422229),(176,1750392832935080982),(178,59063953),(184,14864921989255),(187,66975412),(190,34291150495),(191,12942121703469),(194,7436843799831081),(195,10033596720490504),(196,1126911498020117295633),(197,8775843361131652),(200,7896163329056904),(202,33462235796),(204,4258024620709452420),(205,153671001157223430222937863046298),(213,6838640511356036),(214,34279866009),(216,19524392069132),(217,9998206727893516),(220,5118802502559740948),(221,14592733424269),(223,8772542816397457),(224,1749582213826227220),(225,19662099985422),(226,1127001570016834108945),(227,17474099905040),(230,15421264446095),(231,11016497343630),(232,28478580765),(233,13078217176206),(234,15487425393294),(235,13078081645710),(245,31854512684),(246,39487557129),(247,20486201562637),(248,4229353627995663),(253,31859234348),(254,28509047433),(255,1792708578486483756164),(256,20075359784997),(257,1533938094539286545),(262,17136296487577),(265,12392635386500),(266,24981568053),(267,15691170269828),(268,30254903953),(269,6624015867204135),(270,15486082953365),(271,66942647),(272,28367202957),(273,20217226874374),(280,600766304713848006137896),(281,15829951401606),(288,1736990112672209195556),(292,17554119163042),(310,20486200251914),(311,20492646373419),(312,20493045356042),(313,8142874722520726),(314,4229353628782095),(317,4367592538999445154),(320,8812267649988250),(321,17273598334602),(328,16243074091068),(329,16243074091053),(330,6626363081515053),(331,31724754084),(332,16243074618508),(339,16243072505901),(341,12942391724172),(342,896255068865249950230),(343,25277581452),(346,11842739051140),(347,4602519764505021090),(350,1903295973447884880401),(355,17062862815797),(372,16380784890510),(373,4902736166918568465),(376,969608712437626052612),(382,7444245411029359130),(383,11757019470533134),(384,8776391778674753),(385,1163836760537196291515542),(386,33484826837),(387,7931145436294160),(388,30255718047),(390,2272450765577216928900),(391,17212540022453),(392,25146241683),(397,8599858837792901),(398,16655125670067),(399,16654588274322),(400,62490257),(401,16655125669522),(402,78678277509374857743057814922278038),(406,7436156620007972),(410,34290903733),(413,16792828323893),(419,4401293652019929124),(420,24202294082065),(421,30254932128),(422,30248091289),(423,7048439057683078),(425,16864638741129),(426,24199113355),(427,49890958),(429,4493516302338523677),(432,31871060013),(437,6697284814273589),(438,4042698121101213748),(439,2597314821757353501),(441,49901219),(442,1443936741721647121),(461,14320815146638),(465,5849887816217),(468,16930138055830),(469,8530935482505890),(470,16862759955090),(471,213789),(475,8668368661730966),(478,8949629261740573),(481,3140005337042775218761),(482,62487715),(484,13081982624938),(485,8777914221419170),(486,20553711767568),(490,3838469593898505),(497,1173050257295642472495633),(499,31869458603),(500,14868010840724),(505,2165426927223971337),(508,10281058110280196),(511,17553714658969),(512,8949636802314815),(522,34290130107),(523,17548612819615),(529,25550733377),(531,25146780333),(532,2300445528026483864209),(534,1533938094539286540),(538,1121159964927322832015932),(539,43599913),(545,2290613471667301393),(546,2300590312476094567558),(548,16798213057224),(549,4510438267477894276),(550,31865278661),(551,28506688149),(552,4115038294071675529),(553,17141403321506),(554,31858448013),(557,1177920686343361721344650),(561,15833181032070),(568,3092013497195602152516),(569,7659221030466258952),(570,4262747667444241),(571,5912985871642284561),(577,27970078856),(579,17139119787144),(580,15147331820165),(583,8812479994764970),(586,31461054090),(588,17066897764417),(591,1948551218563944980),(593,17136296486041),(595,25278367372),(596,11759150178277958),(597,11757088458443790),(598,127687),(599,59091601),(601,61972111),(602,32130567823),(605,16383207117839),(607,16383071587470),(612,33469852309),(619,32002907849),(620,54366862),(621,7332188358255245),(623,1154336520415557232638476),(634,15413597209112),(638,3958486748523880528401),(639,2183831177381321289),(640,34150131796),(641,23380213643801),(645,7755433907409061),(646,15147331848340),(647,16797136153241),(648,16796599290004),(649,15147331834501),(650,16792832002101),(652,34290130141),(653,1959108913216738068492),(655,14536653850295825),(657,285751209015147019488996360),(659,8777019666039970),(665,739295614651193898001),(666,32931145365),(692,16791486146613),(694,1018473647945519507741355025),(695,2996110820121608),(697,7786519121491432474),(703,31737101994),(704,29973614633),(705,1172757472211851555857),(707,22038991369),(713,7049264363806857),(714,3908838338075145),(721,1750498381890070540),(730,24202299093072),(732,66962127),(733,30256771280),(734,17557083487415),(735,15487425658510),(736,30256767136),(738,25028546304044),(739,12528191046174),(743,215893),(746,24202298039885),(749,8741214801193123),(754,1750498386051349014),(756,33341620820),(760,8054282145295),(763,31854778021),(765,8813030826407605),(767,850138279326084241416),(772,65389257),(774,8636832199836834),(780,30657317508),(783,19662509981206),(787,2649291673991519153169),(788,32945591468),(789,24755145314344),(790,213845),(792,44911245),(798,31863707274),(800,2310156276534588552330),(803,2292091768809470489),(804,31853726349),(805,30248091281),(807,30254906520),(808,1839195711235432463),(822,15146926024837),(825,2356472129819516875793),(826,15902035250318),(827,17556010027170),(838,4385324640052536982),(842,17070931634752),(844,121937),(845,7330603515027509),(846,3418389980396057),(854,3811454284453059009050),(855,33350330548),(856,49108524),(858,7755433907398788),(875,6677217972756),(878,17136699139225),(882,20493313791503),(886,12389946041481),(887,12391154001033),(890,17488500085946),(892,2092772301066223133),(895,13449173917031486),(897,34291182830),(898,34291182782),(899,34291178686),(900,17555460275854),(901,43585577),(902,28501420683),(907,12254117390896),(908,27022149785),(909,17136296487583),(910,4229349467246095),(911,211839),(912,2290823413427354137),(914,2272956331818542517910),(915,59060881),(916,203529),(917,17135354071689),(918,34274899615),(919,5478632319866641933),(920,201485),(921,1913118077396995599),(922,28501420679),(925,217873),(926,221969),(927,51192462),(928,65400009),(929,2784864855931409),(930,17006646874777),(931,215833),(933,65376951),(936,17484867479616),(937,221981),(938,14680278366460442),(943,32543459490),(944,3392699688736281125),(945,201509),(946,11016496292491),(947,16661848629410),(948,23380213668425),(950,17135753573012),(951,8530311632211106),(952,203559),(953,6626358235257357),(954,188199),(955,30256742553),(956,8777913827689634),(962,17132664728724),(963,24816333901840),(965,8988677133927586),(966,3537448470930546733),(967,32004485798),(968,211771),(970,12393570708109),(971,151333),(972,2994940296313369),(973,3447376687783026313),(974,215881),(975,970258039749507813892),(976,45161095),(977,7503856293386),(978,25140739737),(980,3697732239499279),(982,4087236378506265),(983,9998211568384537),(984,17144217169586),(986,213837),(988,217933),(989,8597928099768365),(991,211791),(994,217935),(995,31724750988),(997,4494221511301360290),(1001,7444104811786046486),(1002,7588219999861902358),(1003,7516303143849202714),(1005,7444245549811274778),(1006,16379841691278),(1007,3805351367162385),(1008,208745),(1012,11839114910345),(1015,199535),(1016,204673),(1017,201581),(1020,33484826825),(1021,185097),(1023,203625),(1024,13689750181400079),(1025,26488164517),(1027,8811305308611754),(1028,16383070511758),(1029,1533938094405071377),(1030,4902630614204955153),(1032,66974361),(1033,185137),(1035,9998692604721684),(1036,7568867561991580686),(1037,17143019446473),(1038,15147331818117),(1039,2033040466223837549190),(1040,59091616),(1042,29045396164),(1045,66939039),(1046,16936045473430),(1047,65399959),(1048,8777846588295348),(1052,65392281),(1053,66684513),(1054,34150109224),(1057,15490523146381),(1058,14870436729489),(1059,12805998934580),(1060,1425851493430864913),(1062,997568046151027143697),(1063,34279866001),(1064,13766481484425),(1065,13766481746569),(1069,13766353039497),(1070,31998184587),(1073,66974395),(1074,34267280017),(1076,65352343),(1079,11969020128410137),(1080,27019522705),(1082,6626366855387176),(1086,14315974336553),(1087,8777915298841762),(1088,17138179475592),(1089,11288275341832),(1090,25011714612),(1091,48842301),(1092,3608554644369117828),(1093,8777842688102597),(1094,15483263068296),(1096,34123055644),(1097,14595392834112),(1099,17488080306740),(1100,8777019662107810),(1101,7331843665856577),(1102,34156429377),(1109,16382399448718),(1110,10071468409634321),(1112,8986886527348377),(1117,14521590422153),(1129,314921201329157337052373073437),(1138,1478410587986780762641),(1144,7047339142615686),(1147,17002741966984),(1149,16797136956052),(1150,2784860963086856),(1151,17131724417160),(1154,8948392314044983),(1175,12529534796318),(1180,1200811524750080651050525),(1183,984165112332262958710294),(1185,66974388),(1187,17141404625556),(1188,12531143864897),(1190,17144361363636),(1191,17066905120888),(1194,25274909244),(1212,3811454284452924240913),(1222,37821063),(1227,33468273311),(1228,65400033),(1229,60137645),(1230,54367377),(1231,4367874153299663522),(1232,2309849960702902877839),(1234,4583128694715855381),(1255,7894377429545110),(1259,17555455032974),(1263,25140474513),(1266,23102519837),(1270,9998692604721676),(1273,7755220623109253),(1295,25140474510),(1296,17143954770068),(1297,34289608370),(1299,33341648980),(1300,30248877721),(1301,34284584601),(1317,6344053393472541),(1330,8989294401258658),(1332,65383093),(1333,17139789556377),(1336,1173118358319320021521),(1338,11694759893809681),(1339,12526289170960),(1340,17553579392664),(1341,33479278225),(1344,4087236379032089),(1346,7659361836674353164),(1351,15208520952974),(1352,12805998934557),(1358,33479275153),(1359,4602448914733434018),(1387,8951011707747871),(1391,15418303262870),(1393,33474581188),(1395,33468270233),(1413,19662509981198),(1433,1201772199447928387942929),(1445,2290930479854796317),(1450,16448426692230),(1455,30654171797),(1456,566865534806481813436712090),(1459,8738522223901213),(1460,1533938090377750545),(1465,1750392626507691025),(1468,16996433733777),(1470,15417766392984),(1472,2289560284075866733073),(1473,15349720893485),(1475,66974433),(1476,27832172185),(1480,17205151226527),(1490,34150062145),(1498,4439155490506180656),(1506,2887238926039522824),(1510,5639276526051854),(1512,65384631),(1514,66974879),(1516,850138490570293909512),(1520,11429480550953),(1524,59095241),(1527,2183160955518882316),(1529,8989020060222626),(1533,7444104398663094806),(1540,30256742041),(1546,11839114384521),(1549,14661857919129),(1550,26759229106),(1551,25146769038),(1558,65400021),(1565,66974398),(1566,3537447776356176444),(1567,27029217928),(1568,4263158245243404),(1571,12941310087213),(1572,43073577),(1596,16789600793133),(1610,2254254776045591608849),(1637,7330603511881781),(1659,2301077301710274004130),(1662,572219426876885858787854),(1663,37820973),(1664,1389399799974607377),(1665,9998210889430041),(1666,86691),(1669,378389938381259914091532),(1673,4421283068725254309),(1677,1172794100384710537745),(1686,33479302816),(1689,33476144821),(1710,14868008937993),(1717,28096676493),(1721,5479231485656453133),(1753,4258307126458343469),(1756,7424717049151896081),(1760,30251761297),(1774,32798470716),(1777,20036262538),(1779,16654588274325),(1780,19670830431770),(1781,19662508932637),(1783,16866929109171),(1785,4493056915609301650),(1788,30253355662),(1789,54366879),(1790,16380785941134),(1791,3393263744272378002),(1792,5984022775561750540),(1794,25146780329),(1795,174877),(1796,24202295917081),(1797,7118946850904203),(1798,181077),(1799,13835339641494),(1801,26488166565),(1802,8847113526539938),(1803,1088250721305268557792410),(1805,16935246204054),(1806,59091664),(1808,211743),(1809,738988346639628114956),(1810,32927468181),(1811,8733985263091725),(1813,12674635214932008),(1814,32939009701),(1816,19662107328025),(1817,11548799724179985),(1818,4902701257823887886),(1819,23380884744733),(1821,203557),(1822,34288004767),(1824,3392346048108444177),(1828,12674634408284199),(1829,199467),(1833,52529829),(1834,5912387943879447048),(1837,20899189512232),(1838,20898921076776),(1841,15491466869912),(1842,17075373435059),(1843,9997661133616145),(1845,3908838338076685),(1846,20280848439336),(1847,8354875116201114),(1848,20555726346280),(1850,15487029034649),(1851,7931348507765908),(1852,66974424),(1853,14868009003144),(1854,127605),(1855,16930138055839),(1856,30256763537),(1857,66974367),(1858,3392557164545462796),(1859,59091657),(1860,5921439235773062),(1861,6147068119103343638),(1862,8777019928701602),(1863,65367705),(1865,38401764895),(1866,23932512403),(1867,10281058111080964),(1870,10317281478887464),(1872,595841864647958121852769412),(1873,2093475991198667276),(1874,19657938711054),(1875,33479309520),(1876,23123008132),(1877,17144229513944),(1879,11757088458445326),(1889,9579994502144524),(1890,1425851497592925201),(1894,7047339143139972),(1895,7442766773364734481),(1897,17557083483807),(1898,7050432593597062),(1899,16999254146714),(1900,11839114910340),(1902,30654171789),(1903,2254563524284368098438),(1904,5987717959399545356),(1906,17555464748174),(1907,59085472),(1908,7048510060961924),(1909,6026879402484973073),(1910,3085761198471752987665),(1911,7984500744212),(1912,6677218756628),(1913,14864923570824),(1914,24202298038801),(1915,14595551210129),(1916,26749511816),(1917,34291184366),(1919,6836922119429764),(1920,1792762621682012202116),(1921,65399961),(1922,22967089928777),(1923,13838963520136),(1925,17213353486002),(1928,9999035523676692),(1930,16797807241881),(1931,14868010840712),(1932,17488064594497),(1933,32939020485),(1934,33350340276),(1937,1071499419523797518348),(1945,10068163423644689),(1949,48059044),(1950,16310720350861),(1951,4602343361617167522),(1952,1921998826287383482940),(1953,12531141767696),(1954,47270111824),(1955,66974409),(1956,130747),(1960,115407),(1964,8635867705732787),(1966,1750498175462418449),(1967,66972862),(1968,65389239),(1969,120943),(1971,29045396104),(1972,27971654854),(1973,23376050819604),(1975,31856872077),(1976,23380216818196),(1978,32928516757),(1980,6626916073285685),(1981,2310066204542041142410),(1982,19662099986969),(1983,23128252557),(1987,16930540701334),(1988,19364385929),(1992,25543392915),(1993,22323204137),(1994,13081841319566),(1995,185125),(1997,66952905),(1998,8388202041261710),(1999,8986678219326612),(2000,16936995753129),(2002,4403268670215762066),(2003,118480),(2004,66952849),(2007,19364911748),(2008,8988400770710690),(2009,34146927188),(2014,28494080651),(2015,4404040798633028260),(2016,7048439730082438),(2017,16247915384976),(2018,17555200774288),(2020,32005791377),(2021,37558921),(2022,16860746704530),(2023,34291142295),(2025,28103232137),(2026,30654171817),(2027,10280714513697293),(2030,29968112265),(2031,15691170269833),(2034,25168269071465),(2035,20218434833935),(2037,12674015933009960),(2038,20493313791498),(2040,20493317462059),(2044,15829951401609),(2045,31988454023),(2046,30254925972),(2047,5922471102452356),(2048,16662251275426),(2050,31865277069),(2056,17140997254809),(2058,4087236386372121),(2060,2051487103507484191878),(2062,32808217284),(2064,65126595),(2066,8671809743694991),(2070,54367433),(2075,17075360851621),(2076,7048441742037636),(2077,1206513730503194565162001),(2078,24609381033),(2079,16380785941158),(2082,16860475116164),(2086,5921439236297348),(2088,16310719302276),(2090,16311525660298),(2091,15490523146372),(2093,8597930390147732),(2094,17132664727699),(2095,17557085608657),(2096,55675557),(2097,16860475116173),(2098,16867053098124),(2099,30255693969),(2101,5174431337616544794),(2103,34291178679),(2104,130743),(2106,30254901317),(2107,4902630614198654984),(2108,15489718126728),(2111,5984022706571452940),(2112,22994559117),(2114,16242940659852),(2115,61969041),(2117,66974903),(2118,7755433892715146),(2119,7332184734114444),(2121,503830878624697415509548169),(2122,9997661137811994),(2124,14595410397712),(2125,28506622492),(2126,1588262417554745356),(2130,66974966),(2131,16317309628629),(2132,15829951401615),(2134,16380382239374),(2136,4511425704489982596),(2137,11972938083379780),(2138,23101470237),(2139,30253593233),(2143,60641956),(2145,16386289659562),(2146,11635913994901),(2147,28367743155),(2148,16868814727348),(2149,4438204754808360086),(2150,65392344),(2152,16868808157349),(2153,66974969),(2154,34156376161),(2155,47737369),(2156,34143781448),(2159,4494221854898743970),(2161,6415949295079045),(2162,984044991445803140194952),(2164,7444245754626742810),(2166,16661848622242),(2168,2473829706062095981060),(2169,3392345773231579661),(2170,9293627406424585),(2171,16861284100275),(2172,28367202948),(2176,24202295128593),(2186,4492423457056567953),(2188,34290916542),(2191,7755433907398793),(2192,4494257245166610612),(2194,30253596313),(2196,16655125669509),(2197,5639138527158799),(2201,2584130318511991168525),(2202,24202297252425),(2205,2180107296821870860808),(2208,11686650724760081),(2211,3876132708717076),(2213,24603868817),(2214,34273575071),(2215,30247042705),(2218,32677152940)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24818,get4 s24818 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24818 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a68b9e6e0964e7b596690dbc0f20db9e921ca436f011836e1d19e924c0436f03c9e924948c9650e40f30db87067a480f2218837a2dca0e233784d62718d0103cc37a2dca0e20eb87b203c95ca3ad81b239d9c6a57043af2dc837a0eb80111c1c0120db804659a833a1c1877a7338e863a6967a2e78ce236a89ae3b4964d1c1c0121c195621c39c0a1ce94c51c3c0121c595a50dbc0120db870e83887164f5470f5158012838870e1c580111c3c73e4ac436f50e885e00480462cd8a860db93020eda24a77389ba59a964e59e816e101887e09b870e2ff478b09b870f0339119011c1aa011944e1c38e4e490470f06a870e0ce968e5968b7205b966e3a181b22638862685476724589751c3c1aa011944e1c394291d2d51e604472b39392511c3d4565a347071ca80111baddc27fe46e726386e91adc54a6b946970ce909110ac42a423464b2639d9d06ec87206e405b01687f1187cde22fd460f1a8a06d181cb36437458f3898011011cda2011458b36199ed06ac1aa410457b5e6a25607d97890eacb3e2a98596162814e84641ab0048e1e06a83aa0ed943a0ce84324949c3a15e898226e966a212886259e816e06c9c4515ec1aa0ea83b650e84324949c3a26e966a3a196790eac01238781aa4c0836f1cf8011098c34e2cf8aa62d589e618582f620786e60988de218743371398edd098c336367860506acb3e2a98b727439c3a00989d2098818a06a83b628782aa3558d467fea23e35a887a73d80220078f160ea864615e836e1e986b90dbc4d650894164f8a2822ce816e0cf8f7a3a9836d15ec0121c592050ead1ee20a41ab09881aa327426370e89d22dc80120bb83aa0ed82627a495227a183af1c583ad135c0120eb8d726809bd60b5965631396390ebd3d615e958d098dd0e2dc8aa62cf8b56279843e458a0de33388c6005802a82b826232043ab0048c9e0eb929106acb7200984d503cd5666f593e100ddc2606a401300d8046004968503acd8e8524013004804603c9c3a26e90420ea83b65b383be03a44d720f8cde1e282190dac83e124421b20f8cde7cf821a38440130da9e9203c904270e801201189ba59895a20ea83b620382d65a7888659c43ab011801224c436b1c180f103ac7d6203401300d80465a180f200484d6011836a20c80ea009a0e246583aa163912d135c0f201180120da8832838a29e0119662011924a03c8aa62cf97d24108b3a05b969e1d295da4bf964a0cf8dd21fe93da2a780d63a48bfe17e887a5b696ba286891244443ab60f81de075834e20c82f62cf89e62d5861676f8d4635586490dac83203a80260bd8b3e0ed83aa1a59f2260d93e62718bb677f40eb0788ce226e9f39004c7c6011a0e2004880e03a87c24f2884e44b40eb03c8aa62cf8b7626e80461f5401303c8aa62cf8b7626e97d283887c641083c201180ea1ad870e004836a59984d658d965220d860d135cdd21fd80463a19cce58f8e923a79c423c88e3e39d961630f87660698a421358dfe32c883a406882120ec5de208c5ca11294a50dac0f22a98b3e2dd89ba5f4a0e20119232493923a2ce8dd22088e920da883709ba23e73d401350490d643691d650d94065078b3a7338b4e374891a3a48e9e4bc8fb63df8f7232e8cb627789e217f80128a0470f1c392151f5d24a5988e8659c47c725780f11d8ceae3e09dd50ebc2f6366883a0be9c7a2c6a04a0eb470725787051d2cb3e2a98b7626e96711c3c7c64f7460f45681b226588b23ab8eb61d78f8a40b8ace25540f3011969201180362f4804686a80f218380460d6883e009870e4659f3d1c3c0f218382aa4154707011924903cc0461d880f21c196ce50c95a25c092491c1c0f20f2860e60d87060bba1151c1c04678c40f318387061c380f21d2470f1c1804600d8e2283896891c1c0461c1955e1bf95a11c1c836011860e223880e5689bd67108fc61c1870e530470701d82aa1f596f2592a14a2a38b121c1933a59c488f432807520dc0360118bd1208dc4217e8a3a30f40f32ac89e62d78d9a20da1162c482ee4ce82aa03c44ff33184fe247480f011943117fc91a17f47d704482aa2ac9df24224763011876237b80751d8c0467a4969d183c60e1d2c04644e41bb2ec8bce06e460f838860d1c1cbaa59846b701196cd183c04624c460320f8cde0728e110a7d7e682f428f4cd8131086c2ae0a79dfd042c87221d9155011c036011810a18086b67479c3a26e89822cf97d2534821a0a3860e0ce87061f09542544954a29995351c1c33a1c18b0615e470756386fe550460f534953a18386fe480428f1bd925d086c21a1bd8b3e5f494d254e92860a391a649c92091bdde060608d4a34f9c3a26e80262cf97d253490422ae9faa68286f67fe421b534949670e89ba2608b3e5f494d254e87064a1941a477940e50993ba05b80da177901a0868e7209b8f6a53a9ff91c1dc3a26e80262cf97d253490422ae902278181824398a2635f8d4a82b86f7800831a33d84d21e59a25) (ReplayFast.packedGroup 6 0x108ef2419816e44f40433a08041138c1360049b5662d9b4a24e913e3bc9a0e0f8de060f441af33d853234185ae06b43db63598da6118db22f783e106bcf8e04d80127e9818e06b8b960f681f205b991e111cdb257f43db635984636c8e3906bd21e4888db26ec873a635418f6d59b5262d8b166d2404333d9f8a259400b0028d0608e8d9d002c136004847611a8d92010850a158818e7e584ea1798f023be8ee272581ae400992264784e2309800a11141af6ca81ae642418f02381360049f5e023893206383da247418f6d589fe3099b51010cd920238cf630b818e0108d9e3328cd62f39d1a3954d9f1338475364c4c611d49335fe85e63be9c967d7893107ec1fa6d3497b25e9a0d35ddcda06b4d6b020a08913adb566b89b526439b0e2f784e911dc47604d8d2f0049481348db565fe9b526d2805f2f788da0178f3d0f6dcda0f64d1f6b884ae5f84bcf337807511dc4766b884b26bf448f48980da57c447711f848d10dc47e10d447311c8bce6b8447311c847e6a040ab11b84766a0405702a8055342cc160604cd30a09295122dade12297f1333d07a88c896d331dbba4a7456f0f9856d13acdb213a4cbf6ed8dca6474c3f30f982532eccba6e688de6054cbb23488d66074647611990664786466404c671918c26319978d32dc4a66a7865665444a7194867a66244a31289ab612e97cd128c4a2129981d15bcd8277d81822568c4215b4c973088c65191cc262fa8c4a7cb9fad141c506383803a1914c672fa84aa74e805930fd7f2372979d25fc97e44089d530ac87e2804a6722e88be27545077a4850638349ff0238c6206681926c3850a0518c66399990d04dcc2a34189c627489fe6d49b5633d8c3e7299b4a2999b562f7808e0668c62064850a6c381363d14c3f6d485223e38c3e168932642997c1321d1224e94c83489924a387925130acc2a33d4c6f0f19a0d313e1b25914c4764383e26b8447711d97f91c1c70662d448f1239b5107ec1fa6434c3f1488f8e168814e1304c2f0f983ee14844c31308191182cd3e1824b8f2e3818130accde2874bfb2748d05130c07a1304bf701e85a21324bf34dd93a638993a12f4d3a64ea8e1e4dd4bcf695849e6bf41b70f981b5109c42610b8d4e0604bb768e99e63d498fd289ca2621f8ea12e8cba26e64bb32898ea28a396112e8d9163d49af5259cf8e7298d0614c8c8a2b389d62598cd20f98b360608c162f58d3e2198a263a8922621f8b9763381f2645438f489838e4914b9356b93ed2e3c3e63e5a0c52e1cea261e8a252dfcb627504b3741d918d18ecd1e18e4b1736c9c4d25dc9764894aef63584866274aeb640991219998f5223c88e60681fe5e7497b25e98fd1e3da566409ab62f89abd191c78e34786451dfc77e1344ad70209ffd2b3d74a5804a6762d893a4e1496f25b9481039c452532405701580e5290ca522958a3b3109e7d1d2c3b61d24a2786c95e9287d376286d3a238893a9277c9de5e381f25e749ff219937514cc59214c49e389d978d277c1f608098450f3c1e20f349c30609df63608dd641849af589962a58895f258497de580496f25b94c125ec1f65ee49774928e26491497312c84ae607496f38994b924cd7f260881425e7491f6ca981e6ec87aa647448314f9bb111bc482126846e5f8491772d9af1244d02617948f77f38f2e10048e321c9155029c8da029488f08381f664641b73058ebd029c05e2f980a63fd9fd504ec1f617a40af04e81ae02b81b5221c13e7f6485f3029db9213d1b649580d64c8484b3ff8c5520ec83e3378e1120dc07a82648232be8af620f9dae382474b0b78749204d33a0748ce24048af22949cc5203d1aa4af80da4a047c324687c11fcc81220195b51f5c34283547c70048b3a58047b32af87b11f0cb523eb8eae3e09dd91ecc2de73b477f01e9dd11decbae8aa47733a196051d1c01205a8176487473f13c85ce5aa85c11cec93a6e6472b51c8e8651d4717489840657c458f3a19611104c7721df86ed0e8e1e661943470d191e603792190d1c0d6034946d0bacd9218b9cfd095cd9e41640470ba83464e7401316380123878045071c41204c404701183a2838969906ac9c209581c606a470f04384cd1c1d7fa07b990d0e8c0460e880110ffc34e0ff46df31a84d702a8c2e1118eea32f43af142850e14599ce79e98650e8c716567439f27f88e2782436f2cd83a1094c27e02c40470048e1e01141ab849825103cc4523b740470db8e4e03c906a41b80120db81aa1ca833a2d480462cd8a862768b728388cde48f920648d8d726f582d61b78eae3ac8faa04c8eaa22c8dce48ba14a2719f4e363933d06ac36e06a80460048a862cd80f239392524768b720b783b648f981289292367738afa260891a48ba1320e781a67578ade3e080ce316a166446436f0db80461d180124c0a0e21c592b10dbc36e0eba0e22e343af0eb836e0ee883e0728b7d0ebc36e03c91b283894ed0dbc36e03c8046494943a4c095de09f8f5e)) (q (ReplayFast.packedGroup 6 0x45809e340823a09092aa10284d65f98e065328c1e58095f210288820558f0217d9a0d055dc763ff81a205544d701d8ace1e5985a289440b6339aae6e6840a6d24437002806a10d857e1344437142846a07a824a27384d2729856604d886611a81ea157824a2739ca604d85f63c08efa3ff8e52725843630f84761338be62369fd687a9925133dba27359b2111dccbe6ca44734d192a25408f5a0cf93c111bd7ce5e98666603406b3378069102c066178406b0028cf20158c3631c8cb239f83ea33885a22f39d1a0e28ef23719e063a08aae10284d215782364aa8ace01a8bb1102c4be7b782490e8c38a54f439b2948a6e75540ab0f18245015c05633780a9096dba660688da6e541576ad84026e640af6ca851663540ab02a81a6002805633c85be16b8ce200980ae32a80762b3825a03383a20f9808215f8ebe1e5860a7818dc63a0818230c8a022968c4e7669c5a0558ade1bb81ca1e488022e4425b10284ce41e41576e498ca24d9b8d04ec4ca41e40ab002805633c8c7201683a20f98c0e02b857e01d8ace3bc8ebe182a0c23a08c4e02a8c2a64540af015800a0e88c7209640ab2808c4e30a886a6d298ce6bd9b9a2e580ad016c87221d8735015c05600284e2131800a0558caa13a805611d810a0fb8c7e5f98e06532857211b852234089ce368850a11c864630781ea0168242135405b11c80aa0e6813a3288f026959afe71d805911dc47681085a688c44770fb85a67d8446f002815632a805613a8c7e0fb810a5f98e065328d022998475055c00a01584ea14e815611b453b7a4a0a911bc4ea7a48132002805631f88aa1488da211c846e32b452311c896d11bd88e2f68c063dd846e311853a1e344eb015800a0e884e31598bed135c09e2ed9ae26a09b5a64388f66d243a313183a111bd89e2f898450e8c47241e439b5f397e2319981d02ac4726b89a823199b5101ac2821b6406336083a20208069015c0aa11b8056018839a190856d0e6ddf62c48082408856e7a39d9a238406302a846e015800a17285c6018822e34040632cd80820f98d0201887963a09e06766406304c839a018447f0208c0e0f9842e0c58796371446f01580aa10284ce11b43af31b83ae67c446f41e932600490ee15b443763798a63729845102c436347405700280aa30383e601d8dee11f846a17284e219084ea340822e11b840a32997e6015446f148846e04c8cae1458c5e6b79b3213597f1148d8de62798a61b7978d13ac0aa00285ca023857e754446f11b9ae1138c5ca01d800a02a8c0e0f9848a81089761248d0213881322fc839a72044e330383e632997e611d8e0625894ca22e89d5122c08e15f9db111fc00a02a8c9225b85ca138848a2fc801214281ea13a822a68385ee3be847e7259b066b7888662744eb385896d122c0aa002896e3248c0e04c842e0208489138c00a25b8c9225d8bf2004960205b8aee62d448b10d848a74285166b843db08e8d0102ac0aa15783da17244c357a898658244775f98a3911bdb0e6d686de5fe40ab02a855e1728146130444732b838b301818102ac5ca02a90ea0e283db0898d010e2c0aa43a85c61fb800a41e896e7a4883e77d8dce0668caa52e8d8247a90f643c949a51a93b654f838a31088be52a40ab17185ca02a83da3cd821e15543db0f6858602a9f9617240ab02a846e6b843db17281320bf8fd202a8ec269543a310289c109cc3a268341fb3a0877d06bcc3a854418f25c9b5212e97f9002ccf6337800904dd7fa6439b4a6d48db21f9400b3418cf604d801200285a21488532063a10e08f9ca601d8ace06081b634f8b85063c00a0638cf6168852212f8ce20098cca16e813600483ea01d9226060897a30583d23bc9e05063ccf6337800a33d818e0028cf6168852233d8ce20098cca0028c362e38075063c5a214c414322381fa5fe406b0c58dc5002c18e368800a6c09ae204d801211d846a0508f8e627854a6bf806a1ad8e5e6be9906679839a245406b2f78069050cd9e0029b0204d801211d846a341823a364a1027e5814101acf023bf8ffe3f98c5631288ca01a8b89050dae26b7851a6419ce2050418f0029ae26c08136004818e14c8f8e6279afe33d85ae36c990607c9222843806a57f418f367800a6c09ae204d801211d9afe341823a3648c626b78db2146813210299e654b83d2862996a1a086566c2860e6bb406b24e9ca66bd405f2778705015c2ee38140532a38559010c16e620400b04d847611a800a14c8f8e01081ea84380563688d0633d9ca6014824208b9a0e0f6805e6ec992238e9b9d017c54a2ed405307a8d2216b8051015c04207a800a3e38136004847611a8d9e341824208b9fa606383da2ed801215281761119bb1014c05e00480522e885f601a8f023bf8e5239881ae01588da6eca1e264741af60782725e74053278854a05d9bb20149b9d017d8d6636978e01798cd010c00a11d8d9e3e3846a06b81823058cf614c8d0616b8c8a04d801230b9fa613883da) (ReplayFast.packedGroup 6 0x4880aa098c73254c40ab04887a64dd960205b82620e389ba70e944e0c3827e0a7840603380aa0c2426304896024dd816e07a87da06691521e9898e3a183160f8944e26f8d56098840b1c795810f8d3763a18316263816e0a7827e03583620c28e9a2718b9e63b8da628143db4cd8ecd0f3c8b22a68b520b58d722b690310ebca9a06c99f90e8c0124b4439b4e9801258a438f4e3801258443174ff80124c4430f2f480124ff8daa54040e70398a410c2d5f25938e1e59242730ce82ce09c41230048c8502fd62257c96122b7960102dcaa640e812202d80be70d429f4b4937609f885a0d8829e57c8e9a0b489c62ad8b9e5608606207861621e983a23f42ff05b95a90a7ca8a09f830e0d842732a29a0609f830d097c6ae1cf804d096d3f2004930908fd20e00491bd088d21a00491c1087d53286b92d107ed62e39095b1070c87a22b88ce24095ed06fd7b668684aa6714197065963106bd3fe2059581065c7f24ff418f7c881c1055c1ca09140570ed8055045c6321e840c32cc97b102acab67b340572af9de500ad22257b89a257f400b045805600a80aa03083ea16785b2002855e7ee821e45d88364288ac605580768389ebe29da031055c21e20d9d1e087883641ca151002c05600a80aa04585b2002815683881ae7af41573039fbe329808203083ea01d8b360c58a4d045c02a01585b202a85ba0638ccd01ac06a2b3410b32e825902ac02a01583ea002859e16e85b211480aa04284be157807a051811601da0420658caa124411788c81fa35f8b361d58195042c02a01585b204284d201583ea0028c0e01da042124410b13480aa00a800a122805600a85ba34085b202a810a09c8846489410b015802a16c85ba88c800a0fa8b36060810a7ba83d27818a7647f410b329879608f9e060f389d502ac05600a859e04281d200985b20fa800a02a849230384d102ac05600a859e04280aa01d410b08784be15740ab015802a16c85ba88c81d200981ca07a859e11a83ea00284d20608d02273822608c8ace729884602a84d628981327ba8d520ca83ad02ac1566d240632e980a900ac02a015800a018810a06f8c9225b84a20bf811602e807a744a0722b180767a4883a838a0327e7825e0b69bfe0bb41bf01583ea00a806225d810a01780ba81080762f38b5e83882221198ba630e8492381859a2c48b1a15781622b58082013a0720b68ac680c41170c29761042c06200a8056002a04201d8bce34081160668caa3298109045c056018844a2f380767a4883a04584be340a04200a83ea002855e31f859a06f9dca2eb8c062759f7e0468cc5045c02a25d83ca25e410b0fa80e60a7406300a8056018811602e8136744810904dc0ba7478aca8668465042c00a015811602e806200a8136042847e1578c7e0fa823e04b42ff5df9766127971908fc38a44c41430cf909904dc0ba16896aa7479d122b5855d045c0620028136324811504dc06200a805e06391e9018c02a01583ea002806212f8136042814207e879606641fb78181f9050c00a01583ea00a806204d810a11483a2060838a12f844e1578c7e2f58ef234f9e063a08c4e2809daa050887e2b341436d28b960e3413706084be11383ea33c85a201690fe1579e063a091e101acc2a313406304d802a0668056114806a00283ea00a8d02050806225e810a1e583e1050c10a869953e2c48c0a0e6897d04dc02a01a805e04da2320e34137017800a01583ea114806a042859a1578c0e54f806101ac02a0028cf233781420e340630e3802b018800a01a802a3248d0208e8117128809f34b9325018cbce01585b61688cde0028c3631c8e7e01a802a32483ea41e84a202e807a08d96aa0c5a2963629d1e7558db62f58d263e58d1634f879228082ba7bc847100ac116042806a01583ea002809e838806200a8492166855e10b801611980ab2ee8cad00acba63038466157802a14e406304580560028caa04283ea0278ca65f98e065328d021178492166855e142883a01a81ea018896e06382424aa81366834063408806202a409f01a800a027823e1578c7e111807508fc00a303842e020818e41e409f045810a01a80560fa800a01d907a2b387963a08c4e781818e37190b60278aae30a9b4a6e6849e6ab413717b8efa72584b211d411701a80560028e7e33c824a02e8cde168855e11f807502bc012286406b01a80ae0f6800a01583ea39f806a04580ae05984d234089822739ede08f82fe11a81ea3039faa04d92aa17c8efa3f7807632b8dee317840a69098fe68e80a65ee440b6e89fca6e642ff3038c9a0608d5232b8d262ee83a22b38c4e7518a01068c4c2267898a57940af045813201a805600280ae12f82fe3408c7e09092aa32b8bae301838a63c8076112859a7a485067df8a2a54b40af002806a045813211a81ea09289ce1349ca630387ce04d80ae0558db22198f0e2f98c5631288da3089825055c4ce633411701a8e7e11a81ea01583ea002850a32a8ca610d84be))) (q (q (ReplayFast.packedGroup 6 0x4b480da00c801210240d314280d21f8425b2dc80120e392d23a18253393922508fc30a00cc03203487dd087c87e2a088b20e741fb5c3802900cc03200a80c72748cde340403300a970e031803200aa0e22dc93764e9938e473937e0eb935500cc0c60de80d25f48af6271802a2dc802633787e28528d9636380324cf40d37a48029031c0d24c49dce00a8b72410938603189d2073a1364e3937e2619a49031c0c6050d45600a40c700a882203140d303483ba4c440db8388029034c02a4c483b60318af65ea40c700a938642c90ae031821a4e640c749a91ce2dc97d20e3937e20e80d60698add02fc33a09440b33e78ae254240ab031884e036926100ac0b2004802a58c4057271a24900ac0aa02c80561e9801200a80be3938c9e034814258841cf2268d05050c30a05080120c581ce57c40bf1e9830a02f9d1e08540bf1e9830a00483c23279a5a02f825a1dc924102fc7a60c28c1202f40ab01587de1a6805602a80b204bc01208740bf050830d02ac02a02c87ea1f79cea4cb80aa0c280be04b8b3e098412f00495264b2872e51e40bf20782f63628aba73a983e53d80122d589f605082ba445812e18480bd04bc12e5a996f60d1887e4af40ab20782f63629f0e0d38aba5f489c62bd8b3e36d84ee1e8862e86483d9015c0b200a81fa01580aa1e9953a0c28217085833a00492262c19581085c0124ff40ab02a8029015c1fa02c802a0bf80121e98c9e0158c124b4801208f9142451821508fc01209f83620e1823e42f90c2085438700493ce073956d0dcc0120c581ae3cc436300495724fa823f2058f31015cc9e00487a60d8823e49d92a646a80564b04363004825a490965a01595750c4d4821c695810bfc0b2004802a2ae94f653480d20bf92be41f90824b291aa4b0887e2a0816e26881823498d4e3719e464b189ba16242ff53494f6004962208fc1823498a063e88ea609f80121e98f5a0d8833e1d194e61f682fe08f430f00487150c2c01258040b302c9375085c9d222940b302c8e4e49a81c207edec200a40c32a080c1066c1b228f8e6e05c821502cd3aa47380b24e1802a2ae937649a81fa4c488060c2938e26e8c1270e8b764dfa1362bc89a2066935e5e893562108d7a0b59bc249f8a6e445419b0c2938e304937e26889ba70ea136201819a4d19d1e1bf9355066c7da066813205c98e663a876a2279e3683086c50c2c8062ae8c124df88b20a7dd8a0b597a24d541fb02a869a1f740b347383024e1802a2ae81fa1f787e253480b24db937a2768a8a2d38c124d880d621f97a24d38d7a0b48a464da9a5a18483c102cc3020c280b20a7935e4e683c24c483422cc9a5a0c4938d0c2dec21c493590a7d35e4e687fa2ae8c120a786124e3429f4df80d62a283020308ade07c87124d5a07a20c812e5ff41fb4dd81fa4ea427320985cd098c81e2798aba2dd89ba5f48b5636282f660f8e4a70d896a81f41fb0c0938600a81fa0f093127739a5a4df9a364e341fb00a81fa1c9934507ece36070c7124d540d33048029031c302034884d02fcd8a29e8e4a03186fa36d88c62e99eb102ccdd24d740ab26487b100ac0be2f4801200a922202a895e58740ab2f4801202f802a48895fe39392ce1e989f62a289d202c95ee6e080aa4fe8d2a37c952d02cc27e00482ca02c833a4fe40ab2a289da02f8bd2004962e2d395fe00a92221e99b822ad93fa0ce8f320b381fa09c9a0637d87da0338e923e9813207080a9073c33a02c414327d801209f8cd102fcbd200496322f4801200a8c8239389d270e944e1f196021e992d209f81420c291267b58f9202f94e607395b61f68261073c9da004833e3748c8e17e81ce4ff40bf09f9ed63e78f72004817602f8ae20ce89424ff8986073c1ce58441436e0830d02fc87e02ac27e1819c0e0dc402b00a812258a402b048802a58c40430c6a23d00ac12200a87a60109c3a41083b64dd96024ff89ba16340570ce8b05010cd6e2d3812200a87a602a804202f93760db960256d962257c91260158dd20cf89da26893fe0658e8627e9cce584904e3a489ba37f9c423ed8cb21d9838502fc0aa048802a2af81ea1e987da539819a4dd8746580962257c912626880564ff8e860ce8b062169612560826e26e8a3673d4057892874a01589ba06980ce02f40434dd9602588804254c40ab048802a1e9937658097d22718af289293fe3a1a05a584402b048814258b80aa56c8dd24b395fe07a87a64dc816e0cf9cce3a48e9a3a78ea62e78e760a7802a57b9016035944e70e92ce2a795fe4dc8b3a1e987de26e960e26f8bfe1aca0e90a7d3722d392ce0a79d0e513429f05b8b3a27686062b985fa21e892e5839bf2761a0f1050c1224b4812202a87a61f8850a58c93761f195b65808dd20cf816e7338e923a68e9e3ce8b9e39d8f720f8944e70e898227189ba0c2838e0a7891a8a09c66356814222084610f8d3760cf89da181901617e887a0c2838e2ad90490a7c0d683b40ab048962a04892d2) (ReplayFast.packedGroup 6 0x129c4a614d85526db44a76b385466a344931a39a81122c7be4dd448729d8a5a36f807511fc24629e8b7e0e59c150e7c47e19e839d11fd93a194992d11dcc066f744730e280f9118c462196971d118c65219f9775113c2468668755111ca0e2d0443774a8025109d14e00490ad0eec3ba32d442354c80124d14247454801242c4103040824508ad5fa004938103dd3b20049305016c24208a805a03d441f10785361549a1d107d9c615199dd074c54e15a8525040c1d204043bb0ee8672193994d0e8cbbe361a2410b8cb521f59c6103ed29a371403f03e82e1008c03e008819225341bf06f83a25eb84b667643cf06c83cd0e8c1be127849a5ef439f19599c90d7c596164841e13d433300b869d0a8cfce3a38fca1d78fc6710833a09f82ce752a2660d9421b89a9c1a3b440ef0869e9203b421b086801256d40ef004914e03b423f0a18dad03bcb6603b807504bde063a2818103bd0762d980ee0e8812e2b28b2e004823e489943e5c481a6584899a0a882a62b3891a0cc8f663da8f7e3f2895628b9de90ccc91a05b83868a0894a21e8c9a2888cf63528ebd0a8c0122d983a204b9712584899a54c9f660a1844508fc0ee2d983a24ef812d03bc12e2b2a19a41d808608682de00495b6188834e20983fe03b82a22938f961088381086c21a1d38b660e880864438009086cb661d383a20cc823e2d994d281082190ccc23e2d9874e0e894d201d423f2d9874e08f83a10c2dec68a3423f08f8a923688b660cf80125888076276833225d830a102960277a8fc67cd96128748dce5ea430b08f8da22d98086002a16a0cc897600496222a4833e1a48fca3f38c5a3ce960223b9eba3b4896e09b83090cccb6601d80125888086002812e427960243889ae44981a20d79de108fcb66021800a85a812e004839a454823d0c2cd260e742630cc8595096c2de0ec8eca2d8826280882590bdda461b49a2d04bc2f60c2812d09cc1ca09c42f72d982f656f830a2d983a3004834a002910a0d0c7b656d430b0d08b660f484268a6830a106839a1c783a10c2c4260c2866a110430b0e8842610d8309109cb6601d8b6600492d24898ace8808fca3169cfa2818425111dcfa777434318083422d980750d0dd060d04443004962110dcd8209f8dae3a0840b00495f10d0c3a20d0840a109d4d27d9441b0049581102c01245390762d9827e2b38dae3138ac227393363418ca62934343021834239684090d0cb6601d8b660d0840b00494e60218b66002840700487ba56d40432ac8041087c986087419b26381990fec48635d43f30238425085ca6208543e322883f90eec66e12940a712d80a50ebcde613f439f021a0b50e1cd7e182438302186c90dcc0861af436302186b90d6c0861fa434b02187dd0c4c08611041bb06e8219098c2e622d425b5738851085ca4a3714027078802677f40ef3798501021c02a07e80ee021821358c80124ea4087388821603b802a1e9808608487da04c80764dd93fe0ce841a5609bd23ab875e0964213453915208580ee00a87e208f8075021c21603b802a09887da0d393be188971250f882604c9376489838e069816a266807645482de4539e020a8808647f8212588426303b802a01d9376098922656d833e1e994d258896e65804263453915208580ee00aa22a01d421738880ee00a80764b4831256082d24dd8a961e9826206b93fe0dc833a6f483825889c4209b8d522ab8fc647d96022bc82162ea933a0e3426300a826256d834356f8a7641742634b493761e981823498d52098431303b802a01d87a636292d24dd83424ff831256d86162068f610c4ce420c443434dd92d24539152362802a1e982f638d96fa18695b62be834a005888a588960209fa02a36b8d263fc95f10c4da66588423f781879608f430f55e80124d442ff00a8a1d0b0d3160049401021c2de35482aa53591fe0c38086780423f2b2a19a060a1be33d41434fd80124c340ef050802a08f80ed039cd82060a14a3539cf21248e0203941430bf902205080ee00482fe0c4926a1f6935e4c483420b387f619a939a7a382c24df899e4e1431374182ff03b80d300480d103bc0ee408a0e24b482fe0c4430f0fc83e61b142ff03b8d820bf818273c8d423539a0a33b882a77d912a03942ff03b92d219a818234993761e982630cf8f5a58840ef03b9629096e12a58040ef00a80ee07ec23e58940ef3898a9203b81fa04c83161f6937656d825a8389581096dd260b5880a7108bca3f196022698baa4899f5258440ef00a80ee00493a238980ef03b802a58940ef07e94e620b883e1e98a924dd95b62cb833e096835a03b838e489899a2da8fca1d79cce580425b00a92d253c840908fc0124e841fb14281437a487e1036c9aa26995e1034c02a2fc40bf2aa863500ccaf6339402b07e839a00c801203494e600a87a603680be0c0825a08f40bf0de8012327944e0c292d22dc80260048f3202f87ee45395f212489c64cd40db03681420c540db00c8012)) (q (ReplayFast.packedGroup 6 0x389ce5af81ea011834a1d38cf200983f601c856200a80a204983c608c8049049c1be17a8f023be9c76725840267d83de61a404b0218426147854a0d2860a0fd807200a857617284d203f84ee119804a39a40ff00a907201d40a3273842633c851e152834a18283f601c802a7fd822e09085ca028810e02fd89241e40a3021842600a82ba7e0845213b804b0e18075011c42633c851e152834a18280260fd8072158802a0119ff602881ea273822e09085ca615851e0128cf20fd8072109802a67499e26709cd601d806a11a84fe2ab813636d8a0e40f40a30f298562b380ae287805b05b9225012d6be23e817e28283e1011ccf214783f601c856200a804a27396be011404b0f297ae67899c261581be2ca40470d2874e33c83f601c856200a81ea27380460129c963be80ae17b404b0f784de31a9895011d7c669c9a6a2368c4d003c02606883f601c856200a80460d2874e012828a01680a20f183ca0c681ea00380be6229a6e0f784ae1e640bf12685ea3c08efa71d9c961009b360f798e9028c0720688d36101405b1019a8a1949b41012c07206899961014047011851e1099f4e13b834a109802a12c9e1601d4047147854a109944612d82960d2402700980ee109802a147836a28740271588426016802603f81ca093402701682de00980462268b6201c8562109802a050834a2d0834e0128f4a5c481d6049815a0ff80a204180bd056c34e2d889f274a9cde1e09ef5049c02a2d0834a0fd80720218426101831e152851e24a84ce2ef82568649bce118815902fc02600a805a01c81a201181420d29712275804a07781a63d2840602180ce0cc8dde04980be66590fa16ea1c60ba85f1050c8260d240bf524948652b8ade528405b0118026016834a0fd8086209834e02fa1923019bde37887a1016c04606883f601c8086109802a0d282ba209834e56f804a173805a33c84d5016c34a209802a0129f2a1018086090999609c847612140470d289e60098b620fd8426209834e011943e0b797122ac81de0568bbe37888c634687a1011c34e20980260de81a20fd8086109802a4e796fa0118a5a0c3851e0169f4a7e687a23448ebe1738142078839627582f5016c02a209834e4e782f201196fa0fd856202184262bc8af61e89f9a02f85ce17083a6012816233c96aa016824902fc02a209834e4e781a201c840607281e20e589d6693867e67540270978aaa279834a0d388262d883f60218426009943e0b782a61838af61e8815a18b863202f415b147833613b40bf10983fe7e680bd009c51e1528aaa279834a0d388262d883f61588086109802a4e796fa0118a7229d82f205680262bd87a27e682b202f847e06342b32aa82b2282807e24240272aa834e2098b621099f4a1339e3a33585ce009903a1698cd9097c34a0d388262d88086109802a2d0854a147860e4e796fa01182ba2968a720bc815a1338bbe8648611056dbf6209892a006815a097908a012461301c8086101863e2b4460f6fd851e152834e2098b620fd8086109943e0b78ac6075892a1338bbe3358ede17c84e62c2a18e1e8427333793ad050c02a0d2827205041a30688d31182c4b620a41a33388cde31c8426335851e13b842600a807602b8ace13d83860688a022b08db634985090bfe1961bc40d303480120bf40d303490c60d245fb043810117dcc7e1b045f310983f686184ed178c9ce8474407021840654c430b246893e3268309169caae3708a12242440700480864d1415710185a503fc3b203f8155171ccde33f45bf28780ee58941170d282b604545a74dd87ae4d7450b00a80ae02187a6287962654c80ee0a193fe7b89c0e788444f142877904cc44e04c41d314281d1008c02204c42630988131018c50a01843db0f68131166c50a60a425f0978131165c50a7bf43f314283f10ebc3ae04c4037142803506ac1aa04c459384281310eac3aa04c44ff13f8131163d72204c458b142a1610ddc50a0dd45871428f4105ec17a04c44ef13b8131160c50a6b5457f1428c51135c4d604c4577856813115ce0ca04c4187061813115bc50a7ba456b6fe8131159c57e04c440f1038131158c58204c455b15d8131155c57204c44f313c813110bc50a10b454b3298131067c50a067451f32a81310d6c50a0d644fb13e81310b8cdd20b8424709181310c1c98621f8b3227680c27008f663db97f62e783067b5450f1928fbe3a181b239b854671a4003000851e144850e5c5451f5d8851e5c2453b1989a7d107dbaa6ac853e6d3435f1079a3e673853e6834247091835d039c246039418f091818d097c2460974527091953d148c24629345070919d1906ac24606a436b09183690a9c2460a94503091889513fc2461e544f70918ef10ffc2460ff44ef091875513ac24630640ff09180fd138c24687644d7091a1c9133c2465b0418709181850d5c2460d544c30918f9512dc2465f944b30919c2912ac24670b44a70918bd5013c24601344831299ab61209b51) (ReplayFast.packedGroup 6 0x5c3839a4dd9c6e3e49c4231689820a983160ce8e4e4898a3e1d89e661fb8cb22de82d656042a72af9c6e3e48f7e260802a1ff95b61ed870a5e095824589da622b8cb225496010a7d70e0e68b3e0a798125c3839a54c870a56082a60aacb720e342a72798aa60a7916222b8d9a0c5843248993760ce89820bba0750a7d5320a5c7324b441db26381d902cc16e2ce96d27b5887e02c428b2819c0e0d942230f983ee14b41e312f9ff1045c41e045854614d9ac9076cb3a05b86e6192826e3d986e904dc1e207640df2af9cf502ac0aa04d91b20888012037884d09dc3ba0d8842109cd392474898e4e241af06b9631099c0120469329097caca14842570dc8421029c3ca029947d093c9a62b342430909229091cc8a31c852d090c242489801238891c5090c12648942333228cf508bd5821c792d107bd2ca0049265078cf1a14585426c841df31c86c1076cf1a14498a9072d8ae07298d5075c4ba44141cf0e0867610841cb14498bd03cc0f212c41c311e9c9106ac15e31e852d02dcb3e02d41a32a78305063c9960f340f32f080f1061c54a0eb417f26387c105ec02a0ea411b37b811a3048121046cdee048801205e937e70e89ba2a98b3e049811a4e3817e0c5981249a81c205e8aa65e8417f22c8012201829d05ec0124df811a37b8122004939a04989a221f817e05e838d05fca8221f81260608d263b48f9e05888e505ecaba00a89ba7538af27b48a6e4459135058cf9e3dc8f923df887e2cca0fe07b85fd049c012473802a05e8aba53d89d23939cc670e88122c880124e190ae49a83164e3939a246880627682e24d781627d3a10e340903631c8ebe13d86c20498db635884760544163004939a4e181ce04fa1367a08986058417b37b8121058c8626d8415b11280f23b784ee071852d02ec4ee09140430aa80ba2cf8abe062804282b836273da251054caf6403414b410962102ac1ea04d801202a40f32ef8ba603c4143050848a4d1414300487ca54c413f102937d04ee0e24d541370d1880d04cc0124734127130861d046c0124e141170459b69043c11a049810e5f2412714f85465f3411b60297da14d9821045c5526a2410f15497f9041c02a67f854d02ecd4678a40a703b931d013c3561e740470e285f500fc34a0b98d8a011803e1d4404700382e6362876e021801e2b2807e00a83ca011804e2c08071013c2e6003876e011832e03883120138a7a099881a60e407f7128d6a0cb404f0b982fe1db800e10980e21158185011c236038403f1e0862a3458d8a0b984120bf876e2b280861099e2e3b69be602e807e28386a6352804e00f845a345800e10980a500fcb1e1398926129402f7e68a6a82e401f0078c16003803e33d8d062608d2602184264a18ebe34f840600a80ae28082827779625007c03e00b81060038cf6131803a0078046843819216880e1041c4d20218406376839e79d9f99011c03e0079dd213184d20038d0633d85a205e403f00b8d2600a902200f82da3c2829a1428a0100fc02e2b2803e109810e041811a103804e0118115046caca00f800e1098119041c42606a855a13481067c4814a045410f00b8aca00f800e109802a043855a0618e327e1411b13480e2041804e13e8349043c02e003808600a834a358859215c840e0ca842617e810e0af8d3e2758ecd045c34a13e802a2d68ce224881da15a90ba058877629c8a5e05484463c2410f707811a0b6875a783402f00a83c6434808600a83c60f2810e134840e47f8c16003842600b82be34f84e1029cafe129402f0d2874e021810e134840e47fa1f2305855a0ad870e07a8aca0c0846a368800e00b83520a68d660e88d12343811616d85b27e4828a77b88c6392813204996ca5b896de5b580a65a841335e1974e5bb97721ea96c5049c12604f84da7258efa17a96ea5ad87e65da41275d5974209d96b1047c4061c880ff1cb92d1034c496601404b132804901ccd2e01c40a3101802a0f2839d01cc0d24c7405b0e78405011c3560d2402714784266f78d167328aae04c400f003851e1528086109802633784b6182a0e218e8e05009c02a021800e01d851e10984fe37181822ab9bdd003c0460038cf2147854a00983f601c8562109840600a834a18280762b380ae28784fe03f83c64b491ca09e9932612993664b9946650849e73540470038cf2147854a109802a011834a182805a01d84fe781405b00a842633c851e152834a1828ace28780ae009811e15883c6028805a617411f33c8072109802a01d8da213f80fe0f19a1a5ed99c63259a2103fc02a7818075012df2641e40470038cf2147854a00983f6021842600a834a18280460f2804a7fd812615d85ca03f845213b807613f9e060e182b903fc07e04780fe1194127109834a0038cf20fd802a00980460f2804a7fd807e0d5851e152860a01c80be13185b211484b21e8404b021842633c851e152834a182807200a81be012807641e84fe78184520ae838613b404b06f8139011c51e)))) (q (q (q (ReplayFast.packedGroup 6 0x36c0da6b49a7a2f984de2e68c49036dfe269c8be671540af69a9fe26b140ab0cb9a8e6989a9631a8c221378ef63ff8c5631288ca2f9885e6a140a3005803a00d8d620cb842613f9e06147846a1088da233c8ebe0e182ba80280a202a834a652847614e40ab2188282179995a658995e3c088d221240a319786861a280a221885e63c09c7610099926f799b9028d98611d997500ec01604781423588035001cbea7158fea3fb9c963b19fda0019d2d005c0160d4803a036802a0598d0626080aa4a1842202b8a1e280828658980ee29f8b4602840db358810902ac01633d838606d818100ec0160d484262ae803a2cf97d228581c60e184e1025c0f609980d9009d45200940470498211009d4f603880aa0b7819e0938281005c352005842613f9331006c11a08440170d483d6159851e10984fe4a18046401a0a2005801a020807e02b8a1e00d962603b802661f95c609083ca07940274a18ace828809640183d61088c4e08f8a022ab8a16510802605440477819286108842601f80ae2878ace011803609e80f258983c64ff814a0b3824217895f236b805228087ee06b8386056435300b8355012d286012890d03cc82635880f20d44357050807d00fc54a00f410b00d807d02fc00202f400f003810900fc00e00f41cb00381c9088c00e08841370038135091c00e09141ab00381a9043c00e043415b003815902ec00e02e41530038151013c00e013411700381150d4c00e163402300380210d3c00e120434b0038491074c00e074426300382610d1c00e128405f003805d0d0c00e11b43370038ae90ccc00e6d9432f003855d0cac00e12a432700398cd0c8c00e6c8431f0039b490c6c00e66a43130039b7d0c3c00e654430700397150c0c00e62142ff00399cd0bdc00e61342f3003996d0bac00e64f42e70039b790b8c00e65e42df00397a50b6c00e6dd42bf00399a10adc00e6ce42b30039b510a7c00e6a0429b0039b4d09dc00e634425b003978d095c00e6ac4233003981907dc00e66941e30039aed073c00e62d419f00397f9064c00e64041870039b25051c00e5fc41332af832504bc00e1b8827503acdd603a40e304c9225036d1e61ca931d01ed5f648795fe4fa95e223a92c1002c0e200280da48940670199d2d002c00e002800e6d59ec66ef80da01e982207d820264898da0038146064808e16b852d01ec00e061807a04b9b5603689c66ec99fe7e590a6098992212f9b0221983f9061c00e6d59ec66ef98da14c81f216b992104bc00e6d59baa08298da07f99220839f96608411f003852d041c00e70e8009024c09206740cb00380c9038c00e2199b55036c00e34180cb2748009022c08207884be2e9842d000c00e301856e00085f61574003003808a15b8c06018800203680ca1b0970631d858a67f89d211140db0038c0615b8062000808a032970615f8c7616299fe0678446283a16e7de400300389ee00083ee31f84a5032cc0617d4037442842a00d40bf0038a2a09540a758980da4894087003835d01fc00e002405b0038f8d00ac532003c29e00a800e01d40474b489ea4c0401f3af84f67d084a5003c046003801d011c02a02b804600a85bd011c2b206040370d0937500bc036109802a016844e018802e30284a631f855e8029d0e217402f016844e00d802a011855e00ba19225799fd00be03a0dd802d011c0460164073053819d016c0362fe810500dc03600ecaba00e403f08c853100ecd0a03e402f00a81cd007c02a0479079003c072060803e06080860169d1e87b835a0038aca0079f9a29a802e01f802a0c8803a7c4859100bc05a060808609683b200b40a302b93fd012c0ca012405b016807300780a201c405b0168182096803f0d6803d028c12e101405b0d28946060801e00a8aca01683227129022866835a0038d62038931a1198049016c34a02181820078d6a02f805a1018e2e2b2a19a00a80a22098dba1b59ff2215886e02940bf02181820078d6a408802a0c680bd04bc7221c09581007c1820079e0629d837e35f812e0ca9072109802a0f284ea0d6800e33d834a06184f630584c616e943d061c02a06189d5007c34a0a6831a060835a3d2801d0a6c182781834a35f8a7641c808610984d2025a1a215b8c160a6801e12c85010acc35a00742a703b9375072c1ca3b98529079c1e615e407f2b282de01f429f7a483490a5d396004961d093c0121779325065c012287811a4ea414b58982120c582ce4dd833a05287ee0658816560824e7048fc63f69c4239e9e66752838e06989b233895f215d85d21759481093c9a6580414b4dd9efa3ab875e05296260938d39052d3760ce96024dd816e0d98149094d5324dd970e0a79c3a5888d5e34a82867a8838e09487b656d829648982a666f82ba3868e6a1ff831607999290a5d5325c3839a3938295094d70e0a79c3a5889ea20e3937654c828634a8d5e00a9bae66b82ba09482a726396010a7cb725c3839a0bb95320e3829e5888d5e34a8296) (ReplayFast.packedGroup 6 0x147931a097803a0f4804285f8505010c09e74481bd00ec32e007800e047802614780222ae8521009d9fe0cb40231658021003c0260cb811e003839a0598d023378ce2048807639382ca327a00a5138a8600e813e02a8d6e0e392d2068960100ec9b6773400f00180260078d02335800e0fa8505009c32e08e8025007c01e0918d01007c03a00782462ee832e047823a08985ca1528586134846500ec11e0cb99fe152401f00982460cb9f9617285ce047801e1524027134809e0758b0e03497d5003c4c6010400b016811e002810e0538026166400b047805a0538092033800a003803a016890627399fd00ec13e235811600e8059009c236021400f0cc85460cc85366b0400b017800a003a00a041805e002800e009885d003c07201f89d2003407367f805d009c9c601f400b01799fe84380ca002805e04f80960239ca6009851a01c807a051409704f810e04588de0d3407b0c888d6061405f01f807a274805d01ec07a01780a2092407b025832e01e9ca601e813e02581ca02f80da23680f101ec07a01789ca01f40f3096851605140db0c985160c8407b025832e3038079025c05e032824a16b8d01017c0e2017809600a85ae33d4097038805e036832e1678095036c0e20a480f203681ca01f89c604f9ca602f88da080832503cc19e09685da05a81724d940bf06780be0ac40db03680f20a6820607340f3083820209d40db0678232082825902fc8da0c7400f241800e04f40b758093761f193fe02d81ea1b981da09b844200480e20de80be0f281fa2699e8a29f8fc60a89c424b49d262b187d256040bf11089da0cf80127a889c60e38fbe05f8c9a37485c658c40b77a8838d02bc1d209840ab4de92d659a82c209f887e84e402f4dd960200b92d1028ccfa16b802900bc9a200b40977c984ca027407b0778d0101bc39a08a8e26580406700d97d22bd82f9014c21a04f40471929b71010c86e027403300d93fe00d80323278e4e03890424dd970e04f833a0aa81da57f818e55c843e3668ce601082ed00ccb724dd803604f803201483c24ff838e2af80e20db970e0118296596818e47e86e66ae9575011c0e20119601014d3765c3813e393944e0aa9602393804a09f92d1012c9860c240332dc93765c3813e00c8e4e513838e580a0ce29589d22e08af63818cb2393970e00fa28e09f92cd00cc0364ff8b720e380e24dd836e5c3813e00c961e01195fd00cc13e22c9376038833a0db803606388ea00c91fa1a586e601180ce0b1826e04c81ed00cc0e22dc970e04f807a55c8eee3668031011c16e192887e3d9a0fd00fe0ce274821e2958b8232c8a3100dc04600d8b7200f970e04f962a580838e2a68b4a22c804a58891260878cb271e958235c805251592d1014c9da0b49d16181404b094842606e40474dd803f004813a004813e00d803e1c4926900fcb720e393860ed874a393904206991ce4e68ade03381621e1403700f801200d8da22fc403f0a9962500ec582021403720f987600493a500bc27e02c40270a6819e235831d007c12e1b880bd005c8c21178c41001c352109801e13f93324a18a1e0018422027801203f8012108962603b93fe4a1821258080060059d1e56081ae0b594e2014922604f81122738049007c0060059286108805a0478cf6341803a13c85aa338807e2fe89c605e9bc67c483460098095001c016007807e00b80062fe8065001c0160078036001829e01f802e2ae842210984fe36d803e70e838627184ee11484ca27480b500fc2ba11d82e219982b500dc01e01f802e2ae801654e86f611c8065001c01e01f9ec200b8aba11a80161088426368803e001866601b804601984fe1478db600da1ee11d80f232740370b98bea74b8ed63b18fc23bf81c27159cb6078831216d82d9001c03e007807e7a89ec200b8aba2d580164a1842636880a203880aa01984fe152851e36d821603c8dea00182ba1aa8036283904206a97d22c78b260e4805d001c00607d4067016811e33d8bf6098400711a8422109851e03ca1ee001831a33c82be082820e07f82f60d09f960cd40072fa800671582f23fb85563b180660bd40ab10e83c20ba40a3007807e00b8aba274828e70e80f900fc01e01f9ea200b8aba005928610980aa016832e00f830213f8d620578db637a80a253d804610e830d028c3062d580e2028820a07c825606482fe2db934102ac07e4a1842200d830e01180ae0a080aa70e40af0c3807e004811a09c926e095934a02ac9c642140a30f082fd011d28610881ea2749c3a011828100dc6aa10e94f66f1401f050803a11a8016108842636884fe152851e00d9e061d38d620cb80a2340801e02b8ef67259c763be9cba02a865e1a1840203d40af0cb80ae197868603680f672e8f023ff810a3ca99b666c800665c410b6e19b8a2fa9c5503dd97e3ca9b3d036cc021008ed63b18fc23bf9cba0368c4a2e68c221379b1d036d9823ca9b4502bc0aa02b886224480d9007c85e80288f20e1801d)) (q (ReplayFast.packedGroup 5 0x6c0e2006800a004801e589800e580816e7a8838e0e682120c5833a19286e647e81da3a48f6609b80ce58883668a089da2a192d221e91262af89c6037890256088ae5a5401b002801200796265809ea20e380e2263816e24687c60068b3e588802604f9dce27183b64b4802a2528c9a341402b0028012588960205b839a3db8f7a2e78ea61c787422818366560809e34a833e70295b5009c00a004801e58996027a8838e008c98e05b80c200b878a02c401b002801200796265809ea20e380e2263839a60497d24b4813e2a880d636c9caa3d58f7e78285fe1c7874232c81a65608fba027400f0038001005c00a0c580124b4833a327962236a8289003c00e03180e1003c016003800a0049e9202d95b5005c00a0048031003c00a004800e0199581003c036015800a00486ce5c3822e0e6400b002800e0c5801608480367738001003d376065800e4d5800a00793a25c39ea2773839a0e3938604f9042063939a00f80e1005c0164dd400b00280e20088019002d376002821200981ea04683c9009c01a0ed8001008c3be000400b000801a0ed83164dd84267a89e920e39386002935d007cb66000401b49a800e4d587124dd40170468001003c0024dda0e2006400b1fd8e4e03881b206696163ad8f8a17f813e5f489c62bda14a03a8d9613b83d9000c0027a481fa0028bf200380ee000a0e2038800a0e68bf207e8a92004841a56d93fe20282d62f280a62669f360e3400f0009e92000800e180800a2fc80120e681fa1069f522a483160e395b60b5880a2f2898a01b400f8388001002c00200290c63608e824a1987601f815610980360f19cf20398a52296809e0608d42353800e33b8f1e77d8b122c685b213880166248d0233a9c4a1a8809a04a8566275826a040400f4a1818235385063308525002d022000c076060800207e800e01d80063538ace00284f63548a023498e82014400f4538e22468400b2f1854a1384003000800a31f83ee01d80061418062002c00201d80060028cf63228cd6007400301d80060008222047800e105818235084e1003c11e00a83f201d400301d800e0608002008400f0038075008c0760018d4206d8c9a0088d522808d2601f8d02260802631d8ace830803a04f806a751816604d403b001895a35081b61a883e63538e9644080820229ff61728ede0138436210402701d800635386c1008c0760018d4235383ee3af85f633d401f0f98505003c0060cb800e008801e0478026) (ReplayFast.packedGroup 2 0xe3801a038804647e850e1798c12123401b002801200096027a8838e0038e4e32792d2588827e0128017304813d003c00e084800a00484260e6801e5899ea20e3960200689d239392d270e962209f82ca0c58c8e1cc804a56d842204f8016740816605d8afa0a39f4e35880ba1898329))) (q (ReplayFast.packedGroup 1 0x7a8838e001801e588960200880e1007caba2cf928e35497d20ab8892062a14e02b401b0c5800e36880022d9800a0048e2a3f88f065809ea2) (ReplayFast.packedGroup 0 0xe00080160028012003800200694f6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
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
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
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
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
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
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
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
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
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
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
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
  have good : Claims4 f s24818 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 53 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z906,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z906,Z906⟩,⟨Z1579,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z1579,Z1579⟩,bk49.1.2.1.1.2.2⟩,⟨⟨Z179,(zp true [25,59] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R u87 Z1083 87),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,(zp false [6,17,29] [] 0 0 (by decide)),Z1885,Z1885⟩,(R (R u120 (R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z365,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z365,Z365⟩,⟨Z1260,(R (R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u102 102) u126 126),Z1260,Z1260⟩,⟨Z2177,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z565,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨(R u28 Z1415 28),(zp false [17,20] [40] 1 0 (by decide)),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨bk109.2.1.1.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 7 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z958 u23 23),(zp true [19,21,41] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1621 u96 96),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R (zl 50 1 [51,54,58,34,18] (by decide)) u116 116)⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1109,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1109,Z1109⟩,⟨Z1965,(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u116 116),Z1965,Z1965⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z397,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z397,Z397⟩,⟨Z1305,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1305,Z1305⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(m.conC 3 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u28 Z1433 28),(zp false [20,33] [46] 0 1 (by decide)),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z995,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z995,Z995⟩,⟨Z1743,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z1743,Z1743⟩,bk113.2.2.2.1.1⟩,⟨⟨Z272,(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),Z272,Z272⟩,⟨Z1141,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1141,Z1141⟩,⟨Z2049,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u88 88) u116 116),Z2049,Z2049⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z475,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z475,Z475⟩,⟨(R u28 Z1323 28),(zp true [41,47,62] [] 0 0 (by decide)),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1499,(zp false [29,57] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨(R Z2485 u128 128),(zp false [24,29,57] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨(R u87 Z332 87),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2085 120),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) u116 116)⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1356 u92 92),(zp false [3,39] [46] 0 1 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,33,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨(R (R Z824 u78 78) u96 96),(zp true [14,25,28] [] 0 0 (by decide)),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1531,(zp false [3,17,18] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk113.1.1.2.1.1,(zp false [30,33,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z922,Z922⟩,⟨Z1588,(zp false [3,24,39] [] 0 0 (by decide)),Z1588,Z1588⟩,bk113.2.1.1.1.1⟩,⟨⟨Z185,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z185,Z185⟩,⟨Z1097,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨(R Z1889 u116 116),(zp false [6,24,29] [] 0 0 (by decide)),(R Z1889 u116 116),(R Z1889 u116 116)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z375 u16 16),(zp true [7,28,47] [] 0 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1279,Z1279⟩,⟨Z2201,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),Z2201,Z2201⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z592,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z592,Z592⟩,⟨(R u28 Z1419 28),(zp false [17,24] [40] 1 0 (by decide)),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨bk109.1.2.1.2.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 63 3 (by decide)),Z35,Z35⟩,⟨(R u87 Z969 87),(zp true [19,25,41] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 (R u28 Z1632 28) 64),(zp false [5,9,33] [] 0 0 (by decide)),(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,(zl 51 0 [50,49,59,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1113,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z2017,(zp false [9,17,29] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R Z404 u88 88),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1309 28),(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 3 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1467,(zp false [20,53] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u116 116),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z999,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z999,Z999⟩,⟨Z1756,(zp false [5,17,53] [] 0 0 (by decide)),Z1756,Z1756⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1145 u88 88),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2054,(zp false [9,24,33] [] 0 0 (by decide)),Z2054,Z2054⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z484,(zp true [11,25,26] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1338,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1338,Z1338⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 13 0 (by decide))⟩,⟨⟨Z752,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨Z1513,(zp false [3,5,33] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk49.1.1.1.1.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [14,47] [32] 0 1 (by decide)),Z158,Z158⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1849,(zp false [5,29,39] [] 0 0 (by decide)),Z1849,Z1849⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨(R u87 Z336 87),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2095 120),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u28 Z1361 28),(zp false [5,20] [40] 1 0 (by decide)),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [17,51,54] [] 0 0 (by decide)) u116 116),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R Z1541 u62 62),(zp false [3,17,39] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,bk113.1.2.1.1.2.1,(zb 47 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 57 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z929,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z929,Z929⟩,⟨Z1611,(zp false [3,29,53] [] 0 0 (by decide)),Z1611,Z1611⟩,bk49.2.1.2.1.2.1⟩,⟨⟨Z189,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z189,Z189⟩,⟨Z1101,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1101,Z1101⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z381,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z381,Z381⟩,⟨Z1286,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1286,Z1286⟩,⟨Z2205,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),Z2205,Z2205⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R Z612 u92 92),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1424 28),(zp false [18,20] [40] 1 0 (by decide)),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2329,(zp false [20,29,33] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [7,26] [32] 0 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z982,(zp true [19,26,62] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u64 Z1640 64),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z244,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z244,Z244⟩,⟨Z1127,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨Z2029,(R (zp false [9,17,51] [] 0 0 (by decide)) u116 116),Z2029,Z2029⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1313,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1313,Z1313⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1489,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1489,Z1489⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z87,Z87⟩,⟨(R u28 Z1003 28),(zp true [19,38,47] [] 0 0 (by decide)),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1780 u102 102),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1187 87),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(zp false [9,29,39] [] 0 0 (by decide)),Z2062,Z2062⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z499,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1342,(zp false [3,5] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨bk43.2.2.1.1.1,(zp false [17,24,30] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 13 4 (by decide))⟩,⟨⟨Z773,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z773,Z773⟩,⟨Z1518,(zp false [3,6,39] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u49 Z2505 49),(zp false [29,33,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨Z162,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z162,Z162⟩,⟨(R Z1065 u23 23),(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1858,(zp false [5,29,57] [] 0 0 (by decide)),Z1858,Z1858⟩,(R u120 (R u87 (zu 54 1 [55,38,22] (by decide)) 87) 120)⟩,⟨⟨(R u87 Z346 87),(zp true [7,19,25] [] 0 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1222 u23 23),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1397,(zp false [5,54] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨bk45.1.2.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(zp false [3,18,29] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,bk49.1.2.2.1.1,(zb 48 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z933,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z933,Z933⟩,⟨(R u87 Z1615 87),(R (zp false [3,39,51] [] 0 0 (by decide)) u116 116),(R u87 Z1615 87),(R u87 Z1615 87)⟩,bk113.2.1.1.2.1⟩,⟨⟨Z193,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z193,Z193⟩,⟨Z1105,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1105,Z1105⟩,⟨Z1947,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z1947,Z1947⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z388,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z388,Z388⟩,⟨Z1299,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1299,Z1299⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u28 Z1429 28),(zp false [20,29] [40] 1 0 (by decide)),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨bk45.2.1.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u28 Z991 28),(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.2.2.1.2.1⟩,⟨⟨Z263,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z263,Z263⟩,⟨Z1131,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1131,Z1131⟩,⟨Z2044,(zp false [9,20,33] [] 0 0 (by decide)),Z2044,Z2044⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z463,(zp true [11,14,26] [] 0 0 (by decide)),Z463,Z463⟩,⟨(R u28 Z1319 28),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,20,51] [] 0 0 (by decide)) u116 116),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 7 1 (by decide))⟩,⟨⟨Z696,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z696,Z696⟩,⟨Z1495,(R (R (zp false [23,51] [46] 0 1 (by decide)) u88 88) u116 116),Z1495,Z1495⟩,⟨Z2479,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u88 88) u116 116),Z2479,Z2479⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u28 Z1007 28),(zp true [19,41,59] [] 0 0 (by decide)),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z309,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z309,Z309⟩,⟨(R u87 Z1191 87),(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2081 120),(R (zp false [9,33,51] [] 0 0 (by decide)) u116 116),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u64 (R u28 (zu 59 0 [63,51,27] (by decide)) 28) 64)⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,(zp false [3,20] [46] 0 1 (by decide)),Z1352,Z1352⟩,⟨bk107.2.1.2.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨Z808,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z808,Z808⟩,⟨Z1522,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1522,Z1522⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),Z172,Z172⟩,⟨(R u87 Z1071 87),(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1864,(R (zp false [5,51,57] [] 0 0 (by decide)) u116 116),Z1864,Z1864⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨Z356,(zp true [7,21,26] [] 0 0 (by decide)),Z356,Z356⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,41,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1410 u92 92),(zp false [9,20] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1573,(zp false [3,20,29] [] 0 0 (by decide)),Z1573,Z1573⟩,bk49.1.2.2.1.2.2,(zb 51 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 53 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z907,(zp true [14,35,59] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1582,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u88 88) u116 116),Z1582,Z1582⟩,bk113.1.2.2.2.2.1⟩,⟨⟨Z181,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z181,Z181⟩,⟨Z1093,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1093,Z1093⟩,⟨(R Z1886 u116 116),(zp false [6,18,29] [] 0 0 (by decide)),(R Z1886 u116 116),(R Z1886 u116 116)⟩,(R (R u120 (R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z366,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨Z1275,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1275,Z1275⟩,⟨Z2178,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z567,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z567,Z567⟩,⟨(R u28 Z1416 28),(zp false [17,20] [46] 0 1 (by decide)),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 62 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z959 u23 23),(zp true [19,21,59] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u28 Z1626 28),(zp false [5,6,29] [] 0 0 (by decide)),(R u28 Z1626 28),(R u28 Z1626 28)⟩,(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1110,(R (zp true [25,37,62] [] 0 0 (by decide)) u102 102),Z1110,Z1110⟩,⟨Z1966,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z1966,Z1966⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1306,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1306,Z1306⟩,⟨(R u43 Z2225 43),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 0 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u28 Z1435 28),(zp false [20,39] [40] 1 0 (by decide)),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [23,24,51] [] 0 0 (by decide)) u88 88) u116 116),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z996,(zp true [19,35,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1744,(zp false [5,17,29] [] 0 0 (by decide)),Z1744,Z1744⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z276,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z276,Z276⟩,⟨(R Z1142 u88 88),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2050,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z2050,Z2050⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z478,(zp true [11,19,47] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1324,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1324,Z1324⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u102 102) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(R (zp false [51,53] [46] 0 1 (by decide)) u116 116),Z1503,Z1503⟩,⟨(R Z2486 u128 128),(R (zp false [24,33,51] [] 0 0 (by decide)) u116 116),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1833,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z1833,Z1833⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z333,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z333,Z333⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [28,38,59] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u120 Z2092 120),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R (R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u116 116) u128 128)⟩,⟨⟨Z512,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z512,Z512⟩,⟨(R Z1357 u92 92),(R (zp false [3,51] [46] 0 1 (by decide)) u116 116),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,33,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1533,(zp false [3,17,20] [] 0 0 (by decide)),Z1533,Z1533⟩,bk113.1.2.1.1.1,(zb 47 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 54 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z924,(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z924,Z924⟩,⟨Z1591,(zp false [3,29,33] [] 0 0 (by decide)),Z1591,Z1591⟩,bk113.1.2.2.2.2.2⟩,⟨⟨Z186,(zp true [26,41] [32] 0 1 (by decide)),Z186,Z186⟩,⟨Z1098,(R (zp true [25,28,37] [] 0 0 (by decide)) u102 102),Z1098,Z1098⟩,⟨Z1890,(zp false [6,29,33] [] 0 0 (by decide)),Z1890,Z1890⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z377 u16 16),(zp true [7,28,59] [] 0 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1281,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1281,Z1281⟩,⟨Z2202,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Z2202,Z2202⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z593,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨(R u28 Z1420 28),(zp false [17,29] [40] 1 0 (by decide)),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u88 88) u116 116),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [7,11] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u87 Z979 87),(zp true [19,25,59] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1634 64),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1114,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1114,Z1114⟩,⟨Z2018,(zp false [9,17,30] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R Z405 u88 88),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u28 Z1310 28),(R (R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨bk107.2.1.1.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1468,(zp false [20,53] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u28 Z1000 28),(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1772,(zp false [5,17,54] [] 0 0 (by decide)),Z1772,Z1772⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R Z296 u102 102),(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1147 u88 88),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2056,(zp false [9,24,39] [] 0 0 (by decide)),Z2056,Z2056⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z488,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z488,Z488⟩,⟨Z1339,(zp true [47,59,62] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 13 1 (by decide))⟩,⟨⟨Z755,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨Z1514,(zp false [3,5,39] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk49.1.1.1.1.1,(zp false [29,33,39] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [14,59] [16] 0 0 (by decide)),Z159,Z159⟩,⟨Z1042,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨Z1850,(R (zp false [5,29,51] [] 0 0 (by decide)) u116 116),Z1850,Z1850⟩,(R u120 (R u87 (zu 54 1 [55,50,22] (by decide)) 87) 120)⟩,⟨⟨(R u87 Z340 87),(zp true [7,14,59] [] 0 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1213,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1213,Z1213⟩,⟨(R Z2097 u102 102),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u28 Z1362 28),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨bk45.1.2.2.1.1,(R (zp false [17,51,57] [] 0 0 (by decide)) u116 116),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1545 u62 62),(R (zp false [3,17,51] [] 0 0 (by decide)) u116 116),(R Z1545 u62 62),(R Z1545 u62 62)⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 57 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z930,(zp true [14,38,62] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R u87 Z1612 87),(zp false [3,29,54] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Z190,(zp true [26,62] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1102,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨bk109.1.2.1.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z383,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z383,Z383⟩,⟨Z1287,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1287,Z1287⟩,⟨Z2206,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),Z2206,Z2206⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z613,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z613,Z613⟩,⟨(R u28 Z1425 28),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨bk45.2.2.1.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z986,(zp true [19,28,47] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z247,(R (R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u102 102) u126 126),Z247,Z247⟩,⟨Z1128,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨Z2032,(zp false [9,17,57] [] 0 0 (by decide)),Z2032,Z2032⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1315,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),Z1315,Z1315⟩,⟨bk107.1.2.2.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1490,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1490,Z1490⟩,⟨Z2435,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z2435,Z2435⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u28 Z1004 28),(zp true [19,38,59] [] 0 0 (by decide)),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1781,(zp false [5,20,29] [] 0 0 (by decide)),Z1781,Z1781⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨Z300,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z300,Z300⟩,⟨(R u87 Z1188 87),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,(R (zp false [9,29,51] [] 0 0 (by decide)) u116 116),Z2064,Z2064⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z500,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z500,Z500⟩,⟨Z1343,(zp false [3,9] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 13 5 (by decide))⟩,⟨⟨Z774,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z774,Z774⟩,⟨Z1519,(zp false [3,9,29] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.1.2.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u116 116),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [14,62] [16] 1 0 (by decide)),Z164,Z164⟩,⟨Z1067,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1067,Z1067⟩,⟨Z1859,(zp false [5,30,39] [] 0 0 (by decide)),Z1859,Z1859⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨Z348,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z348,Z348⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk109.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1407 u92 92),(zp false [6,20] [40] 1 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,28,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1570 u78 78) u126 126),(zp false [3,18,39] [] 0 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,bk49.1.2.1.2.2.1,(zb 48 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 8 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z934,(zp true [14,59,62] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R u87 Z1616 87),(zp false [3,39,53] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z194,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z194,Z194⟩,⟨Z1106,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1106,Z1106⟩,⟨Z1956,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1956,Z1956⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z390,(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z390,Z390⟩,⟨Z1301,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1301,Z1301⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 0 1 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u28 Z1430 28),(zp false [20,29] [46] 0 1 (by decide)),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨bk45.2.1.2.1.2.2,(zp false [20,33,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z992,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z267,(zp true [41,59] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1138,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1138,Z1138⟩,⟨Z2046,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z2046,Z2046⟩,bk43.2.2.2.2.2.2⟩,⟨⟨Z466,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z466,Z466⟩,⟨(R u28 Z1320 28),(zp true [38,59,62] [] 0 0 (by decide)),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,20,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u96 96) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1496,(zp false [24,57] [40] 1 0 (by decide)),Z1496,Z1496⟩,⟨(R Z2482 u128 128),(zp false [24,29,30] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1008,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1008,Z1008⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨(R Z323 u23 23),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2082,(zp false [9,33,54] [] 0 0 (by decide)),Z2082,Z2082⟩,(R (R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116) u128 128)⟩,⟨⟨(R Z507 u78 78),(zp true [11,28,47] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1353,Z1353⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z810,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z810,Z810⟩,⟨Z1525,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1525,Z1525⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z173,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z173,Z173⟩,⟨(R u87 Z1072 87),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1876,(zp false [6,9,29] [] 0 0 (by decide)),Z1876,Z1876⟩,(R (R u120 (R (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z359,(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),Z359,Z359⟩,⟨(R Z1227 u56 56),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2155,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1411 u92 92),(zp false [9,33] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.2.1.1.1.1,(zp false [18,29,33] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z883,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z883,Z883⟩,⟨Z1575,(zp false [3,20,39] [] 0 0 (by decide)),Z1575,Z1575⟩,bk49.1.2.2.1.2.1,(zb 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 53 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z920,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z920,Z920⟩,⟨Z1584,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z1584,Z1584⟩,bk113.1.2.2.2.1⟩,⟨⟨Z182,(zp true [26,28] [32] 0 1 (by decide)),Z182,Z182⟩,⟨Z1095,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1887 u116 116),(zp false [6,20,29] [] 0 0 (by decide)),(R Z1887 u116 116),(R Z1887 u116 116)⟩,bk49.2.2.2.1.1⟩,⟨⟨Z369,(zp true [7,26,62] [] 0 0 (by decide)),Z369,Z369⟩,⟨Z1276,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1276,Z1276⟩,⟨Z2199,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z2199,Z2199⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R u28 Z579 28),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1417 28),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨bk109.1.2.2.1.1,(zp false [18,29,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 6 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u87 Z967 87),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u64 Z1629 64),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1111,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨Z1967,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z1967,Z1967⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R Z402 u88 88),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1307,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u28 Z1439 28),(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u28 Z997 28),(zp true [19,35,59] [] 0 0 (by decide)),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1754,(zp false [5,17,39] [] 0 0 (by decide)),Z1754,Z1754⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z285,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z285,Z285⟩,⟨(R Z1143 u88 88),(zp true [26,35,62] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2051,(zp false [9,24,29] [] 0 0 (by decide)),Z2051,Z2051⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z480,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z480,Z480⟩,⟨Z1325,(zp true [41,59,62] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk43.2.1.2.1.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1509,Z1509⟩,⟨bk49.1.1.1.1.2.2,(zp false [24,33,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1038 u88 88) u116 116),(zp true [21,25,26] [] 0 0 (by decide)),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1837,(zp false [5,29,30] [] 0 0 (by decide)),Z1837,Z1837⟩,(R u120 (R u87 (zu 54 1 [55,52,22] (by decide)) 87) 120)⟩,⟨⟨(R u87 Z334 87),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2093,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,(R (R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u116 116) u128 128)⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1359 u92 92),(zp false [5,6] [46] 0 1 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 17 2 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u96 96),(zp true [14,26,28] [] 0 0 (by decide)),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1536,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1536,Z1536⟩,bk113.1.1.2.2.2.2,(zb 47 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 9 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z926,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z926,Z926⟩,⟨(R u87 Z1609 87),(zp false [3,29,39] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,bk113.1.2.1.2.1⟩,⟨⟨Z187,(zp true [26,47] [16] 1 0 (by decide)),Z187,Z187⟩,⟨Z1099,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1099,Z1099⟩,⟨bk45.1.1.2.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z379 u16 16),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1283,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1283,Z1283⟩,⟨Z2203,(R (R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88) u116 116),Z2203,Z2203⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z602,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨(R u28 Z1421 28),(zp false [17,29] [46] 0 1 (by decide)),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨bk109.2.1.2.1.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u87 Z980 87),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u28 Z1636 28),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u28 Z1636 28),(R u28 Z1636 28)⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.2.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1115,(zp true [25,47,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2020,(zp false [9,17,33] [] 0 0 (by decide)),Z2020,Z2020⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u28 Z1311 28),(R (R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 3 5 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1471,(zp false [20,54] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1001,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1001,Z1001⟩,⟨(R Z1778 u102 102),(zp false [5,17,57] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1185 87),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,(zp false [9,24,57] [] 0 0 (by decide)),Z2058,Z2058⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z489,(zp true [11,25,35] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1340,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1340,Z1340⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 13 2 (by decide))⟩,⟨⟨Z758,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z758,Z758⟩,⟨Z1516,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1516,Z1516⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [14,59] [32] 0 0 (by decide)),Z160,Z160⟩,⟨(R Z1063 u23 23),(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1853,(zp false [5,29,53] [] 0 0 (by decide)),Z1853,Z1853⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨(R u87 Z342 87),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1215,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1215,Z1215⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,35,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u28 Z1365 28),(zp false [5,30] [40] 0 0 (by decide)),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,26,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1550,(zp false [3,17,53] [] 0 0 (by decide)),Z1550,Z1550⟩,(m.sepC 49 (by decide)),(zb 47 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 57 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z931,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z931,Z931⟩,⟨(R u87 Z1613 87),(zp false [3,30,39] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,bk49.2.1.1.1.2.2⟩,⟨⟨Z191,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z191,Z191⟩,⟨Z1103,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),Z1103,Z1103⟩,⟨(R Z1939 u102 102),(zp false [6,39,57] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z384,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z384,Z384⟩,⟨Z1292,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1292,Z1292⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u64 (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u56 56) u62 62) 64)⟩,⟨⟨(R Z614 u92 92),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1426 28),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨bk45.2.2.1.1.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z989,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk49.2.2.1.2.1⟩,⟨⟨Z261,(R (R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u102 102) u126 126),Z261,Z261⟩,⟨Z1129,(zp true [26,28,62] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z2041,(zp false [9,18,29] [] 0 0 (by decide)),Z2041,Z2041⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z455,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z455,Z455⟩,⟨Z1316,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1316,Z1316⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,20,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 6 4 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1493,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1493,Z1493⟩,⟨(R Z2457 u16 16),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1005,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨(R Z1782 u102 102),(zp false [5,20,33] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨Z304,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z304,Z304⟩,⟨(R u87 Z1189 87),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2067,(zp false [9,29,54] [] 0 0 (by decide)),Z2067,Z2067⟩,(R u64 (R u28 (zu 59 0 [57,63,27] (by decide)) 28) 64)⟩,⟨⟨Z501,(zp true [11,26,47] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1350,(zp false [3,17] [46] 0 1 (by decide)),Z1350,Z1350⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨Z775,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z775,Z775⟩,⟨Z1520,(zp false [3,9,39] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk113.1.1.1.2.2.1,(zp false [29,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z166,(zp true [19,25] [32] 0 0 (by decide)),Z166,Z166⟩,⟨(R Z1068 u23 23),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1862,(zp false [5,33,39] [] 0 0 (by decide)),Z1862,Z1862⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87)⟩,⟨⟨Z353,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z353,Z353⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1408 u92 92),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u88 88) u116 116),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (zp false [3,18,51] [] 0 0 (by decide)) u116 116),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,bk49.1.2.1.2.1,(zb 51 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z936,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1617,(zp false [3,39,54] [] 0 0 (by decide)),Z1617,Z1617⟩,bk113.2.1.1.2.2.2⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1107,(R (zp true [25,37,41] [] 0 0 (by decide)) u102 102),Z1107,Z1107⟩,⟨Z1962,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z392,(zp true [7,38,59] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1302,(R (R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1302,Z1302⟩,⟨bk43.1.2.2.1.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u116 116),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u28 Z1431 28),(zp false [20,30] [40] 1 0 (by decide)),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨bk45.2.1.2.1.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z993,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z993,Z993⟩,⟨Z1731,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z1731,Z1731⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z268,(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),Z268,Z268⟩,⟨Z1139,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨Z2047,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2047,Z2047⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z471,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨(R u28 Z1321 28),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2241 107),(zp false [17,20,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 7 5 (by decide))⟩,⟨⟨Z724,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z724,Z724⟩,⟨Z1497,(R (zp false [29,51] [40] 1 0 (by decide)) u116 116),Z1497,Z1497⟩,⟨Z2483,(R (zp false [24,29,51] [] 0 0 (by decide)) u116 116),Z2483,Z2483⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u28 Z1009 28),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z328,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z328,Z328⟩,⟨(R u87 Z1193 87),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2083 120),(zp false [9,33,57] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u116 116) u128 128)⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u92 92),(zp false [3,30] [40] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.2.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨Z812,(zp true [14,19,62] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1527,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1527,Z1527⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u116 116),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z175,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z175,Z175⟩,⟨Z1076,(zp true [21,41,59] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1878,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1878,Z1878⟩,(R u120 (R (R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88) u116 116) 120)⟩,⟨⟨Z360,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z360,Z360⟩,⟨Z1254,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102),Z1254,Z1254⟩,⟨Z2175,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u116 116),Z2175,Z2175⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1412,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1412,Z1412⟩,⟨bk109.1.2.2.1.2,(zp false [18,29,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z904,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z904,Z904⟩,⟨Z1576,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1576,Z1576⟩,bk49.1.2.2.2.2.2,(zb 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 54 0 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z921,(zp true [14,35,62] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1585,(zp false [3,24,29] [] 0 0 (by decide)),Z1585,Z1585⟩,bk113.1.2.2.1.2.2⟩,⟨⟨Z184,(zp true [26,35] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1096,(zp true [25,26,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R Z1888 u116 116),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R Z1888 u116 116),(R Z1888 u116 116)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z372,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z372,Z372⟩,⟨Z1278,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨Z2200,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z2200,Z2200⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z587 u16 16),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1418 28),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 62 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z968 87),(zp true [19,25,38] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u28 Z1630 28),(zp false [5,9,29] [] 0 0 (by decide)),(R u28 Z1630 28),(R u28 Z1630 28)⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1112,(zp true [25,41,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1969,(zp false [9,17,24] [] 0 0 (by decide)),Z1969,Z1969⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R Z403 u88 88),(zp true [7,59,62] [] 0 0 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 Z1308 28),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1466,(R (zp false [20,51] [46] 0 1 (by decide)) u116 116),Z1466,Z1466⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u28 Z998 28),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1755,(R (zp false [5,17,51] [] 0 0 (by decide)) u116 116),Z1755,Z1755⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1144 u88 88),(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2053,(zp false [9,24,30] [] 0 0 (by decide)),Z2053,Z2053⟩,bk107.2.2.2.1.1⟩,⟨⟨Z483,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z483,Z483⟩,⟨Z1326,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1326,Z1326⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u88 88) u116 116),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z750,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z750,Z750⟩,⟨Z1510,(zp false [3,5,29] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.1.1.2.1,(zp false [29,30,33] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [14,41] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1841,(zp false [5,29,33] [] 0 0 (by decide)),Z1841,Z1841⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨Z335,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z335,Z335⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [28,38,62] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2094 120),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1360,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z1360,Z1360⟩,⟨bk45.1.2.2.2.1,(R (zp false [17,51,53] [] 0 0 (by decide)) u116 116),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨(R Z828 u96 96),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1540,(zp false [3,17,29] [] 0 0 (by decide)),Z1540,Z1540⟩,bk113.1.2.1.1.2.2,(zb 47 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 57 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z927,(zp true [14,38,59] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1610,(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),Z1610,Z1610⟩,(m.sepC 50 (by decide))⟩,⟨⟨Z188,(zp true [26,47] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1100,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),Z1100,Z1100⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z380,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z380,Z380⟩,⟨Z1284,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1284,Z1284⟩,⟨Z2204,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z2204,Z2204⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z604,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z604,Z604⟩,⟨(R u28 Z1423 28),(zp false [17,57] [40] 1 0 (by decide)),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u109 Z2328 109),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 27 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [7,14] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u87 Z981 87),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u64 (R u28 Z1638 28) 64),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,(m.sepC 52 (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1126,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1126,Z1126⟩,⟨Z2021,(zp false [9,17,39] [] 0 0 (by decide)),Z2021,Z2021⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1312,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1312,Z1312⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,18,51] [] 0 0 (by decide)) u116 116),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z688,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z688,Z688⟩,⟨Z1477,(zp false [20,57] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1002,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1002,Z1002⟩,⟨(R Z1779 u102 102),(zp false [5,18,29] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,(zp false [9,29,30] [] 0 0 (by decide)),Z2060,Z2060⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z495,(zp true [11,25,59] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1341,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1341,Z1341⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z772,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1517,(zp false [3,6,29] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk49.1.1.2.2.2.2,(zp false [29,33,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z161,Z161⟩,⟨(R Z1064 u23 23),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1856,(zp false [5,29,54] [] 0 0 (by decide)),Z1856,Z1856⟩,(R u120 (R u87 (zu 54 1 [55,62,22] (by decide)) 87) 120)⟩,⟨⟨(R u87 Z343 87),(zp true [7,14,62] [] 0 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1218,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1218,Z1218⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,35,59] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1371,(zp false [5,33] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,28,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,bk49.1.2.1.2.2.2,(zb 48 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 57 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z932,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z932,Z932⟩,⟨Z1614,(zp false [3,33,39] [] 0 0 (by decide)),Z1614,Z1614⟩,bk49.2.1.1.1.2.1⟩,⟨⟨Z192,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z192,Z192⟩,⟨Z1104,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1104,Z1104⟩,⟨Z1944,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1944,Z1944⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨Z386,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z386,Z386⟩,⟨Z1293,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1293,Z1293⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 0 0 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1427 28),(zp false [20,24] [40] 1 0 (by decide)),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨bk45.2.1.2.2.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z990,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u116 116),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.2.1.2.2.1⟩,⟨⟨Z262,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z262,Z262⟩,⟨Z1130,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1130,Z1130⟩,⟨Z2043,(zp false [9,20,29] [] 0 0 (by decide)),Z2043,Z2043⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z459,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R u28 Z1318 28),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 7 0 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1494,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z1494,Z1494⟩,⟨Z2476,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u88 88) u116 116),Z2476,Z2476⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u28 Z1006 28),(zp true [19,41,47] [] 0 0 (by decide)),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1784,(R (zp false [5,20,51] [] 0 0 (by decide)) u116 116),Z1784,Z1784⟩,(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u102 102) u126 126)⟩,⟨⟨Z307,(zp true [7,11,59] [] 0 0 (by decide)),Z307,Z307⟩,⟨(R u87 Z1190 87),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,(zp false [9,29,57] [] 0 0 (by decide)),Z2080,Z2080⟩,(R u28 (zu 59 0 [57,51,27] (by decide)) 28)⟩,⟨⟨Z505,(zp true [11,26,59] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1351,(zp false [3,20] [40] 1 0 (by decide)),Z1351,Z1351⟩,⟨bk107.2.1.2.2.1.1,(zp false [17,29,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 14 1 (by decide))⟩,⟨⟨Z776,(zp true [14,19,26] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1521,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1521,Z1521⟩,⟨bk113.1.1.1.2.2.2,(zp false [29,39,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨Z167,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z167,Z167⟩,⟨(R u87 Z1070 87),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1863,(R (zp false [5,39,51] [] 0 0 (by decide)) u116 116),Z1863,Z1863⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨Z354,(zp true [7,21,25] [] 0 0 (by decide)),Z354,Z354⟩,⟨(R (R Z1225 u23 23) u56 56),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 62 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1409 u92 92),(R (zp false [6,51] [46] 0 1 (by decide)) u116 116),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1572,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z1572,Z1572⟩,bk49.1.2.2.2.1,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z957 u23 23),(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1618 87),(zp false [3,39,57] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,bk113.2.1.1.1.2.1⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1108,(R (zp true [25,37,59] [] 0 0 (by decide)) u102 102),Z1108,Z1108⟩,⟨Z1964,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z394,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z394,Z394⟩,⟨Z1304,(zp true [35,38,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u28 Z1432 28),(zp false [20,33] [40] 1 0 (by decide)),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨bk109.2.2.1.1.1,(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u28 Z994 28),(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1742,(zp false [5,17,20] [] 0 0 (by decide)),Z1742,Z1742⟩,bk113.2.2.1.1.1⟩,⟨⟨Z270,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z270,Z270⟩,⟨Z1140,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1140,Z1140⟩,⟨Z2048,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),Z2048,Z2048⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z472,(zp true [11,19,25] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R u28 Z1322 28),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 9 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1498,(R (zp false [29,51] [46] 0 1 (by decide)) u116 116),Z1498,Z1498⟩,⟨(R Z2484 u128 128),(zp false [24,29,54] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1018,(zp true [19,47,62] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u88 88) u116 116),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨(R u87 Z329 87),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1194 87),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2084,(zp false [9,39,57] [] 0 0 (by decide)),Z2084,Z2084⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z510 u78 78),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1355 u92 92),(zp false [3,39] [40] 1 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [17,29,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 14 5 (by decide))⟩,⟨⟨Z821,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨Z1530,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u116 116),Z1530,Z1530⟩,⟨bk113.1.1.2.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z178,Z178⟩,⟨Z1077,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1077,Z1077⟩,⟨(R Z1884 u116 116),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R Z1884 u116 116),(R Z1884 u116 116)⟩,(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z363,(R (zp true [7,25,37] [] 0 0 (by decide)) u102 102),Z363,Z363⟩,⟨Z1255,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),Z1255,Z1255⟩,⟨Z2176,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z559,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨(R u28 Z1414 28),(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨bk109.2.1.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z905,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z905,Z905⟩,⟨Z1578,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z1578,Z1578⟩,bk49.1.2.2.2.2.1,(zb 53 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
