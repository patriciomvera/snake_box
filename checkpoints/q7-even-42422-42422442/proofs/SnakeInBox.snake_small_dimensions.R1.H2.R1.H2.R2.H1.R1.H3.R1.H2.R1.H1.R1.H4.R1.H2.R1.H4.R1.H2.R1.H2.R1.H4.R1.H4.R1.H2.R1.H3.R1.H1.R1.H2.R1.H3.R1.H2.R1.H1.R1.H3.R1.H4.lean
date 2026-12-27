import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s23982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215270019136) (lf 57349) (lf 57349)) (node (lf 12550824083) (lf 100059182383134) (lf 12550824083) (lf 12550824083)) (node (lf 2023641) (lf 1044951123436044330) (lf 2023641) (lf 2023641)) (lf 136905641238745)) (node (node (lf 2885787659) (lf 918844288233209928) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550600218) (lf 900825490133680192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 1153018270757289992) (lf 794719) (lf 794719)) (lf 3326223)) (node (node (lf 819738705199775878) (lf 123154966773806) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8412670172896167502018) (lf 7822284278442500816950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915977) (lf 1062939679261163556) (lf 136904835915977) (lf 136904835915977)) (lf 3457359)) (node (node (lf 3825524745) (lf 954857689203769368) (lf 3825524745) (lf 3825524745)) (node (lf 1062970472097464516) (lf 9298276011418640646208) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906709681) (lf 1071964470836232252) (lf 15906709681) (lf 15906709681)) (lf 13087408174))) (node (node (node (lf 1597587) (lf 109955995164718) (lf 1597587) (lf 1597587)) (node (lf 134152365310100) (lf 864793387331960862) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510288921) (lf 1071972721737187378) (lf 6510288921) (lf 6510288921)) (lf 2072701)) (node (node (lf 25840603750407) (lf 1135020368882270286) (lf 25840603750407) (lf 25840603750407)) (node (lf 35738356211759) (lf 1008922876307046484) (lf 35738356211759) (lf 35738356211759)) (node (lf 106994141370981130044981282) (lf 7674701293364533772296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 2080595979) (lf 954865385248292922) (lf 2080595979) (lf 2080595979)) (node (lf 44535120437257) (lf 8265096208204882935862) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1153049059096592422) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 10994736874783047434250) (lf 7822239225953552613400) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412365) (lf 9150593979034708475980) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 1153035866970128452) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 113262785069134))) (node (node (node (lf 13221666949) (lf 1135007169977540662) (lf 13221666949) (lf 13221666949)) (node (lf 105015642841255) (lf 927851479636181022) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 1044951125180874820) (lf 1007709) (lf 1007709)) (lf 140754267521214)) (node (node (lf 114910844559497) (lf 1008889889079164952) (lf 114910844559497) (lf 114910844559497)) (node (lf 11806208975238779568176) (lf 927843783054671918) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 129749620326412) (lf 7852630117) (lf 7852630117)) (lf 3309875)) (node (node (lf 1581201) (lf 1135017066924834888) (lf 1581201) (lf 1581201)) (node (lf 128107132035209) (lf 7822338323837052616762) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 8560118009296671146032) (lf 15906676941) (lf 15906676941)) (lf 3285391)) (node (node (lf 129753983303844) (lf 8265006119719660945432) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101206729) (lf 1062965519663857672) (lf 15101206729) (lf 15101206729)) (lf 139104933028053) (lf 864774695634100248))) (node (node (node (lf 1122313) (lf 900825489529700416) (lf 1122313) (lf 1122313)) (node (lf 12416639129) (lf 105564659515438) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867216195738) (lf 7674584199774221926408) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3187075)) (node (node (lf 14295441557) (lf 100067102031926) (lf 14295441557) (lf 14295441557)) (node (lf 614467) (lf 954875276826345518) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1071934784022216718) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 15369347237) (lf 94568200781848) (lf 15369347237) (lf 15369347237)) (node (lf 59928551710789) (lf 9150485886046581620800) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 140749836877880) (lf 16040911055) (lf 16040911055)) (lf 3375485)) (node (node (lf 91277957943850287122137102) (lf 8265096191712208519192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470204565) (lf 950352991003951142) (lf 134704470204565) (lf 134704470204565)) (lf 16712130791) (lf 107214597963806)))) (node (node (node (node (lf 1106053) (lf 116561320181844) (lf 1106053) (lf 1106053)) (node (lf 12416606373) (lf 112155286683678) (lf 12416606373) (lf 12416606373)) (node (lf 1728663) (lf 950357389721616432) (lf 1728663) (lf 1728663)) (lf 9445854497302812229816)) (node (node (lf 13624270987) (lf 1008916278633300040) (lf 13624270987) (lf 13624270987)) (node (lf 1126004372998078618) (lf 1008911881190768704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12986944728738600517712) (lf 7674674271766769500168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326229)) (node (node (lf 10330573011789929414664) (lf 864791193677463606) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172895966150788) (lf 7527172402059630149686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016073) (lf 1153014974235623462) (lf 16712016073) (lf 16712016073)) (lf 3391829)) (node (node (lf 3288637449) (lf 819738698689396760) (lf 3288637449) (lf 3288637449)) (node (lf 100949364644900102929465414) (lf 8265069196502723313736) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886993) (lf 1071971067906097212) (lf 17248886993) (lf 17248886993)) (lf 102265521307706))) (node (node (node (lf 1409359877) (lf 136352529055790) (lf 1409359877) (lf 1409359877)) (node (lf 31339772796967) (lf 954865381221548062) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272277) (lf 1062965522885083192) (lf 15101272277) (lf 15101272277)) (lf 14020088513050138345532)) (node (node (lf 113809185431687) (lf 1117015865977405536) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638576148511) (lf 1135030262943416416) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 8707800026287440527368) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 1532059) (lf 900825488254632000) (lf 1532059) (lf 1532059)) (node (lf 99135164195684672269221896) (lf 9298276005921082507318) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 1153019372550635562) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3514795)) (node (node (lf 129204227498123) (lf 7084387477402337886232) (lf 129204227498123) (lf 129204227498123)) (node (lf 1513262256791060552) (lf 9150593983432754987092) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 68727597867109) (lf 123154966773827))) (node (node (node (lf 2617368583) (lf 900822190994817082) (lf 2617368583) (lf 2617368583)) (node (lf 1515577) (lf 1135017065582231582) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 1062977069569114216) (lf 1007643) (lf 1007643)) (lf 2105597)) (node (node (lf 3422740499) (lf 9664053278) (lf 3422740499) (lf 3422740499)) (node (lf 1441187618913452080) (lf 1135009369000722478) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564517) (lf 1098992666072973324) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 123158188458128) (lf 1117004867438575692) (lf 123158188458128) (lf 123158188458128)) (node (lf 8560262138234951729288) (lf 8265069188806141919290) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 1062946276330930224) (lf 15906480301) (lf 15906480301)) (lf 3228021)) (node (node (lf 26941189349391) (lf 7600959361861928157208) (lf 26941189349391) (lf 26941189349391)) (node (lf 696403) (lf 116010288283660) (lf 696403) (lf 696403)) (lf 139104664461525) (lf 900827138058944536))) (node (node (node (lf 4899151881) (lf 918841539252813888) (lf 4899151881) (lf 4899151881)) (node (lf 12953526425) (lf 138550008840238) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 6789149491433807593480) (lf 6241820749) (lf 6241820749)) (lf 3285391)) (node (node (lf 1745045) (lf 112161729937484) (lf 1745045) (lf 1745045)) (node (lf 1613893) (lf 1117015860944044078) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 140747420958740) (lf 16577798375) (lf 16577798375)) (lf 3227973)) (node (node (lf 100066766635142) (lf 864774695634059288) (lf 100066766635142) (lf 100066766635142)) (node (lf 59928820162573) (lf 8265060184905422045248) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960233) (lf 8707746009480191049784) (lf 16040960233) (lf 16040960233)) (lf 3506557)) (node (node (lf 12953460909) (lf 9298167903037351002136) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 116009617293350) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023655) (lf 112163272884254)))) (node (node (node (node (lf 1138823) (lf 136350985904248) (lf 1138823) (lf 1138823)) (node (lf 16443138213) (lf 138546786975774) (lf 16443138213) (lf 16443138213)) (node (lf 1108004269683425430) (lf 950373882396278832) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8389615675)) (node (node (lf 147335430619140) (lf 927853686511222860) (lf 147335430619140) (lf 147335430619140)) (node (lf 173727132655674) (lf 954873083708735560) (lf 173727132655674) (lf 173727132655674)) (node (lf 1585320401457315920) (lf 9002839845076273135624) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473689)) (node (node (lf 10330573028832560971784) (lf 954863186225037366) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15503794375) (lf 9298059833138968330294) (lf 15503794375) (lf 15503794375)) (node (lf 7315742763) (lf 1153018272770555942) (lf 7315742763) (lf 7315742763)) (lf 3359063)) (node (node (lf 7046733833) (lf 918817891967942680) (lf 7046733833) (lf 7046733833)) (node (lf 131405532717199) (lf 9298113886230101524552) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153052362330144976) (lf 1071986461069115452) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 105562780491840))) (node (node (node (lf 4630618117) (lf 927848737836482614) (lf 4630618117) (lf 4630618117)) (node (lf 93696104703966975552176150) (lf 900825483422728222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272265) (lf 140751649833016) (lf 15101272265) (lf 15101272265)) (lf 1153060609606910172)) (node (node (lf 113259295359110) (lf 83572547764248) (lf 113259295359110) (lf 113259295359110)) (node (lf 12953575611) (lf 918834384642424878) (lf 12953575611) (lf 12953575611)) (node (lf 1925315) (lf 828759092217905164) (lf 1925315) (lf 1925315)) (lf 3260715)) (node (node (lf 14765211796) (lf 1008911879311720512) (lf 14765211796) (lf 14765211796)) (node (lf 128106595147973) (lf 7822284280641524072506) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441399517284) (lf 140748897353770) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309923)) (node (node (lf 1053944578863022218) (lf 7822257240352062128152) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858284177) (lf 116007603634184) (lf 114912858284177) (lf 114912858284177)) (lf 13724936101522781798484) (lf 136352529252472))) (node (node (node (lf 11208302727) (lf 927848738104918074) (lf 11208302727) (lf 11208302727)) (node (lf 3825655833) (lf 1135019264605519902) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 936823494652559368) (lf 2056413) (lf 2056413)) (lf 17249018081)) (node (node (lf 46730922074131) (lf 109960827043870) (lf 46730922074131) (lf 46730922074131)) (node (lf 17248559295) (lf 1008911876090232878) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 747675607495917582) (lf 15638241477) (lf 15638241477)) (lf 3244349)) (node (node (lf 417827) (lf 1117005966950203470) (lf 417827) (lf 417827)) (node (lf 5302231115) (lf 9298113878533520130106) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 8560172052492199690288) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408249)) (node (node (lf 61026184060943) (lf 9298059816646293913624) (lf 61026184060943) (lf 61026184060943)) (node (lf 1990867) (lf 116011630624780) (lf 1990867) (lf 1990867)) (lf 9298276040563618513108) (lf 1008889885857701912))) (node (node (node (lf 110511187435657) (lf 954870336271843392) (lf 110511187435657) (lf 110511187435657)) (node (lf 1531963) (lf 1008906383632629814) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 6789167505832317108232) (lf 15101305037) (lf 15101305037)) (lf 3178765)) (node (node (lf 3691192343) (lf 136350985748600) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115941660810297348) (lf 7527109351664846848054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 8560036937906308562980) (lf 16577781927) (lf 16577781927)) (lf 3424585)) (node (node (lf 1035927981061849222) (lf 1008889885857398808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 8265069192104676802624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248936169) (lf 1153035866164822072) (lf 17248936169) (lf 17248936169)) (lf 89620399390744)) (node (node (lf 1466419) (lf 102266124582942) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 1098994318696153126) (lf 729111) (lf 729111)) (lf 66528440393785) (lf 123158389325854)))) (node (node (node (node (lf 1204363) (lf 138551552737404) (lf 1204363) (lf 1204363)) (node (lf 16443023509) (lf 954863182198259742) (lf 16443023509) (lf 16443023509)) (node (lf 8120901717) (lf 950360688390766642) (lf 8120901717) (lf 8120901717)) (lf 2056427)) (node (node (lf 1207006482449645572) (lf 1117004870861127756) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1564735) (lf 1008918478260535372) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1044909887320457224) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 12416393353) (lf 864793392700719162) (lf 12416393353) (lf 12416393353)) (node (lf 8486430125394151096454) (lf 9298077847537477845046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 1153022670817132582) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 7046897673) (lf 6863008534118911098904) (lf 7046897673) (lf 7046897673)) (node (lf 1071971074416623758) (lf 7822347340931912024140) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153051262549885104) (lf 140753863868476) (lf 1153051262549885104) (lf 1153051262549885104)) (lf 112159850332195))) (node (node (node (lf 10000343173) (lf 1008913531129298998) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091735) (lf 1008911876090232862) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564270233) (lf 17180549180) (lf 14564270233) (lf 14564270233)) (lf 17248936127)) (node (node (lf 11879456911) (lf 900803498022076440) (lf 11879456911) (lf 11879456911)) (node (lf 1581121) (lf 1135007169977434158) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 882806686598234124) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 10551960982613777367054) (lf 927851484065415240) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455598217) (lf 7600959380553625829434) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484331) (lf 8560172049193664806954) (lf 16980484331) (lf 16980484331)) (lf 3260781)) (node (node (lf 130304007577765) (lf 7379562404179991855128) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 950360685572194312) (lf 14027432137) (lf 14027432137)) (lf 139104664576213) (lf 107212584501272))) (node (node (node (lf 13355835527) (lf 1116994970222878778) (lf 13355835527) (lf 13355835527)) (node (lf 8120705081) (lf 1135030259721961502) (lf 8120705081) (lf 8120705081)) (node (lf 1728667) (lf 7674512142180183867400) (lf 1728667) (lf 1728667)) (lf 17249050873)) (node (node (lf 1243039678253408260) (lf 123154966773790) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 17248559281) (lf 954873077803057198) (lf 17248559281) (lf 17248559281)) (node (lf 15906676901) (lf 792711603769704462) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 1466531) (lf 1135023663994601556) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 7527172407557188288576) (lf 15772278987) (lf 15772278987)) (node (lf 13503516619794991923246) (lf 8707718984583891894322) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506553)) (node (node (lf 61027123585067) (lf 9298077831044803428376) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327135043605) (lf 134154579509260) (lf 64327135043605) (lf 64327135043605)) (lf 8121147447) (lf 11544059934))) (node (node (node (lf 900803498022609030) (lf 1135012667535654947) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33539064487979) (lf 954865387127341114) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810645) (lf 6789194527430081380360) (lf 1810645) (lf 1810645)) (lf 3293453)) (node (node (lf 10268893319) (lf 105562780467246) (lf 10268893319) (lf 10268893319)) (node (lf 112713432342661) (lf 9297996782744185028662) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 1153018272636338212) (lf 66527500738633) (lf 66527500738633)) (lf 3391821)) (node (node (lf 7046750245) (lf 819749700382408728) (lf 7046750245) (lf 7046750245)) (node (lf 8707854109071898132676) (lf 9150539929242110165056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936113) (lf 140750239547452) (lf 17248936113) (lf 17248936113)) (lf 9664225310)) (node (node (lf 11289920815357025861650) (lf 116559775957022) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 974871) (lf 116009885728810) (lf 974871) (lf 974871)) (lf 13872496543862660726840) (lf 11543273518))))) (node (node (node (node (node (lf 90117) (lf 112161730093132) (lf 90117) (lf 90117)) (node (lf 16308986035) (lf 102258474074142) (lf 16308986035) (lf 16308986035)) (node (lf 1777815) (lf 1062965521945559082) (lf 1777815) (lf 1777815)) (lf 141303956185273)) (node (node (lf 2885804043) (lf 927851485340483656) (lf 2885804043) (lf 2885804043)) (node (lf 105015911276715) (lf 918839888643194944) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 7674647250169005228040) (lf 778319) (lf 778319)) (lf 3178773)) (node (node (lf 1253401) (lf 136349106503726) (lf 1253401) (lf 1253401)) (node (lf 7822338331541218279556) (lf 8265006136212335362102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016101) (lf 140748494700580) (lf 16712016101) (lf 16712016101)) (lf 3539279)) (node (node (lf 7046897703) (lf 1008900884732313624) (lf 7046897703) (lf 7046897703)) (node (lf 1062970472298815684) (lf 7822338331533634011208) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17248919761) (lf 140750642249788) (lf 17248919761) (lf 17248919761)) (lf 100065222352950))) (node (node (node (lf 7158066364012550996100) (lf 109964249595950) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134152767963284) (lf 900822184887795742) (lf 134152767963284) (lf 134152767963284)) (node (lf 8120901705) (lf 116010825252920) (lf 8120901705) (lf 8120901705)) (lf 68727329366077)) (node (node (lf 43432789794823) (lf 1008922877850550356) (lf 43432789794823) (lf 43432789794823)) (node (lf 35738356211743) (lf 1117009267364134996) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 8560145008904202862600) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 3959676955) (lf 1008908580776837178) (lf 3959676955) (lf 3959676955)) (node (lf 57729259970569) (lf 9298113876334496874550) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 792726996932493354) (lf 16040943787) (lf 16040943787)) (lf 3440993)) (node (node (lf 10994736881380117200906) (lf 8264961083723387158552) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412361) (lf 9298167931624653324364) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 1153051260133146692) (lf 2007157) (lf 2007157)) (lf 116559172468820))) (node (node (node (lf 13221798021) (lf 864793387331960867) (lf 13221798021) (lf 13221798021)) (node (lf 105015642742935) (lf 954873077803057182) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 1062965523690389572) (lf 761883) (lf 761883)) (lf 140753999085758)) (node (node (lf 14027202705) (lf 1116976280136253464) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047702584) (lf 954865381221548078) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 130849266171916) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 1843345) (lf 927853683088670796) (lf 1843345) (lf 1843345)) (node (lf 8560262142083443769540) (lf 8265060181606887161914) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 1153022671488221232) (lf 15906676909) (lf 15906676909)) (lf 3342703)) (node (node (lf 129754184655012) (lf 9150449835259330035736) (lf 129754184655012) (lf 129754184655012)) (node (lf 14027399313) (lf 1098994316682887176) (lf 14027399313) (lf 14027399313)) (lf 16980582645) (lf 864780748853870616))) (node (node (node (lf 1677795335) (lf 900827140743299136) (lf 1677795335) (lf 1677795335)) (node (lf 16711622839) (lf 112161729380398) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749)) (lf 3227907)) (node (node (lf 14295441557) (lf 102266125287482) (lf 14295441557) (lf 14295441557)) (node (lf 1614019) (lf 1008918473160097838) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 140747018305550) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 1026915284114751620) (lf 83565970964504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710733) (lf 9298059838636526469184) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958095) (lf 1153025970560024632) (lf 1958095) (lf 1958095)) (lf 3391869)) (node (node (lf 1450033) (lf 9150539907251877609496) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 950356289538883622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130743) (lf 107214866432030)))) (node (node (node (node (lf 1138821) (lf 123156846370912) (lf 1138821) (lf 1138821)) (node (lf 12416606357) (lf 116553870065694) (lf 12416606357) (lf 12416606357)) (node (lf 2023623) (lf 950360688256548912) (lf 2023623) (lf 2023623)) (lf 9187586568371679461560)) (node (node (lf 11476885643) (lf 1008916280780783688) (lf 11476885643) (lf 11476885643)) (node (lf 1126004372998013082) (lf 1116998272247857216) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738600517712) (lf 8560117987306438590472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375385)) (node (node (lf 10330573028832560988180) (lf 900819990696493110) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630279) (lf 7600959378354602573878) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 6789194543922755797030) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424597)) (node (node (lf 7046832165) (lf 837753097467314200) (lf 7046832165) (lf 7046832165)) (node (lf 100948774286038799349235726) (lf 9150512912042392404040) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248886961) (lf 140751447654460) (lf 17248886961) (lf 17248886961)) (lf 102264245608506))) (node (node (node (lf 4630585349) (lf 837769597188259894) (lf 4630585349) (lf 4630585349)) (node (lf 93694038668630720082395158) (lf 1008908577555300382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368585) (lf 1071972722139840568) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345131228)) (node (node (lf 79174434898054) (lf 1135030264486920288) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638576082975) (lf 1135043457082949752) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990887) (lf 8781587002582412951560) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 12550627475) (lf 918839886764146752) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527523827993837576) (lf 7379562422871689527354) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941613) (lf 1153022671085568042) (lf 1941613) (lf 1941613)) (lf 3539297)) (node (node (lf 837764100167843978) (lf 7379535382582227583000) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448525) (lf 9298167936022699835476) (lf 14027448525) (lf 14027448525)) (lf 68727597867093) (lf 123158389719136))) (node (node (node (lf 4764852231) (lf 900827140340645946) (lf 4764852231) (lf 4764852231)) (node (lf 4362543159) (lf 954875276826345502) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 1099005866588143720) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249050849)) (node (node (lf 3422773267) (lf 100065222246430) (lf 3422773267) (lf 3422773267)) (node (lf 12953575609) (lf 900825483422728238) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 140751447654412) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 303139) (lf 1135019265948090444) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 9150512904345811009594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127590573) (lf 1071953475719888944) (lf 139104127590573) (lf 139104127590573)) (lf 3277173)) (node (node (lf 61026184060971) (lf 7822320290746845429784) (lf 61026184060971) (lf 61026184060971)) (node (lf 680003) (lf 116010422517772) (lf 680003) (lf 680003)) (lf 16980549861) (lf 927848735823216664))) (node (node (node (lf 110510650499207) (lf 927848738507571264) (lf 110510650499207) (lf 110510650499207)) (node (lf 16711688377) (lf 864791195556511798) (lf 16711688377) (lf 16711688377)) (node (lf 8389369941) (lf 7674593206973476683784) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 14295408773) (lf 113261241565262) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 1135030259721961518) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1153035863748902932) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 126456052375714) (lf 900803493189894168) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928551661581) (lf 9150503900445091135552) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936173) (lf 1153029269094957112) (lf 17248936173) (lf 17248936173)) (lf 3539325)) (node (node (lf 11879686289) (lf 9298275989428408090648) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 950367284655325222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023607) (lf 113262784528414)))) (node (node (node (node (lf 1204359) (lf 136350985551939) (lf 1204359) (lf 1204359)) (node (lf 12416491669) (lf 837769590141796382) (lf 12416491669) (lf 12416491669)) (node (lf 1777753) (lf 1062965522348212272) (lf 1777753) (lf 1777753)) (lf 2072827)) (node (node (lf 1207006482449645572) (lf 954875282128011340) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1423205656265465914) (lf 1135017068803883080) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272273) (lf 1153022668803866632) (lf 15101272273) (lf 15101272273)) (lf 3490073)) (node (node (lf 101715094462601) (lf 1008906381753581622) (lf 101715094462601) (lf 101715094462601)) (node (lf 13490512007) (lf 7600977392753112088630) (lf 13490512007) (lf 13490512007)) (node (lf 7449960491) (lf 7010591501604692099110) (lf 7449960491) (lf 7449960491)) (lf 3424599)) (node (node (lf 3825606665) (lf 1008889885857529880) (lf 3825606665) (lf 3825606665)) (node (lf 1071971074416656582) (lf 9150593976835685220424) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1071986469257216176) (lf 1099008059235991612) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 107215269789760))) (node (node (node (lf 2483200005) (lf 1008906378532012067) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407757334) (lf 918839882200645662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 116011630624828) (lf 16711950553) (lf 16711950553)) (lf 1139548161054703836)) (node (node (lf 9731956873) (lf 819738704729260056) (lf 9731956873) (lf 9731956873)) (node (lf 12953575607) (lf 954863182198259758) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 96761050169356) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 10551960965571011592206) (lf 1116998270368809024) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 110514274869385) (lf 8265006138411358617658) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639370194860933196) (lf 8707718980185845383210) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3342691)) (node (node (lf 97318390292645) (lf 8264979098121896673304) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 950350789967396872) (lf 15101206735) (lf 15101206735)) (lf 139104933028083) (lf 138548129792035))) (node (node (node (lf 13355786375) (lf 954865386523361338) (lf 13355786375) (lf 13355786375)) (node (lf 8120639543) (lf 1008922871206674462) (lf 8120639543) (lf 8120639543)) (node (lf 1810587) (lf 6789041405042750504968) (lf 1810587) (lf 1810587)) (lf 17249018049)) (node (node (lf 46730922074117) (lf 112159850332190) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526449) (lf 1116998268757737518) (lf 12953526449) (lf 12953526449)) (node (lf 15638241445) (lf 7010510423617259749390) (lf 15638241445) (lf 15638241445)) (lf 3277117)) (node (node (lf 1351843) (lf 1135020365459718222) (lf 1351843) (lf 1351843)) (node (lf 13893214411) (lf 9150593969139103825978) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 8560226095687728234544) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 25841409253391) (lf 7822338305145354944536) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 116012436029452) (lf 1728659) (lf 1728659)) (lf 2023543) (lf 1008913529116033048))) (node (node (node (lf 684626317392527492) (lf 1008911880586788928) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34638710399027) (lf 1116992774689718326) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843421) (lf 7231889363602151653384) (lf 1843421) (lf 1843421)) (lf 3195149)) (node (node (lf 2080563219) (lf 138550009004156) (lf 2080563219) (lf 2080563219)) (node (lf 97926681115943859833552900) (lf 7822257256844736544822) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1153012775078117412) (lf 15503777959) (lf 15503777959)) (lf 3457353)) (node (node (lf 3288653861) (lf 1116976278524903448) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871749) (lf 9150512907644345892928) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927441) (lf 1153049060304551992) (lf 16040927441) (lf 16040927441)) (lf 83572547936280)) (node (node (lf 11289668611578869858322) (lf 105564659515422) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 679959) (lf 950356289807319082) (lf 679959) (lf 679959)) (lf 66528306077753) (lf 136352529055774)))) (node (node (node (node (lf 1335435) (lf 100066497314862) (lf 1335435) (lf 1335435)) (node (lf 101167016476820) (lf 1008906378532012062) (lf 101167016476820) (lf 101167016476820)) (node (lf 5973385241) (lf 950367285460631602) (lf 5973385241) (lf 5973385241)) (lf 2056379)) (node (node (lf 147339658502148) (lf 954876383787122766) (lf 147339658502148) (lf 147339658502148)) (node (lf 35738356244535) (lf 1135019267827138636) (lf 35738356244535) (lf 35738356244535)) (node (lf 876645) (lf 1062924286098374664) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 7969822186296669536392) (lf 900822189719748666) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1646665) (lf 8265069186607118663734) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 1062940778772791334) (lf 16846266603) (lf 16846266603)) (lf 3440987)) (node (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 8265096220299510841420) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679219) (lf 7674728344649111994430) (lf 7852679219) (lf 7852679219)) (lf 112159850332227))) (node (node (node (lf 11074084997) (lf 1116992774085738550) (lf 11074084997) (lf 11074084997)) (node (lf 135802505339063) (lf 1116998268757737502) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711884953) (lf 17181597756) (lf 16711884953) (lf 16711884953)) (lf 16577847487)) (node (node (lf 114910844559503) (lf 918817896531591192) (lf 114910844559503) (lf 114910844559503)) (node (lf 35738356260921) (lf 864793387331960878) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315726437) (lf 936849882931986444) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 1253521) (lf 954873081829687368) (lf 1253521) (lf 1253521)) (node (lf 128107668906181) (lf 8265042167208377647162) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726061) (lf 8560226092389193351210) (lf 15906726061) (lf 15906726061)) (lf 3309933)) (node (node (lf 96768634470564) (lf 7527136356769936703512) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912724066449) (lf 116007604027400) (lf 114912724066449) (lf 114912724066449)) (lf 16980549875) (lf 107212584632344))) (node (node (node (lf 11208417415) (lf 1116999922454822970) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023577) (lf 1135043453861691422) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056395) (lf 6125057697579801018376) (lf 2056395) (lf 2056395)) (lf 17249050817)) (node (node (lf 1220755) (lf 136349106503710) (lf 1220755) (lf 1220755)) (node (lf 1153027620231119024) (lf 1008916274136809518) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547845) (lf 7674638246268285353998) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 1351717) (lf 1117015862554853472) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 7600959383852160712768) (lf 13893197963) (lf 13893197963)) (node (lf 1958123) (lf 1153025970157371442) (lf 1958123) (lf 1958123)) (lf 3539321)) (node (node (lf 61026049810447) (lf 8265069170114444247064) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 140747018493966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986896951) (lf 13087637534))) (node (node (node (lf 900803498022609028) (lf 1135012670153392192) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33539064487963) (lf 1008908582655885370) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353229) (lf 7231916385199915925512) (lf 16980353229) (lf 16980353229)) (lf 3326221)) (node (node (lf 12282175639) (lf 109960827043886) (lf 12282175639) (lf 12282175639)) (node (lf 117111478853765) (lf 7379562420672666271798) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032777) (lf 7674674287159932289060) (lf 8121032777) (lf 8121032777)) (lf 3457357)) (node (node (lf 3825606695) (lf 837764098891923480) (lf 3825606695) (lf 3825606695)) (node (lf 990906280989769924) (lf 9298113881832055013440) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040730801) (lf 936856480001851452) (lf 16040730801) (lf 16040730801)) (lf 13087408158)) (node (node (lf 12550856883) (lf 123156845821982) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038938879508502) (lf 950363986388828202) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13872496542763149099064) (lf 100067101294627))))) (node (node (node (node (node (lf 155659) (lf 112163273670732) (lf 155659) (lf 155659)) (node (lf 102816619585683) (lf 105557411610654) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728711) (lf 1098994318964588586) (lf 1728711) (lf 1728711)) (lf 9445854497302812360920)) (node (node (lf 5033287691) (lf 927851487487967304) (lf 5033287691) (lf 5033287691)) (node (lf 855786745484361882) (lf 927847087897952320) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778271) (lf 7010591485112017682440) (lf 778271) (lf 778271)) (lf 3227925)) (node (node (lf 31337759285257) (lf 138548129792046) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412634141899923931268) (lf 9150449851752004452406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 8560226089090658467876) (lf 15638241481) (lf 15638241481)) (lf 3211601)) (node (node (lf 7046750217) (lf 1116987275789402136) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 8265060189303468556360) (lf 1695823) (lf 1695823)) (node (lf 17248919729) (lf 1044949469739221052) (lf 17248919729) (lf 17248919729)) (lf 107214598701110))) (node (node (node (lf 1089541) (lf 112163272884270) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 918836583665713182) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 950367285863284792) (lf 5973286937) (lf 5973286937)) (lf 14020088513050675347548)) (node (node (lf 43433863667727) (lf 1117009268907638868) (lf 43433863667727) (lf 43433863667727)) (node (lf 35738356146207) (lf 1135023665873649748) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925349) (lf 7674728314962298044424) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 1269907) (lf 1116994971833925690) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 9150593966940080570422) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 8560090984400371990570) (lf 16846250155) (lf 16846250155)) (lf 3473761)) (node (node (lf 102815948431499) (lf 9150404799263056248856) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750395977) (lf 9298276018015710412876) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867123) (lf 1153051260938453072) (lf 68727597867123) (lf 68727597867123)) (lf 116561319952468))) (node (node (node (lf 1105927) (lf 864793393975787578) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 1008916274136809502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679963) (lf 1098994320709419076) (lf 679963) (lf 679963)) (lf 137455464202430)) (node (node (lf 936845489248256136) (lf 1134990678645768216) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1441187619047702576) (lf 1008908577555300398) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 17180360716) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 1843393) (lf 954875280852942924) (lf 1843393) (lf 1843393)) (node (lf 7969930299079227113608) (lf 9150503897146556252218) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980484301) (lf 855780690384879664) (lf 16980484301) (lf 16980484301)) (lf 3482023)) (node (node (lf 26941189349415) (lf 9298023787849274884120) (lf 26941189349415) (lf 26941189349415)) (node (lf 8265082710607389065360) (lf 116009617113100) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16712114405) (lf 864774695835664408))) (node (node (node (lf 1677795333) (lf 918839882200645667) (lf 1677795333) (lf 1677795333)) (node (lf 136902151184567) (lf 123156845821998) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 1153011673687425032) (lf 6510321741) (lf 6510321741)) (lf 3252619)) (node (node (lf 1220741) (lf 105564660170816) (lf 1220741) (lf 1220741)) (node (lf 1630403) (lf 1135019264605519918) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1153025967741452302) (lf 7449927719) (lf 7449927719)) (lf 3178821)) (node (node (lf 3691372583) (lf 819738698689265688) (lf 3691372583) (lf 3691372583)) (node (lf 59928820162629) (lf 7600977398250670227520) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 7674728341350577111096) (lf 16040943823) (lf 16040943823)) (lf 3416479)) (node (node (lf 4362477615) (lf 9298113859841822457880) (lf 4362477615) (lf 4362477615)) (node (lf 8117540287063797563540) (lf 950357389050527782) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023667) (lf 107215269134366)))) (node (node (node (node (lf 1335429) (lf 123158389948512) (lf 1335429) (lf 1335429)) (node (lf 16443187379) (lf 123151745138718) (lf 16443187379) (lf 16443187379)) (node (lf 1630359) (lf 116010288382000) (lf 1630359) (lf 1630359)) (lf 9445854497302006923448)) (node (node (lf 13624500363) (lf 1117002671837872200) (lf 13624500363) (lf 13624500363)) (node (lf 1126002723126591642) (lf 1135012670757371968) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457348696) (lf 8707691939896383438856) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408153)) (node (node (lf 84628054252196339615170568) (lf 918834389206007862) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 5302198343) (lf 8265042165009354391606) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 792724797909237798) (lf 7449976939) (lf 7449976939)) (lf 3473749)) (node (node (lf 3825508361) (lf 864774695634190360) (lf 3825508361) (lf 3825508361)) (node (lf 100949364644900102929465358) (lf 9298086864632337252424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638077617) (lf 1062977062656868412) (lf 15638077617) (lf 15638077617)) (lf 107214867136570))) (node (node (node (lf 1409392645) (lf 878304194132918326) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855654) (lf 1116994970222805022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885013) (lf 1098994319904112696) (lf 16711885013) (lf 16711885013)) (lf 1153060609606975724)) (node (node (lf 113259362508938) (lf 83572547633176) (lf 113259362508938) (lf 113259362508938)) (node (lf 34638307647519) (lf 837769590141796398) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 9002947931467330224136) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 12550627467) (lf 927847086018904128) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485877768) (lf 7527136375461634375738) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792478797) (lf 1062942977796046890) (lf 68726792478797) (lf 68726792478797)) (lf 3162467)) (node (node (lf 1053944578930204834) (lf 7527109335172172431384) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912858316945) (lf 9298276029010826690656) (lf 114912858316945) (lf 114912858316945)) (lf 13724936103172250681444) (lf 136350381768824))) (node (node (node (lf 9597689991) (lf 918836589504331834) (lf 9597689991) (lf 9597689991)) (node (lf 35737953558553) (lf 1008918473160097822) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 828737101985054728) (lf 1810643) (lf 1810643)) (lf 17249050817)) (node (node (lf 7748434236364146507923) (lf 102264245534750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 141300197744825) (lf 918839882200645678) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 140753326931980) (lf 15906709733) (lf 15906709733)) (lf 3506491)) (node (node (lf 319523) (lf 954876380364570702) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 8265096210403906191418) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307497500845) (lf 140749300006960) (lf 130307497500845) (lf 130307497500845)) (lf 3252619)) (node (node (lf 26941189316623) (lf 8265042148516679974936) (lf 26941189316623) (lf 26941189316623)) (node (lf 1745107) (lf 116010825220108) (lf 1745107) (lf 1745107)) (lf 16980549845) (lf 954870333587488792))) (node (node (node (lf 110511187370119) (lf 954868679756480547) (lf 110511187370119) (lf 110511187370119)) (node (lf 16711622809) (lf 918834391085056054) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 8560036922513145774088) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 1237015) (lf 116559776448596) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 7084387493895012302902) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 6494001601647080685604) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 126455045701766) (lf 918817891967811608) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947140) (lf 9298077853035035983936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960209) (lf 8560226100085774745656) (lf 16040960209) (lf 16040960209)) (lf 3383707)) (node (node (lf 12953460881) (lf 11543101470) (lf 12953460881) (lf 12953460881)) (node (lf 729159) (lf 950373881725190182) (lf 729159) (lf 729159)) (lf 16577781943) (lf 116561319460894)))) (node (node (node (node (lf 1335431) (lf 136352529481848) (lf 1335431) (lf 1335431)) (node (lf 16443187365) (lf 864791188308672542) (lf 16443187365) (lf 16443187365)) (node (lf 6510288981) (lf 1098994319367241776) (lf 6510288981) (lf 6510288981)) (lf 16980598971)) (node (node (lf 1207006482449645572) (lf 954875284275494988) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 173731159187514) (lf 927853684967718988) (lf 173731159187514) (lf 173731159187514)) (node (lf 17248821465) (lf 882780298319200264) (lf 17248821465) (lf 17248821465)) (lf 3522841)) (node (node (lf 10268876937) (lf 1116992772810670134) (lf 10268876937) (lf 10268876937)) (node (lf 15503843527) (lf 8265060179407863906358) (lf 15503843527) (lf 15503843527)) (node (lf 8255266859) (lf 7674674288259443916838) (lf 8255266859) (lf 8255266859)) (lf 3490135)) (node (node (lf 7046897713) (lf 1116976278525034520) (lf 7046897713) (lf 7046897713)) (node (lf 936862535504150670) (lf 9298167929425630068808) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153052362329948336) (lf 140753326932028) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 109960827043907))) (node (node (node (lf 4630683653) (lf 1008906383028650038) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 927847081589604382) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 127557509644348) (lf 15101272217) (lf 15101272217)) (lf 1153060609204256988)) (node (node (lf 97316511015049) (lf 837753103238774808) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819325111) (lf 1008906378532012078) (lf 12819325111) (lf 12819325111)) (node (lf 1990819) (lf 936846584397053964) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 10551960982613777399830) (lf 1135012668878323776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614601) (lf 9150449853951027707962) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788191944845590604) (lf 1153025969620500522) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178861)) (node (node (lf 130304007577771) (lf 9150422813661565763608) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448465) (lf 950352988990685192) (lf 14027448465) (lf 14027448465)) (lf 136905641320661) (lf 138548129792067))) (node (node (node (lf 10134610055) (lf 1008908582051905594) (lf 10134610055) (lf 10134610055)) (node (lf 66524279136281) (lf 1135023662652096542) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 7674485120582419595272) (lf 1728715) (lf 1728715)) (lf 2105569)) (node (node (lf 1243006692703223812) (lf 113259361976350) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 141300197695665) (lf 1135012667535654958) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 7674593210272011567118) (lf 16443613413) (lf 16443613413)) (lf 3309885)) (node (node (lf 1368227) (lf 1008922874427998292) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 9298167921729048674362) (lf 15772262603) (lf 15772262603)) (node (lf 1648378493627318350) (lf 1062947375842558002) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3449251)) (node (node (lf 61026049810471) (lf 8265060162915189489688) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 127557509644300) (lf 1744981) (lf 1744981)) (lf 8121147507) (lf 1116999920173121560))) (node (node (node (lf 900799099506311300) (lf 1008913531800387648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638710399019) (lf 1135007173199233078) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832804045) (lf 7674611221371986198536) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 3691241495) (lf 100065222246446) (lf 3691241495) (lf 3691241495)) (node (lf 117111747322053) (lf 8264979114614571089974) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 6789194542823244169252) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539273)) (node (node (lf 3825524773) (lf 1134990677302820888) (lf 3825524773) (lf 3825524773)) (node (lf 130306155323589) (lf 9298086860234290741312) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927409) (lf 1153052358839484472) (lf 16040927409) (lf 16040927409)) (lf 107212585435160)) (node (node (lf 11289920815357227327522) (lf 109962706092062) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 974919) (lf 950357389318963242) (lf 974919) (lf 974919)) (lf 13872496543863466164280) (lf 138551552344094)))) (node (node (node (node (lf 1597579) (lf 107214597963822) (lf 1597579) (lf 1597579)) (node (lf 134152768077988) (lf 1116992771199516702) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510288969) (lf 1044951123972915250) (lf 6510288969) (lf 6510288969)) (lf 16846315707)) (node (node (lf 1171471) (lf 1008919579315667022) (lf 1171471) (lf 1171471)) (node (lf 35738356244527) (lf 1008919577772163150) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 140746615652360) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 1269787) (lf 918836588229263418) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 9150512902146787754038) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 140748628918310) (lf 15906726059) (lf 15906726059)) (lf 3318163)) (node (node (lf 10994520702000933650442) (lf 7527091320773662916632) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 9150539935839179931724) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 8560172060188781084734) (lf 16443662515) (lf 16443662515)) (lf 112163273441356))) (node (node (node (lf 13221568645) (lf 1116999922186387510) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 1135012667535654942) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187708924056) (lf 17180647484) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 140754267586798)) (node (node (lf 11879456905) (lf 927825095786348568) (lf 11879456905) (lf 11879456905)) (node (lf 35738356260913) (lf 900822184887795758) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258181) (lf 1062950674377408524) (lf 7047258181) (lf 7047258181)) (lf 3227955)) (node (node (lf 1581209) (lf 1008916277358231624) (lf 1581209) (lf 1581209)) (node (lf 119310502109321) (lf 9150485882748046737466) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 7010591507102250238000) (lf 139104127639725) (lf 139104127639725)) (lf 3342701)) (node (node (lf 1062946280693907620) (lf 7600923333064909127704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206733) (lf 950367282642059272) (lf 15101206733) (lf 15101206733)) (lf 16443662549) (lf 819744752580083736))) (node (node (node (lf 13356032135) (lf 1135009369000722467) (lf 13356032135) (lf 13356032135)) (node (lf 8120639513) (lf 100067101294638) (lf 8120639513) (lf 8120639513)) (node (lf 1663131) (lf 6493992579054663139336) (lf 1663131) (lf 1663131)) (lf 17249018081)) (node (node (lf 14295408787) (lf 138548129792030) (lf 14295408787) (lf 14295408787)) (node (lf 565315) (lf 1117002666804314158) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1153022669206519822) (lf 16443547813) (lf 16443547813)) (lf 3440961)) (node (node (lf 1315106069256880132) (lf 1135030261064368224) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634004080183119200394) (lf 7822320312737077985344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 855785088431390776) (lf 16040943823) (lf 16040943823)) (lf 3187075)) (node (node (lf 61027123585063) (lf 9150512885654113337368) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762089264516544363790356) (lf 950352989795991572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130803) (lf 13086605342))) (node (node (node (lf 1138699) (lf 1135012667535679552) (lf 1138699) (lf 1138699)) (node (lf 34638576115755) (lf 1116994973712973882) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810637) (lf 7674638242969750470664) (lf 1810637) (lf 1810637)) (lf 3162383)) (node (node (lf 12282159251) (lf 112159850332206) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 7527136373262611120182) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016103) (lf 8560118002699601379364) (lf 16712016103) (lf 16712016103)) (lf 3359055)) (node (node (lf 3288653833) (lf 864785696656195608) (lf 3288653833) (lf 3288653833)) (node (lf 1062963875027697860) (lf 9150593972437638709312) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248919785) (lf 1044942872669356092) (lf 17248919785) (lf 17248919785)) (lf 11544060048)) (node (node (lf 12282388627) (lf 136350985551902) (lf 12282388627) (lf 12282388627)) (node (lf 1777875) (lf 950367284923760682) (lf 1777875) (lf 1777875)) (lf 141303956283609) (lf 100067101401142))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116559776604244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 109955994992670) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023635) (lf 140751649718314) (lf 2023635) (lf 2023635)) (lf 9445854497302812360888)) (node (node (lf 11476787339) (lf 954873085252239432) (lf 11476787339) (lf 11476787339)) (node (lf 1126004372998078634) (lf 954868685662224448) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 7231952413996934955016) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 10330428896601853558792) (lf 837769595913191478) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670170696942895236) (lf 9298023804341949300790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 765703200144965670) (lf 136904835899593) (lf 136904835899593)) (lf 3375445)) (node (node (lf 3825606693) (lf 1135001674298916888) (lf 3825606693) (lf 3825606693)) (node (lf 61028331806735) (lf 9150503904843137646664) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906513073) (lf 1062963868517138492) (lf 15906513073) (lf 15906513073)) (lf 102264245534755))) (node (node (node (lf 872488965) (lf 123158389325870) (lf 872488965) (lf 872488965)) (node (lf 34638441930803) (lf 927843783054671902) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901657) (lf 1044951124375568440) (lf 8120901657) (lf 8120901657)) (lf 14020088513050675216444)) (node (node (lf 9961593105863866925062) (lf 1135023667417153620) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638576148527) (lf 1117015864433901664) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876163) (lf 8560226073697495678984) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 1269899) (lf 1135009370343440442) (lf 1269899) (lf 1269899)) (node (lf 99135754527527676485877828) (lf 9298167919530025418806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 8707664936990316838954) (lf 15772246187) (lf 15772246187)) (lf 3490145)) (node (node (lf 129205167038635) (lf 9297978751853001097240) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513254010252525640) (lf 9150593980134220103758) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 66528306159701) (lf 123156242235488))) (node (node (node (lf 1006706695) (lf 864793387533336634) (lf 1006706695) (lf 1006706695)) (node (lf 9076626847213796245654) (lf 1117002666804314142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 1062965524495695952) (lf 614427) (lf 614427)) (lf 17249050873)) (node (node (lf 3422724115) (lf 11543904286) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047669808) (lf 1116994970222805038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564549) (lf 140750642249740) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 12953264273) (lf 1008918476381487180) (lf 12953264273) (lf 12953264273)) (node (lf 8560226109437932765320) (lf 9298077849736501100602) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484269) (lf 936845484885508144) (lf 16980484269) (lf 16980484269)) (lf 3178869)) (node (node (lf 34637904994347) (lf 7527172385566955733016) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728595) (lf 116009885581324) (lf 1728595) (lf 1728595)) (lf 16712114389) (lf 878307490654584856))) (node (node (node (lf 40133852209157) (lf 918839888039215168) (lf 40133852209157) (lf 40133852209157)) (node (lf 136901614297241) (lf 136350985551918) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389402717) (lf 6494001586253917896712) (lf 8389402717) (lf 8389402717)) (lf 3260675)) (node (node (lf 14295408773) (lf 109962706681928) (lf 14295408773) (lf 14295408773)) (node (lf 1663171) (lf 1008922871206674478) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1062930883168141332) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 30239724199943) (lf 837753097467183128) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 8560172056890246201400) (lf 16040911055) (lf 16040911055)) (lf 3441021)) (node (node (lf 167130062790702) (lf 9150593950447406153752) (lf 167130062790702) (lf 167130062790702)) (node (lf 9003002018649834406036) (lf 950360687585460262) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880247) (lf 109964249595934)))) (node (node (node (node (lf 1597573) (lf 136350985551907) (lf 1597573) (lf 1597573)) (node (lf 12013838485) (lf 136347495284766) (lf 12013838485) (lf 12013838485)) (node (lf 2023575) (lf 950367285326413872) (lf 2023575) (lf 2023575)) (lf 9445854496202495295672)) (node (node (lf 909820593553129611) (lf 1135017070347386952) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 68723839311931) (lf 918844286689706056) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401457348688) (lf 8781478916191355863048) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424537)) (node (node (lf 10330573028832560988168) (lf 927841588460765238) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13893181639) (lf 9150485880549023481910) (lf 13893181639) (lf 13893181639)) (node (lf 7315742795) (lf 8560081975002093977638) (lf 7315742795) (lf 7315742795)) (lf 3490133)) (node (node (lf 7046897701) (lf 900803493190025240) (lf 7046897701) (lf 7046897701)) (node (lf 100949364644900102929432590) (lf 8265096218100487585864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248690353) (lf 140753058463804) (lf 17248690353) (lf 17248690353)) (lf 105564056191040))) (node (node (node (lf 2483134469) (lf 864791194952532022) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 1135009369000722462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368537) (lf 140749837066296) (lf 14564368537) (lf 14564368537)) (lf 1153060609606975708)) (node (node (lf 113259362508934) (lf 94568201715736) (lf 113259362508934) (lf 113259362508934)) (node (lf 106115691405495) (lf 864791188308672558) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892515) (lf 1153035862943596552) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 1810581) (lf 954868683783176256) (lf 1810581) (lf 1810581)) (node (lf 99135754527527676485861384) (lf 7600923351756606799930) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792429645) (lf 1071950177185005610) (lf 68726792429645) (lf 68726792429645)) (lf 3228003)) (node (node (lf 1053936882281627786) (lf 7600896311467144855576) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448521) (lf 116010825539640) (lf 14027448521) (lf 14027448521)) (lf 13724918087124272316500) (lf 136349106503747))) (node (node (node (lf 10134560903) (lf 918841538850160698) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023607) (lf 1117004865827602462) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 74770817318920) (lf 1810635) (lf 1810635)) (lf 2105593)) (node (node (lf 1220629) (lf 105562780467230) (lf 1220629) (lf 1220629)) (node (lf 12953575601) (lf 954868679756480558) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 6789149494732342476814) (lf 16443580645) (lf 16443580645)) (lf 3178813)) (node (node (lf 352291) (lf 1008919575893114958) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 9150539925943575281722) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 7674728336952530599984) (lf 139104127393965) (lf 139104127393965)) (lf 3375481)) (node (node (lf 61026184060967) (lf 9150485864056349065240) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728707) (lf 14160461836) (lf 1728707) (lf 1728707)) (lf 16443547861) (lf 1008889885857439768))) (node (node (node (lf 110510650499205) (lf 954868685058244672) (lf 110510650499205) (lf 110510650499205)) (node (lf 1116998273120780440) (lf 954863188104085558) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305045) (lf 1153012773199069192) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 2080579607) (lf 123156846215264) (lf 2080579607) (lf 2080579607)) (node (lf 97926681079912863791333380) (lf 7379535399074901999670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 7674593222366639472676) (lf 16040911015) (lf 16040911015)) (lf 3408201)) (node (node (lf 1035927981061849222) (lf 954846689523646488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 7822347334334842257472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960177) (lf 8707800052675719594040) (lf 16040960177) (lf 16040960177)) (lf 10939924547)) (node (node (lf 105564995944592) (lf 100067101294622) (lf 105564995944592) (lf 105564995944592)) (node (lf 974937) (lf 1062965521677123622) (lf 974937) (lf 974937)) (lf 2039929) (lf 123156241842206)))) (node (node (node (node (lf 1597575) (lf 138550009159804) (lf 1597575) (lf 1597575)) (node (lf 16443187349) (lf 900819985864507422) (lf 16443187349) (lf 16443187349)) (node (lf 5973385289) (lf 140751649767472) (lf 5973385289) (lf 5973385289)) (lf 2056435)) (node (node (lf 147339658502154) (lf 1008918479804039244) (lf 147339658502154) (lf 147339658502154)) (node (lf 173731159212093) (lf 954875282731991116) (lf 173731159212093) (lf 173731159212093)) (node (lf 1153045214430691536) (lf 936823494652952584) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359007)) (node (node (lf 101715094446217) (lf 1135007171320184886) (lf 101715094446217) (lf 101715094446217)) (node (lf 13893165191) (lf 9150503894947532996662) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 8560118003799113007142) (lf 7181262891) (lf 7181262891)) (lf 3359067)) (node (node (lf 7046832137) (lf 1134990677302951960) (lf 7046832137) (lf 7046832137)) (node (lf 1071971074416656526) (lf 9298276015816687157320) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153052362061512880) (lf 140753461166140) (lf 1153052362061512880) (lf 1153052362061512880)) (lf 109964250185800))) (node (node (node (lf 4630814725) (lf 1008906378532118582) (lf 4630814725) (lf 4630814725)) (node (lf 105015777091751) (lf 954868679756480542) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 129756532932668) (lf 16711885001) (lf 16711885001)) (lf 17249001663)) (node (node (lf 114908697059465) (lf 864774701003046936) (lf 114908697059465) (lf 114908697059465)) (node (lf 105565935583414) (lf 1116992771199516718) (lf 105565935583414) (lf 105565935583414)) (node (lf 8929278100447367282850) (lf 855785088431357964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457327)) (node (node (lf 10551960982613777399822) (lf 918844284810657864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035269) (lf 9298023806540972556346) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639378441399468108) (lf 7674728333653995716650) (lf 1639378441399468108) (lf 1639378441399468108)) (lf 3244397)) (node (node (lf 130303739125925) (lf 9297996766251510611992) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 950357387037261832) (lf 123709085556937) (lf 123709085556937)) (lf 16712114419) (lf 138551552508028))) (node (node (node (lf 11208351879) (lf 1008913531397734458) (lf 11208351879) (lf 11208351879)) (node (lf 4362543129) (lf 1117015860944044062) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 6789068426640514777096) (lf 2056403) (lf 2056403)) (lf 2105537)) (node (node (lf 1243039678052057092) (lf 116557896908830) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17248559289) (lf 927851479636181038) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 765690006005432334) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 1400995) (lf 1117009265485086804) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 9298276008120105762874) (lf 13758980235) (lf 13758980235)) (node (lf 1648378493627318318) (lf 140749434224690) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3473785)) (node (node (lf 34637770743823) (lf 9150503878454858579992) (lf 34637770743823) (lf 34637770743823)) (node (lf 64327672045637) (lf 129756532932620) (lf 64327672045637) (lf 64327672045637)) (lf 8121147495) (lf 1135014318682636312))) (node (node (node (lf 900803497552822404) (lf 1116999922857476160) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638710399003) (lf 864793394579767354) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353237) (lf 8560054936911655288840) (lf 16980353237) (lf 16980353237)) (lf 3260685)) (node (node (lf 10268893331) (lf 102264245534766) (lf 10268893331) (lf 10268893331)) (node (lf 125907840344261) (lf 9150422830154240180278) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 8560081973902582349860) (lf 1908841) (lf 1908841)) (lf 3375437)) (node (node (lf 2617548809) (lf 94568200912920) (lf 2617548809) (lf 2617548809)) (node (lf 130306960629957) (lf 8265096213702441074752) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936145) (lf 1062953972912341052) (lf 17248936145) (lf 17248936145)) (lf 10939924510)) (node (node (lf 11289920813158002606098) (lf 112161729380382) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 581655) (lf 950360687853895722) (lf 581655) (lf 581655)) (lf 13872496543863466033208) (lf 11543101475)))) (node (node (node (node (lf 1335443) (lf 107214866432046) (lf 1335443) (lf 1335443)) (node (lf 134152768077972) (lf 1135007169977434142) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120967257) (lf 1062965522482430002) (lf 8120967257) (lf 8120967257)) (lf 16846250171)) (node (node (lf 43432789794827) (lf 1117005970372755534) (lf 43432789794827) (lf 43432789794827)) (node (lf 35738356244511) (lf 1135020367338766414) (lf 35738356244511) (lf 35738356244511)) (node (lf 942187) (lf 7231979435594699227144) (lf 942187) (lf 942187)) (lf 3490079)) (node (node (lf 2080595987) (lf 927843787484020794) (lf 2080595987) (lf 2080595987)) (node (lf 57729796874309) (lf 9298086854736732602422) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 8560226090190170095654) (lf 16846282987) (lf 16846282987)) (lf 3375457)) (node (node (lf 10994736881380318601250) (lf 7600878297068635340824) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 44535523156041) (lf 9298113888429124780108) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 8560226103384309628990) (lf 16846315699) (lf 16846315699)) (lf 113259361976387))) (node (node (node (lf 11074183301) (lf 1135007169977434147) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 918844280247222302) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 950373883738456132) (lf 761931) (lf 761931)) (lf 140754267586750)) (node (node (lf 14026940553) (lf 954846693550620696) (lf 14026940553) (lf 14026940553)) (node (lf 35738222010417) (lf 918836583665713198) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 140749836845068) (lf 7047258149) (lf 7047258149)) (lf 3277107)) (node (node (lf 1843353) (lf 1117002668415320136) (lf 1843353) (lf 1843353)) (node (lf 128106595131529) (lf 9298059835337991585850) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 7674674293757002055728) (lf 16980484325) (lf 16980484325)) (lf 3162479)) (node (node (lf 129754184655018) (lf 7822284261949826400280) (lf 129754184655018) (lf 129754184655018)) (node (lf 14027432081) (lf 950373879711924232) (lf 14027432081) (lf 14027432081)) (lf 139104933028069) (lf 837759151089598488))) (node (node (node (lf 7305658333200028598407) (lf 1135009369000796218) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953526455) (lf 102266124582958) (lf 12953526455) (lf 12953526455)) (node (lf 2056347) (lf 6789140484234552836104) (lf 2056347) (lf 2056347)) (lf 3162371)) (node (node (lf 1253525) (lf 11543904302) (lf 1253525) (lf 1253525)) (node (lf 581699) (lf 1135017065582231598) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1062927584633257998) (lf 15369543845) (lf 15369543845)) (lf 3506497)) (node (node (lf 11611185285) (lf 1135043455203901560) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 1062950674377441336) (lf 1958119) (lf 1958119)) (lf 3219847)) (node (node (lf 61026049777679) (lf 9298086838244058185752) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 950352990869733412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2040055) (lf 100066497314846))) (node (node (node (lf 1006739467) (lf 1135014321366990912) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550665754) (lf 1135009372222488634) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072797) (lf 8560081958509419560968) (lf 2072797) (lf 2072797)) (lf 3293455)) (node (node (lf 12282159239) (lf 116557896908846) (lf 12282159239) (lf 12282159239)) (node (lf 117111747289221) (lf 7600923349557583544374) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257865) (lf 1153022670682914852) (lf 15638257865) (lf 15638257865)) (lf 3440975)) (node (node (lf 7046832167) (lf 927836091439497240) (lf 7046832167) (lf 7046832167)) (node (lf 1062970472298815690) (lf 9298167925027583557696) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906709713) (lf 1062957271447273532) (lf 15906709713) (lf 15906709713)) (lf 13087637648)) (node (node (lf 16308953267) (lf 138550008840222) (lf 16308953267) (lf 16308953267)) (node (lf 1777863) (lf 950373881993625642) (lf 1777863) (lf 1777863)) (lf 141303956283577) (lf 105564660326464))))))
set_option maxRecDepth 524288 in
private def p23982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188c26082970a6e1b4a35cc6170b4119a664b81e7195a32a431184c118a232941b586b90a6f19a439c85368d73329416e8c51006232a41b581e7195a13040ee8c7d192e0afc31184a902c21ae462c820f1906166c37482ef06361d2c2d685ef0be6329c28584ed02f631aa374c1e7195a325c654862309821ba433287370a6d1ae61b5803105ba188c26083d9052e0bcc6ef86d08953079c6568a950952329401f8c5907b22a5a356c75d0d9d19ce3a486650da20a5a254c1dd18fa054c0b184d3032a329a0f3cc9718a21ccc138873d03ba1ab463e815303ce021c0d884a91bb231ac10a817b1911079e62881dd18fa315403f8219042a3164644802d057e02440f386730ebe1ae239ec6ad03ba31f40a9873d04e23714635874702da004402b870518aa07446554dc583ba31f40a981cf039a32ac62a80870e091d1e0ee8c7d02a612a427781b11956021c0e88c548e7b3144399c1dd18fa086410a821118b23224641802d057e054406382910d9e1b4433086650d761a1454d825101a906ae0a9827103551ab63368c75029e077463e8c970e660aec35682150cc2322436782bf05211cce63a82791bf519b663a81dd18fa37140e4866d00ae3152336cc7503ba31f40a98dc5039605b42778caa8a6b19b439e44b981020dac6e881a287071284336873285773144113c0810339077629a815303ba379463a822719420aec0b1800902d20904641838304f2325a1c1c53503ba379463a82271942054c15d8163001205b42778cab0a2605a41208c8318a202041128e030706316454d86bd0cca1abc0d1422783ba380c11342bb8706316426e8cad0a6a077454a84d3068e37d46ed8c89194e17cc25c84a31bca31d47018ca5006a0b740a9816b02da011402b8c5501061d1c6f68ca10482320c063859b000e16bc15d865e8e8f08941c18c5909ba32b429a81dd152a134c1a38df51bb6322465385f30972380c1138ca104821d1a6f2c1531c02058c25184a51bc9380e29a8153029e054463a8c831c02058c25184a502d607ec0d64e018012002c0b684a9035d37b613a8c968e8f320c2cd8a9b0b5e1aec15dc75d0e8d089e1c18c590a6a2a546528227195a0f646f68a96844f0e0c62c85351bb632241088c83192e031c1398227057607cc35d86611bff1b3c1484dfd8a3a06ba54dc0c703e51afe33486be94db04a414441dd953632b46f68c971952077463a851118d605341c18c590a6a376c64482111906031c114827903e61af433286af14da068a0eeca9b195a37b426e8c6b0a6a054c0b18ca902a6002c02181af18a232941be852306d607746554dfb8422320a6fccde70ce137de171804309be0c126fac3d507b232946f9c2e30086137c1834a9b98d614d46ed8c891536060c6534ded8b0a32ba54dc38318b214d454a8ca507b22a6a54bcc51194a2efc654837d06d62a5c23c83ea9bcf1d743564a9b992e314465285a30b02162c654837d0c460dac54d8a9708f218d21c1c53502a600fc1c18ca909b2058a1c1cc51070631d401f853502a6058c29a8ddb1912054c25184a509a6329c0c18c6b1bcb05b400881ae870702046f28c9686fb0e0c227837c9bc736fc09845359bc6329426f81b91952325c62881b318ea057c04085111bca31646f38c83042232b42608cad0c46316401680810a222efc6f685351be302646f7c73b0cf31c7433c4ded85c60d7c18283091bd710ac6f4c47907cd379e01682e30102053c13c80c703461ab433086710d06026406b835f07aa0c226f2c511029e084c10782191912320c65682790982188c2cd81a30d5a1abc33086650d9e1d1c35e82930b5a093c0fa4de398a206cc63a8081037232a4288814f192e130c1b580311bc6320c13c81a31bab37543564de380620b74107821118b232b41ec809905e6378633a8ddf8e9a1ba26eac6611ba9376e0a98a95194a376c0058025007e31641048215190632b464b8151018e166c1ec80d70d06198435d81f904e209e40d58c749bbb020404c4ddb952a32940a981630426082410a84a50972136462c8c83195a325c65480c707b205442cd86230b621d1c33086bb03f209c413c81ad18e92a560a9804309be058a536c08118a10776531880303aa077c63a8c5503ba021c0d541dd8a4632ac5318a9518d607746508165056a29b2352c74d0d492a56291852714c62a5425488031bb3015c0b64a9598aa0e5c54a80a513ed375e262803302b9375633880988e5f199439784a09ba7148c0d74dd18a661ab43ae87349b9f1db434b40af87f61a6c3aa8712815b02b400880ae9b9b094c12e899a9b9702342304dc9810e14740d84dc7858e1d4c3aa86dc89271254249863d08b60e4a6e2cc6b18fa071463a433b82fe05cc631433186760cc42084dc3851a0d3630f861d096d0d1e1a683ff068d148617183e109b60c2228fc5210a3e11826e0c439023536fe0928127004536f63908dbb8eca1c226dcc7650e4136de18783989b6b186c32043b7876e11c424b4db38c2a18ca6d8c35306f136be6338c79030631fa382c52303611b9e242842701de096c09c810f0a971a5c3b6868a8a4b06ac0d781290a4a149c23043a986420bbc1d482878dce1d7c3824285850e117c142453d8a7a152c25b4dad884e09542fb4dab8546369a6d4c481082a118c2464da781ea04d2244c4210911) (ReplayFast.packedGroup 6 0x1d6419585fb05d2168c1f14eb18786239274dc42704ba01a427d8e9a9d5f1204246475784a617642fb4107879a109c12e84fb1d5e17e41fb87570eb21d1439486f30d260cac08382e9019e0f92757c42704ba01a427d810f0dd617e2756c48501de04d235bc3a30d6d1bc63aa86f09d5738f40834ea9884a043a753c77d0efe12da74dce9b021d3a960f28a5e8d7b1d3435e4ea38bc6099c3064e1b8a56386a750c5eb056d3a7e1298e9d8bb217e22e6c42f0b990f761e483dc9ccf12147334e9b87f217e274cc259058d1ade186832c83c31d1435b81e09d2f0c3c5424e41885a390274ac6471d27177c3044e918c8e1cca723c21d1c8e087a747c6c5046538fe360866b800e1c743354245856a091270ac4851c7d17362e68e149ba7055c6e94e8d81de042a745c2a514b93a261e480cf07bd369e24282ad1b4d37f61878e2e8dfb1db437e411182ae37f2083c11107e2041a720c3cd1c813a1e1e6873c9d0b079446f4e838806103c3044e8188f61514315424583f6091273fc6471cfb177c31f4e418b823902361c2330d861db436c82c69c2b0f3423b8e149b5f343c0cc8dae9cf705941194e79875e36da73bc0f104620614087475f890a1d7a122c26104891d2e14f80ef05861d2c6544e758ec61b6a739c4271ce538d673185f681d703ac71a4e078c3604a47034e55879a11e472a4e7382161bac2fb4e718bd639363268e4c9cdf114422982889cdb0f242d583de9cd717341f34e69851e0b0a399c2b50e65399e09a874b058d39960fd8261043d398e6dd875098b3120420f846718b137ae1e68dea8d971d943654e6187920bac1ed4e5f8eda1b0a72ec7510bed1c463b6871107f538762f285e9096d1b8e15186e31c39396e0f8822e9cb337b4163466f88fe19ba6f4c3cd1bd1395e1e68e5581c210bc1f34e538b4617da656c3c10862125a371c697051e32b2370c6e30dc1376e393828f1bb51c063a287009ca311f42a28e4f877e0dfa726c6130c7d392e2e684770c5d39261e884609c8f03940b14e4588e20ef424b4e4387ee0422720c47707cd383e36c86df0eda1ca434b87271c1e04d271fcdb901de1cac09a86a18dc61a82362c7550d8938f63918e3b8eaa1a3a71cc5e10bba12da71bc4731c4138d606e80229c6711fc719475f8ebe04d26edcddb058538ce30a862e9c631b6436f876d0e521a5c3938135088612323a4c74d0e9138be2b183929c5b03c41548e2a9bf71204091848b0e3e1db407782ab1bf5380670086969c57108424081231c2604d2714c6190c2e12da35cc3d10d711a7e34f8ddb0589352e0ed8d4a9c4f0f3423a83e69c4b04a4711c47d026138861e683e69c3f11f41d6835306f5387607a8ca89c370d3c1c04e19879a0f8a70bc7290e4d385607083e69c27152c0854e1181de32a203dc313082101e603c800900f531462818c509c1f0fc424645bf8b6e171425b45b38c9e177c2d985bf0c263812706c1fb0509382e308828f0c4d382623f86309c0f07ec1444e058c7a380e2ad855f096d38063b6871e9bf71a5c09a4c8388360f246414df59b520b0c6f6c7271bb71ca436f4dd1886e14243064dc588f615143184db988421232656c76d0db20b0a655cc550c4d1d8e3b287629953121414f812302691c3e38787290ed2189a377c7090eca1bba385c7550e1532966de8da899070f7c085868d8e121d943464c6b8c36177c32982b10c7d3166313848d18ab36e43b14c518bbe13f425b86190ab618f25dfc7290d3d2a5e39387290eb11d7e161874b8d2e1db436c424581f617ac1224747885611e41f2473d88ea0bd41f2473984b6109c08744f389e613c420847338c3617ac31f437382aa13cc1b946eb8eb21ca4349433189a20cc428546e981161182369c51303b6020c0d046bb89da3762356c0ab0d2b0154208449387fe100424946738e821b4a337c6130c5d19b604381ae8cd311fc31746658e3a1baa0aec14b02b919860bc8c6a89d313a425b465f8626008a316c2dd07b20bc2307c07f0121181e21584108a4314ec25b44bf805e0dde0a584bf02b90dce02e816e85e70104290412d8c0e1004307412b825a04ac01142bb8cbe001a14bc12b0511079e3a4874d0e6d077616e84c707b20bca0d5c37706e61182012c1e7195a0a5c64482bb03ba00fc62c81e7195a010c65283d9192e009400582971912057c1048c8302a2031c06b86830cc21aec0fc8279035631d22d8c75d0d7514c6087866f0d2907760ee8cae8577166c1048c8283bb07742d88c59052e322464b81e7195a054c26c8163036e082463a866d1906053c13c859b018e07e415d82cd8d7a1d3435742938a1a138c29884a10e6a1d7439641dd83ce32b464b8ca90c4613042d88c59052e32240ee8ca70c0615c465582090a1a320c29881510b36031c39a87370cc2199435d868503f207dc139822519420b34628826f005a040c06a41dd83ce32b464b8ca90c46316414b8c8903ba31f427b85930412320c0a8859b018e18e46508273057a07e414986ad0d7516c614b8213191114de31684510c6912a60168090852f0a5c0ee8c7d195e06542be8ca686130b8c18442978cd2010c17181dd18fa325c15f81e7195a32a431184a902c2130414b835f061237dc1ea842b0a6e083c641859b0ce616c229bcbbf1bd10a5e0ee8c7d192e0afc0f38cad1952)) (q (ReplayFast.packedGroup 6 0x3b0625b8ebf86b215741c944ab89561742377c6ef07b507f607e81fc9d7b021c6e946ff8d361bfc3a246eb9d2e1bac535451f9c3a18f21c8c51f07220d7274ec2551d393ae618783949cd710ac7354eb185d6383a751c35706f53a5e0788255021d39fe186838a8ea703fc3a94e778866197424b4e71823a398e06781309cbb373c38f8eae9c63168c3194e0f88c616ac6d48dbd9b7a0f6a6fec3dd1b761c847574dfb88fa378a0fec1fd0199379626d83049bb3398c1ed4dd786a60e4a641c41b0b5611ac1ef8c831b760fe472e431d8bb2106c1e485ab08d629ac3a787510e2236ec18e83da9b9b0d441c54dc9813a04ca6dcc48b1b7a0f7a541ca8307d51c5e33587169b5b0aec3414dab8b5629aa67dc71f092131862b18c518c2618f22dcc5b90c792a6e1a88388951301041824a878cf2026a541cdf704451db61288cfa8ecb00e401e83e48ebb03fc3aac05308211d4e07e80228e9b094473b46918c9e1a423a2c4831d2d12e626184b887530b741d4469388761a4a3a1c4811c611d062408e0e8a4b055c292473f884237ea398c64f18a11cb61d78dfc8e5309646e6433b82fa0cea38ec1511535089e0a782268297052c6eb4137890a04da248c481092107de0a881f683eb05440fa41f982a207e20f9c15103e506860a781a0833b053c0ce41a3829e068a0cfc14f033d0bbe16e82ee85e30b74178438b89060e2a1efc3c907bd0f6e1e483da891f12042474133890a04ca09cc48502710e3e241838e8713120c1c4438d89060e32333c7290ccd198e3a686628d0b1d3434246fb8e8a1bea1fdc75507f51c6e3aa87528e271d9438946f98eca1be238ac76d0e291b263b686c88daf1b5c3a146ed8dae1bb233fc71d0cfd1a1e3a0868689431d7425042bb8eba0aea38cc75d0e7d19f63ae867c89431cb425047178e621282225c71b08951c5638b844a8e271c6422543fb8e260fea333c71507f5001e33380068cc7198c0034a8181ea04d6242813494ef1084245c481091529ae2ec8dac94c312146d549f388763a8a3a3c3cd0e8d077601a81dc8da7053c369466d82ae19b24bec1551bb11ffe0ab8dc88e0b055c382430185c60c02183c2e3060d16861e885a0819b0f4c066416382a6058a0b8c15502e105b60aa816c82d705540b5416982aa05a21f5c3cd07d50f961e683e487d30f341f4435d85ce0d72181c2e306050c16171830486330b9418c41b182ae06c20d6c157035906be0ab81ae804b009463047098c2639fa35dc2b31ce11ae62f286b88d2f055435d448d836637921dbc431076d041e083814311c905be01e837a820f1234083897d02de2392347c6190c2e157c62885bf025905be544816f15021ffc034842108c636a438f87210e461db43b287550e121a3c541825114d627cc34b806901de04240678a8714ee048c75682ab14c12a0e541810e950f0f2409481fb043e04c42d1847d1b720f6a3ffca8707cf10b41f3416f8ffe10dc28483c30c9e183420585e30bc20d2c1a18a6b00d62a54128816f19fe35cc0bc8d189c570a6475643e788f20f3407483e698630c442084a8d85d60ca2246ca89020e30c41fa897d090210845468467091a098c53580f104921c8c3aa868f0216033c087806111ca01a47158a809d2f04cc223838a9c5714241e1834b068e102c20282e91c562a1c23c83e78b8e0f9a715c7210eca1c241e483db0b46193c3024cfb81e212262108481021e38f42444c3192fa10dc540842d150e0924131806914d603c4617c421100236a2545c35306fd2006298872a8e7b03bc7154727886e1964315c5090c090fd623f85c30c26191c3174107951225f454581070c562a3423383f50e7a119c12e842109021ffc400848d18621c9c3918a870e521d541e6847901d21d6434783e51d7e17ec2fb82fb09ee0fe4087806111ca0f0c1a583131bc51cf62158c31150d18ae13786490bd63ae2083c97d15162a2408384010e7a2a0421e862b151a2a1623383e28c5711e44be8a81151613ec12e86490ffe2004309863d0ac616e4542862b074615a42b68d6c950703bc4f9473d92fa2a2c544842b150e2a0c39e84011d712a0e2158a8715162a244be86490e7b30c4546410792fa2a2c5448107185e2a342338c31150e0f3423c8ebf079a09742108481091a1c9c39187290eaa1d6434785f70bf60fe427b810b021e033c03081910e7a0f944728a83152a0f0c67d834b07423a5a618c3c908ce10846d487210e4e1c8c3b287290eaa1c243ac868f1d6130be4be8a89020e19245458ebd151a09746178c3108ce1084240848d0e421c9c39187650e521d5438487590d1e3ac454384791d7e17dc2fd83f90216043c067819107ca2a5467f4ebf88f2168c07483e69d6309742d583db0bee17ec17483f909ee043c0308eb1068d172607882328b7317242dc8e029d7b3ae43ff88011d77184c23f86351d6a18c275cc7ff1002184c31e861308fe18d4317832b8b76380a083c97d15162a2454084fb06562a1c23c81069d6f13ec0834e6b88f20f340748e6a86572a04545897d065636a275ac5391c3918d629f85cb0c693ace36586989b730bac54146f382ca3472349c5df04da1a46304860d0b6e31421faca8107c712046dc832b8e4e1c8c39487550eb21a3c74d4107879a01a4213825d020e0fe41fa810f0d221a4c3a287290de6) (q (ReplayFast.packedGroup 6 0xb9c23e83bf06f53c4609482b11e213c2e785889698cf11e46334fe187763f5a687c2e318cd33c61dd837a905b0f0c7eb433b905a343c19d8cf1031231b20d6c1ad03793f7e1e782e51f9f17ac7e74fdd88fe0b9c1e781290c2a11827edc39d1e563cbc7eccfd907420e944424fd991220e8c4404f2f85c60b9c7974c67885e319a7ebc2e305ca01c421c83449fab0ed417382e51c5d343e4168c7f19ee05dc6874f2b85c60b947954fd3885a11e41f24fd188760f3c17285e31f9f03ec2084e958b8610ec1368e949f9b096c7b24fcb8c9e3b5a237c46f07c93f261f083069f8f23ac05288de9f8b029409b44418882112470a40098012002c0584fc382b2055c1464fc18b4212da7dfc529096d3ef602880729f771d0c1634fb980be008a7dbc4ed02d53ed62cd81f89f6713b411b816a9f63048c7564faf89a63eb601d81629f5713bc0b84f959f2a05727d4c0310c1d3e9e276805102e13e9628881a09f4713bc0b54fa180ae05a27cfc50d0a653e76028816c9f3701440b44f9980a23e5e276816c9f2b1aa433c80909f2708441234f9180a23e3e277816c83af075c04181a09f1b144c0d04f8b80a2008a7c4c21302613c1e20a8f069f0f380409c422d89de25f2115c22d07f208aa6f0c18b032231e224ec03105de378404941b58a3a06d43364499893212742994f85810207140d04f83861a0e8c1c54f81885a11dc2e08e1888eb158418a839285fb11d41a983ab0a820bf41bc4f7f867e134401e83069efb133426a86049ef710741d1848a9eeb1074248429389760a4a704c3ed07ee122c7008134835b070c0d64ced807a134419f830498cf03841f24c5b82ae054c0dd482d905a062c0bf819718b520b6416819102f2319a416cced18b920ae415882d1c391936704864d0c26392c7ba8f7b0c9a184c2b786409c1319343098e089ef70ae416d826904c93de608a80729eef005400b8e1c9eeb1934309847f1e9d34d613c8d349b7310546dc4f73855a23da7b8c82b105a380a7b7c523035933b60c28cec9dbf13bc76f4f6d871a3dae21f848a9ed3190432185e91c5136b6232848a87f700a47568139088a048408f804707f6035c16f8dac8b7318c42dc862e9ecf05340a882309ecb109c0854e538bb2109c76881230d36384c38d80cf1ca53d8e1ad80229d0f10ac7434e3f9c7e07e22dcc6130a7e16e27b0ce1d0c853d7e30886269ebb0ebc2b185969eb710847574f599e522a02054c31701520e527abceb304fd11ee23d8f558a9e18c27a9c3a11ea30d441c64f4f8a8e18c27a6c4190846272a71ac5ab1c6a0f6a709c0f51c262a027a5c6190c891ffe0dd87ff03853d261e183469e8f151c0e14f41883e3d027a2c0ef1c263ab27a1c04106113d0620c842713c13cfe23483de9e7b278c2108ba89e7703c40854f3985d60f720d7c00b035d3cde0d384b69e6b10642d5846b1c853cce18783af06953cc615180f50e860b0a78bc1291e210bee78b8eae81cf0bec07387469e5f11ec2a283789e5b16ac2fb4f2b886e14241a1468f8bbe18fc34786429e131cc40964eff877e031275dc0870045128625086e484cb041c0a281071d76099277ec3ab072d0cae195863c9d7719bc23f864d0c2618c426a81410b763aea702c53f1c093aee3098efd0c7a1df43bf8eba9dfb1df43bf8e029c9b19bc23f864d0c2618c426a8129056236d41458e4d0a32055c2038e1d0acf0b9c230426584ca041c2b38f09020e3bf477f4f278556339277ec14111da3c140a080ef0bd60acc32b8da90e66190c38f88e30ac6373c09188eb11be029409945679e123bfc2b381411df91a466d58a971b5109960838f09020e1a4415982651e0a159c2ef86530c8631ac0a08eff11ce238c231856311d6237c1d1873e84cb177c32982651ba11a460838f011e4e3c140838567020e05043484f0788c6122a348c3c9090a31ac2ef8eff11e61df43bf8f0711ce238c231861102463b4434c8dcf0e261c7c1a7848b073a0e8c13588eb0d22158c1ff83929e5338046d44f278ca63c962ef826b1ba13c8e2d586ea9e4338a431e4f1f9b520aa4091871f1b9e2a0278ec123055604da77ecda90e461c6c4798f071b563bf278dc5a30cdf19343374289841a0a2278cc519096d3c5e54b8a6a9d27194c7494f15801637ea789c1fb1e23186c1444f0f9bc20bba786c47d08c13c2e23e83809e1305044574f0782822382782c141118d3c0e0c48d429e033c044c0842115413c0620d841513053bfe0a088ee9dfb050447846ab82ba1bb43554567828223b22b2c5670aca12da77dc4d706093be630887149def19447494ef58d421d6a779c7591de3385c7574eef8c361912776c40b06953bae18783929d6b158c31e453f8a7e3ad2774c3510e293b9e22e837e9dcb136c1834ee3861a2a6a770c47d1c3e0d4c18384d706fd3b7e02b81709d3f13ec74f4db1875636c276ec64f0bbe183276dc5df0d213b6632386131daf177c31e4207840e168276ac4df06111c9638087249da70fdc1c548e587422a6a083c10702762392768c2a902462a02767c45b0c65390e71a83de865f0a64321432d865e0cb41ec8e429d9b19cc0034ecb88fe3b2607481309ca7394c7104ec78c3618fa762c63f0c7a0a642a98139071a01ee380869c80ab015403d4e898b463a22761c3f90bed07fe2f381ff0b41) (ReplayFast.packedGroup 6 0x36b2129c0cf1ba617640a080e9117e094c79a45058cae14126e9c0f5200e095471e8f64865f374c15782fb065e095473986571c9a0ac478b820b15d60ab46b14f4989ee01847a44e7385f60abc19780cf04aa03d42ec8f651ce61a2c2d18dcf0cde3b445aa432f865e374a6dacf411cda2782197c5d9019e095479a814101d2255217dc2af05f636d4197814111650cbe19782ae9b6b107c06790070e4638ec12e8e8c8a3f0694145432f81d2381217dcdd305f6206c28f42fb82820cbc48942af85f6396c15782fb1b6a3dba810c3b5072d36d632b82b11b6a05042b180ad12020ab467280a5129d407e23c900b9bd6402a7f6c2550bb21c6c3628a6b045e168c0f8821e8a0b158c2824f6f9ba63dbc0a089229edf0aa412a842701ea1764768869b0e3638ec3628e9d021e3d9e0c282329ebb11e46f583eb03e237dc1104eb58c2618c272dc14111b10abe17d82af1ba7050446042af85f60aba675c4fb08d20bac6ec42af8a3e0abc197c25f04ba0cba28fc14112250cbe15986570bd61c546b186431ac207a47b78d2b04ea29ea17dc32f05f6147c0a088ad0282107c6758dad074a2342675c7230e363a7427d88d08a3f050428f474d88f20faa28fc51f083e11943a68ceb1fda122a675c3a511711d3632b901f203a3ad42d584010b4637a445f451f8282401c391871b14d6168c337841f0bb23a7471d871f1b9e3b4472f851f0b561d34493451f8cae401c391871b14d6168c12a80f5083e38ec0878e8d0bb21c7c72f8f671b9e3b4424083fb19d60ab46f48401203a23da17dc32f1ba60bec3a345058e5a3d7422d83590a0a147a6dac2b11b690bee0a082fa8cb71b1472d42fb883e0bec7798a6b0b46237432d847f0c5e3dc622f81309de7119477942fb883e119417d85a30b5637ac46b4dd38282374c7b89021203f3ad42d1901f11893dc67b890219ba6405e20f84651d5e3fb638f8dcf1da222d27b8cdd31d6a168c2d58deb117d3ad620f8657056236d42b18eb51b5a0e8445e4eb58e461c6c3ab4dd3a00e1c8c38d8e9d14d6168c6f58141083e168c3918e3b0e3e373c7688e5f19d616ac6e9866f124d374e2ec874d85623c5c0f8874c99d7107c12a87231c763a3474b85d901ea1c7c72f8f671b9e12041fd82ad11fd32be1558fb09507195c75a481b8cae1cca16dc1e905b51d1e0a088ac865f050419788cb0e8e07a4463474784be1c561598fec865f050438a832f0e8e206c159835f08f2097c54185bd0b9e1dd43b886570bd6380c321481b8566401c38f8dcf04be0abc40d83a512363ec415588fa90373fb403c86570bd6190c2bd8d7119d6041465747478e8e119481088b3120e1cfc47a474788f20f341af81290cae0ac430d8db5201e11842ad856306b90cbe38a842b1bd61d1c7f485cf0b7a206c19741fd824a07f240dc25f05664092197c7150e8e37ac2de85cf08563fa423c83cd08ca107c75787230e361c7c6e785a31ba6195c81382490bee174c1fc881b13321ef40918e03065e04d240dc657202e190c7b88e031f620aac40d5027a04a405c45950258cae0b6c0f48a95043605647018f68a02f0a647d889069ba704a41588f17041a195c158861b202e403c6da828b03d2374a811c5a31b7940861d2890a8e2b381438a501b87422532157c2af025207ec73781309c0b097c159865705b607a413247158282406c48885d308ca107c757871f1b9e232c4598657203a1c544838e05122d12260308488a03b0ac4763501b9222119420f8eaf0e3e373c80d901d1196245c45989071c0b3ec414c864c8fc3195c3ef87e1143e11fc33786130c6a16ec7028630a03b406c80e501f8cb638ca80ece4d122d406e80d871591961c54483501b88ca107c75787230e3616ac2fb824904ca40660f490178cae0ac416d5015825204c27a1c4d71e85404e028807486c31d8c6dd846d083216ac1ed83611ff136f61d282eb1b7a122a807c61b1b960a2a38ac46d083e3abc1e48e0f0b561c52710d00f1c411c5639087630e3e121423681230c221c541b0c3610c49404612a8e8ca01f10ac541500d8aca3bba805cdf707d540260a9821a9e373c6c535500788ca3d6a802ce8d200738f47ad50018a5638c27f3c28f0e9501ee03d838a9ab3048c14f8e668a970a7c0778fb10a961ce2699c47308523f9a693cd271a66356413c8d769a4f400469682731a4d400613e82751aa93ffe17283cf0821376620c8dd89ffb319c2178de51fe93fee0ac8155048d3fe61e484690e251bbe211846d05d616ac2fac6ef064d0fbe2fa83ef0bf537666ec85fa9df3048c77c4ff78fbe1f840114ff581c237a275cc3b11d713fce70389a69fe311b41758e349fdf168c7e4c473085203a47104f3988d23ce2415c5eb10551bae21386ea9d63107475846938c9e1a4a7bcc0391ef137860c78de09b73118c6dc4f3d9e823cf2707c4151c1d3c4e15a8f129d3b109c74e4e4f88fa393a74bc4271d2d136e26d8fc89e9b109c7a64ea388fa3a8a703c2b51c0d3bde2198ef688df10a42374f6384061ae218bc399072e0c5c7b14fed8cae0b6a2f2c5e90bca38a470186408c0f0f34303438987460c341c443919b9e12143088ca902460fcc38a408988c202241c84feb8446086c2ce85d09fd30b8c23c8fe781d20f927c1c3511f053f961e782e50876177c2084fe385c6)))) (q (q (ReplayFast.packedGroup 6 0x22f4186839f09f61bba2d3c6ff08da169c0068143117a0d4438584f911691c2e1c887611fde382a37fc4730925169e0068143116d13e609484f8801b11cc38785a7207200322d3c00d1c0e04a427c85a704b603bc23984850dfe050c21385ef0caa124c056870b014a09bc66e470b929a243c4a9870b12711bfe703812909f21bfa385c5d91fe11bfe213814311fe23ec48288f5063a3c8a32fc2e50cbd169e239870f0b4d1bee0d281be8b4f00347038143013e169c12a89088b4f003409484f91c0e050c4978929084e24242ec8ff1126913e6074847302610a4e32a8732801b003414984f88a33029447b44f988e6050c32586130c621e243c68e1285270a4c12d80ef19521a6c38d800d084e050c239864b0c2619a431885a30b9616ec2fb85d30c7a14647a7855f1d4d0a4e0068143013f184c3c78793205900363e7809f09f2096c077829f19521a6434d869d0df236ec3788e3b0e023d942138143019e11cc1af870f092600344ac84690df6169c1ec89410f6a1ecc4a98351061a0e7c54d836d05260c9a37dc469084e0f6c1758940801b11cc3878fc91a6610a4729901f1bca16f41718917001a17ac6e544f98286249a04fc7cf1c6a027a051c6dd058d027e23981430e1e124c12d8fe708da03bc21389210f161e1c48d891f0b56320c175839f1fe20c341a880d101a60f6c6ec85d70baa1c3438584f90df61bfc1b6809f014614b438b4e3588e61c3c214825b1fce11cc0a18eb712351f3e3e7814312691f3e3e781431c6a40be239870e9c6b246421384731c69390e1858fb09c6b11b44978e3507921c1c17d8351125a124e32a85630766124c24b4e3588da24bc49485ab1cc115962b2863c9b9704c422f8e030caa18f23e7c1430f9d1f462f5863c8f9f11cc38784291d6e24a2387c65519590c2e1558ace80970abc18589c10e1e012c4f49043207a2784234825908fe40f44f0903f019e3d0470389a30bb2390c2d185471b6514966e5852480971c3c18587d10f9e0abc4e0848508da40f47a089e1079216ac70389a30bb2093c15180f50bee390c71a874f006a373c38881350272012c08f81211ebb001c34380d49b6b176412785f68e1f410c185870f196227a2387c30b055e270412c830b08da26cc15789c1051e18443878123205e12141af82c30ebe1b6436d86dd07e20fe436483610e3617dc13f89e10b463d72387c0cf01d227846da85ab0e1d410e18589829ecf0d447fc46c384b61c6c71d86c51d3a3d9c39c430b86161b0c658c47f1e9d1b0e185847f0d8632c481cc129206318547e18fdd205b11fc32486311c2714fc1954cb194f6184c5388ef515cf168c324862e8d870c2c23f8f4f061617ac405880d0655199e1e180c48cb703a480f43b188a23dc2185c2af0292384c32d83b1206e096c0778427055e17bc1378667061640f436185d919622b9c79185ab14d61d3c3ad8e5f0dc208cc0be82c69963176412d80ef20723f340678fed0dba079416346c3a06e199c2368ab5164216ac0f28e67058e112436d8dbb0ec60f6c312836b03d632c2333cb2715d617640f281650d8513560508ecd0529111611184d51fd50c2e12d830b019e03a46418aa0861740dc532825b01de109c2428a710bb23fb434d86dd1b4e04e41638445013a02940e68a9d04660ed42b183990d8e0c2c3334e138cb60ec412d82af205a052415b903704b617bc1378e13158a07940f58d3c87630abc1d88148a05b2aa45a4cfe714f50ec6703865b04b603bc157902d1c262b140f282c70db21b746e7871b1c7604e474d809d014a2cec5a4830f0762158c1cc4e1381de3f9c6ac81e515d5196e12e8e130cb60abc5688e07160640c43248e32a07f04a481dc47f026140c615685d901de168c81f45e98bd21912709c42720620abc599812301de17bc81d8b031da2384c820c69b019e09bc7f6503b855e196c43a88730bd60caa77cc45d02610cae309847f0c9218d419586688cb70abc5bf8ef9160640ec32d8b330bb203bc568903d16ee16ac81fca6b0e9e397c73d503d82523b2623c8ec8a0770abc77c8b03055a2b4280fc5cf1bd1196e15485d901de0abc1af8ed11dea1a6c32d901e9df3381c77c501f8b4616ac5bb80e9203e088277cc2af16fe0abc599887510e640b47d886990d36409438d8e3b0bd62ddc23c80e91d362d7c0738de301fe3be281cc2a30d1638ec6e78e5f0dba04e411981cd058d40de15282a3156940d60f581bea0670ec46db4f4f8c2619247a741278e0a3c6c09384609bd7168c6f55031855e40b2810c563204140be4e0829f136540b681682a5053e2b12816cb3320570aac568502980d2043a813c25b1fcd0abe09e82aea04b1214091861106c1405e02680aa9dab010c76a500b8ada18f27b7c2cb0c9938de23c813080b705a40b5805b09e537962148e371bca11ba78dc08d03613be618986069deb29ac77a8ed09de710647364e058252186c1454dd38c360a2c80785248fc30134039474788f20854805432f85562402157c2b9028a0aba17dc4851df10abe15782531cb61d1c17d832f083e050446e8ef31e350cbe074832f0d761f82197ce05143d0bee17d87470bb2033c12a8f35028203a446b42fb81d2050470288ca84a70abc06782fb065e374c1298f6f028239344624f6f855e0bec1978141019e374c80b4e738742) (q (ReplayFast.packedGroup 6 0x418480a80cf0b4a119c55c8f2d10361c8412d82550be236ec7258b008b4b107c4268e3b0e463abc6d4844316f61694591484d81de3f347468255160d206e20f825d1e5a096c12a8b008f9f1f3c45e472d9b52279228cc3531df9097620f8ab90e461c6c2d5825d0bed094e3968519090e04f415c82530282371445d472d8a32121c09e82b904a6050445d85190e591e6620f8ab90e461c6c2d587568e5b050409e85ef0cae1cb420f88c515721c7c3918dcf0e361e644598ed1116a41ac3ab4799917a195c40d82b3116a22c405680a51e4d1496427884d20591466243813d0572094c0a0851908fe37147a788e88a3341bc32b8487027a0ae41298141083e17bc66e8525056241c4493872d1572380428c45258282121c09e82b904a641bc66e80ef083e17bc2428ce515721c7c3918dcf1c76149448688fd0f3241962ec82550d223a5c15683fb1e59149632b814108fa1cb428c81290c36407478b828b080e14942a481e91c46083c0e14519920e23dc48f82ad0a31339632b894b0e5a339266ec6570bde048c832872d015a41cc70a890512a6245c67280a504aa0b2c66e507385560aa447a4ce5815a24144a98917055a0294672506f8cae0acc2f586430c7e1aec40d8487027a0ae4129814104be1c542b7857b20de41c6832891ca0df116c228837ea0cb048c4a5906511f941b623e845d070141ae2d588bf08fa4182834c2ab1209419e71d871b1d3507f606d81fc8a9b11f42a681c309be0e020b7c16f026141961558e14a0a305840e14f6b8d3a373c380871f1ed60e2a724c4751c913afe22d837f0772117c22d905102610e3631e863f0aa60a647b681370886111c2458725071914660778fb10a3204e26d8c3ab06a611d41878ebf1c92150417b8db09c9312dc1a68e489507110c245472da0c6102c3968a829edb1a746e787010e3e3db2396c3ab08b6158c23a872d0c860b3c2ca85970a82142a831c353075638ba830c0e92029417e1da8e2e9c9711f41ed83df05d2033c68fcef906f534160748e4b08be38da102cfb11661033610280cc994f329c68281771a3d417635c8e02a0b7184c43188612059371630986491b89416657682ab155d415e59882a916012b3e5678b008bcb179431f505596560aac565505389ae0c22437c61310e221bc81647c382523f0a195c7c70f860caa828c38109b7010426d504fa00e0032826c29f054a297a825c74105893d167a28e8d0886400a824c30d1eea1c7c37e88e49de33bc436f4ee183ca264a1d6c3ad1dc1411e07a82a302711b0e15186c2a08b00344e350438546384a817cdcf1951407e0ac81570509169653085a50d353a0632486131d01403e308846b1b761d8c1ed862505d214ac1be4329861a0e7c19450058c7a3d8c7014e7b81ea0ab473d4ff59f620aac56a4ff1874202947a84eef9dde2cb27f7c2a91c2905be23e845d02de36fa7e4c45d1c9d1a5623e845d1b7e0bfc1bd405980b21a527aec5bd03fd38562338e14959f0ab45674f2d88ce4012759ceb305013bbe1558acc9d3f1064796442388463a7a771c0ef01ea269a761c1e514d13ade7f989b69d4f0a8c07a8e669ceb0a7c0918a611f62269a732c46b0b56382a6e0c3bf06f91bbe37782c28ed7107c55c872b0dc21d9e391871b0e3e397c3b3450f9b82143a361c2a51559169607785d905461b0a287c41f15721cac37087210ec61c7c3648dcf08ce048c14f828f0a1d0d8e1b187128a1f1844705839119520a0409b82c504fe18a42d2850f01e6020c0e4876b03ed394e265815c8d3f1a7c09a4e35873e3b8a709c2a5131137b620f8ab89bcb11ac7794dd9880a11826e6c2f50856197c03583449b9711ac7054dc784b63d126e0c24f0dc534ce6f68ab899d7176407a822f0d8e385c5df8cea8eb336d43a787591b9e385c675ca6108863aba618c54906fd2ae62338eae95370a941518ab88ebf0fc476146ef8dde1d7a3b5c2cd03410d8e1b186288ecf176412782a301ea08cc2fc817f058d1bbe36e83f10ddd1d96127825b134d1c361d08dcc858315ac77742af8ac60b02006c00d027e0aba385c2eb0c0f106423483da87f30fe41f88d5887f30a7c1fc45ed8e161182176c2ed1eb9038623c80e102610fe66ac83f90f65172e06f8e648b7717b4618433381be0ccc63345a788f210bc7fe876502350b062f582b51ddd0abe15786130b961eac3d3902c855f0abc2e5893112ba0b044aa84190b5609642d389130bb20a8c07a87570e9e397c11981651201169e15785cb126209644ae82c112aa16ac236800d048a1c3449142c18b962574236800d0b7610e4157893118ce11e40708ff50b460ccc48982a301ea169c2ec8259051e382c3b087670ed6397c38d86e104660fbc0bf82c0866703ec2f582610c0e0ccc6e045bb8b961eac3d385bb0ea3184c81645fb89ae0c022ddc5cb127a0abc498800d12ba096427d85bb12aa16ac67545bb927a108c23c842f01c23fd42d185fb0ea21d8c2dd85a6921f0d44186839f014a0e2a3b8c2b70c7d172e09d800c8b7711b470545a7a02a248a025c5cb0b7612da006c2af0096169c00681430c261dd43b8902c8f9f029445845a7801a169c0a188c48f67371c2fb470d851e0a7c7058e7505851c2e30d900f05160d76293835c8b4f40bc2d346ef8e363b0a2d3c00d0dfe169c0a188bf1172) (ReplayFast.packedGroup 6 0x40d408344fb95763fc459743fb88920fec4cd8ed113510fee71d841f090a03bc7d88aed1086176474b869107f5112682c8ed1055a2aea176c2ab15d904ce09d809f04a6381c27d813313361f143e0898d01ea369c1568121023e04e4050903d137e383c1768de48267094c04f813b1c0e13ec71d871b083e1214077903d202a113c0998b0110da2b3c34a41338bde1a4470785ab1d6204cc57d836506d60f0c394826f197504ce077846714d618945578b0108923ac40998afb013a029475c8afe8d2b176474b83fb87f6404227dce3b083e12144328acd15fa26ec07a90648667027c129848702920ccc27d8905054a107c4a584650b4f169c75744fb86661dac28784fb054a107c55c85a78e561b842b3c1e51d3113ee47a8e0711ed0cce49a841f05fe1c7c6e7872109f624ac4628333125e409448c44fb883e0bfc391871b1c0e24245b187568667098407d83330b4d124612782a3058d0bfe55c8eaf08ca2db217ec3cf0acd0816077825b1ab102a620f846715721c843918dbb1c7639b474e89b0813f371404f820505fa048c14f850f015204ec17f89591b521c7c6e78137013a146427d89528153027c17e850f053e048c129841f090e052405480cf01d212446d48dc713c9124604f829f02461c7c6e78fb1026e027428c845f93be02944cb40a98a1e11f40988fe3077e0a7c20f845d1c9e152422f8dcf0e3e12446d4845d154a205c7438695152602a41d18a9e88bf048c7d88137132e0274052902113bd0bf61028e0705fa04ec06f82ff124e248470782e90eb2238a17ec09f040a089423e8253090e05241df845f0eba36a438f87210e46373c17e8e3b1d6e3a747388eac8ebb381c20f875d08be11f45ba8ef296f71b7c3a18e1701de2ae475b4b759c0e11f42a48131023a29fc70a897a88bf0efc70382a508be36a439082fd1591117e703841f08be1d7606780e9136239d45a8445f88fa17ac14c813108ba117c72786450ad618fa28cc5630a311d662a4875885ff03ec2f582611ff6037c23e83cd085e319c68782fe8a8b36a44ac44fb814a241223acdc9018906ae2c1900a813f094c20f81ab0276151423a81ab0276094c04f4475835604ec102825309f611f423a826101f6037c2f58ffb0f2624bc1e6842f18ce0bfe08d82ff0eba37ea5b1c5a30b56395449744fb8356037c09d847d04a613ea43dc1592011151655c8da9126a173449744fba02a246204fc09f126911d630884670e421d8c38f83c90b56383c17d862505d2386a1f5c4670e4236ec20f8e6d07d50c9e1a983968357121c1298149083e06ac1938ab91b5221bc5bd432784a6121c0a481ab064e0efc3908dbb08fa107c23a846305fa13ec2a28e5119d6392a27dc71f1b9e3c7a23ac71f1b9e0f7e72189be864f06ac3918e3b0e4236ec24382530292081420f83bf064e033c1f5846305fa0f7c1ee85a305d20df42a285410a922cdc4e2887b03f63a341248e4687d7381c5984327877e11f480a8b3105fa2cdc77c8e5085fb118c6dd841f19b906ae7f1841f064e2ae4248839d07d60e8c1e68ecb10f62dd470f835308ea0bf40548e4f0d2a38a40d543eb81d23a1c7658b62864f03a4743847d20c21c7c39087231b9e1d8c38d86f11c763b3c77180e908fa107c7658f1f1dfa168c71383eb07fe0ba474d9063137a0c341d184fb064d3c7e7fa89c49d97394422e8eca9dfb11f423386110c4a14ac779cef91c9d3b8e23e906101d23a1c76787231c761c6c74d89a89d9f1c7c6e78b2b13721d9e82a8fb08d8b107c12782a301ea1d0c16385d90ece3abc22186c514c10f861be837f07c23b3a74ec0ef1f9939d612d8f2c9c6316944d34e2d8c22119c55c8c5598aa18a2675c45b1c611e6615288f48eb341b471143db88c60f6a110c29f0d8508166e2847d04a6107c102822102761d644d389c51dc6176412782a30e860b1c3cc89b71da21b1634d871b0d8a17e40bf82328f33107c83089e50ece36a23acc47d0eb21d963b5841f15721c846dd84670a1e266480a9061019e3bcc4d04759883e2ae438f8dcf08fa266c3cc8ed1137e41844d44221890e094c0a480df08fa107c3b28935122e093c151875919d6168c0f88e55044223cc2a48e2302c2057c22e906d06fe0ee4183476584a61d94716850f0ed6241a716c41f1572339638f8dcf118b242476889188ecb094c24381490be3037c712425d8c361182102c253090e040c0a485f1020611f410285d904ba2be4583829f0eca1cf40678a750262206e2a48fc884bb08142ec85f1077e107c2338ab90e4236ec12e881b118a33762d58e4a90372c0457685ab201d097620f8ab90e4638ec38d85d901d23a1c12e90271d362bba12ece87083e2ae43918e3b0e36176474d8afa840b17c423e820504ba040c66e876501de107c2f78ce51d5e36a42218b511646206c14f90411c593396081871f0e46373c71d881b1ce2213266ecb0716f63c7c59b425d840a17c423e80e91d0e097409881030eca03bc20f811d08ba393c2a4881b0d36373c38d8e3b0e3e17e40878491064a2a4a40dca611cea2be212ec41f160e2cdc5b18ed10d36373c38d8e3b0e3e3a7474b8325092108162f8841f1572097438f8dcf1036231482b8204918b409c3b58af2903703a42f8847d0262047422e8e151c9e152408390270d8517c61df847d083e))) (q (ReplayFast.packedGroup 6 0xeb409943df8c9e1cca1d6c61b090e0ae40a48fe3025211f404f8e07202a41846e28fc3019e0eb41ef840308420fcc54d8b29049a3d12201d04313c626544ee89a51b52029407a8f8687bf193c1ef43f388ce03bc21083f31e5a3d6c126871f163a2adc6e78167814a059a1fdce1715710fae210824d1e610dbe3458e3b1b9e1c8c1b743df88fa405407280db0252186c7e183bf05fa1ccc2ef8ed70abe156c2df8f63200a1cc42a086051c9e16641ff840306ae02f405c816b1f710e2e392838a875b11f480a80e520c23f8c0948db1075904ce1ef814108fa381c80a80cf07d604cc4cd898d082a118c6d480f5055a1c7c3908dcf1b7604e41ee80a505d2387c4de43f98282041a1f5c47d0252186c17e8fc3202a033c04f81411c0e41841f583f38bbe108430d864f1f963b1c2af855b053216fc7a28f6304923c221f5c42101de2b4c5bc8b05055a118c6d4871f0e42373c6dd813907ba02941748e1f16e50f7e243814918d6027c46184870292381c0948c6b1c9a11f404f84210262418406782ff0e4638ec746825112290dc670b8bbf06df3d6c2218eac869f10b471343338a120d1a195c4211e59019e03380d302110bfe55c8544824f187c2ae812684c303bc09c422f88422ae2093c353075637646eb40a9819e40fa04fc007013e049c11780a884a70394098422f8c2611fc20f86491e9e19a42d1825907f2079453184651d5e1c7c3918dcf0e361d7c65440a9800e027c09380a90d8a184c23f841f0c923d3c11786310c6a119429c8eaf10561cac31f86e105320dc2117c6130a490816303900106d9049e1298007013e107c093813b1256081413085eb01f63fec2e68613045e40b421c8fde840b094c054841f013e049c09d892b08ca33947574127800e184c054825308fe107c09384651d5e1c846dd820505fe0cac0678ae71e7d0cae20f84651d5e1c7c6e7847f0262047419985eb0c2619241958e2b0c7d0cce23f8131023a107c2328eaf0e3e373c2248ead1502266a17fce6b083e119417f430b8ece2caa102c41f040a08ba17fceaf0e3e373c1ef8b30845f1194309864910de416c8118668840b1924682412784a6001c309809f10d2219c81640a9825240c4003c22f024e02a400380cf013e107c06f80e9040a1c8c3958e3b0dc23a744db829f0ace265a117c2530152049c59b841f013e0bfc38f8dcf000e037c78f42059d5e36a42328b9e824f094c00380a9024e033c06f80e90d8a381c7184127819e037c07489c51c0e1692054c007024e081428780cf01be03a40544205824e001c233841f019e2ae43908dbb1cda1c7c6e7809f04a603a40998b3116ce0c2c7d84127800e04bc09380cf083e2ae43918e3b1d3a037c7038764824f119c20f8007019e2ae43908dbb1cda094c093813381be03a44df412784e2107c0678ab90e4638ec129901108ce107c06787211b7639b407483eb1601001e0038333024e04cc09d809f040a27644db899708ca048c14f87410acd0816077825b040a413c38f87230e56373c71d86e119523a7439c8ac910ba217c01482a51d5a0b0c09c8121023e1352102cb4715ca07941024167854a04e2003c133024e0ccc09d809f0d8a3fcc138841f01de096c7038a9b163220fc4208b7b1e8a0b0c82782950e3e1c8c3398dcf1c763ab409c87390242047c0238029000d04ce099841f15721cac37081270a1e0ccc09d809f045e059c1a7898a82cf107c55c872b0dc21c8c71d871f1b9e143c077825b0e720dbc75682c7023a04c423c8567083e2ae4391871b02ce2b0a1b8c56714bd0dbe287841f15721c7c39586e10bd603bc3918e3b0e7201841b786fd05320a941d8863f0c8a154c2bc85770ac60314560809d1ea50dbe55f834f854a159a117c41f15721cac370850f0ed62ab4361856682cf16ac0cb83ee8267107c55c872b0dc21c8c71d871f1b9e049c3b583330276027c703813302ce2624821856682cf381c20f8ab90e561b843918e3b0e421be438f8dcf0ed6119c077825b1d3a1ce401481670b5216ac1178ead0586111c090811f0c46035c34486870dda19dc048836f06e20e94178422f854a40f45594167883e2ae43918e3b1d3a03bc39c802904b6381c39586e10e361c843b1871f1b9e1dac2fb83ef0ba6175c2ea8167045e065c163422f8252186c7e18e0705320a9431f8f170c8a20742b582030af24144701416781de119c3fe8a5d0ff60a942208ead02721894090811f008e14b429787168267267455880ef04b60a9439c8139058e018404e80a503c62c4c1da80c4824f0ccc09d809f04a6107c17f871f0e46373c72f871b1c76049c4e28ad5195e2cdc077887910fa09c47038b07109a176412a8a6b1d2e0ab411782331b4e00a42cd80c702ce048471f412788ce107c129809f05fe1c843b18dbb0e3e373c3918333027604cc09383fb135226340918137026a027405283f3137a0bec1a7902087f71c8c38f8dcf07f603bc2208fb11d5a04e455d8843108e0474090811f014238dc59883eb0b56034c62c866b0daa0a42093c253013e0ccc09d841f05fe1c8c38f8dcf0e4236ec3b1813307f617ac37e82991dde049c18583b10c8a154c2b184fa86174094185412784a6027c199841f05fe1c8c38f8dcf0e4236ec3b1813b02660a641fd85eb08f23dc423c83cd0c7e19142b5855b024e) (q (ReplayFast.packedGroup 6 0x20c60918f588fd70fd43fa80ef1952373c38f83e7114e36a445581430f6d1f2e30d847302520bf23d0c7cb02861e823e5c7cb113e279444e47cb913a228442889ff130e1f2c3f588a110a2186c2ef895710d610842338ab90e3e1c846e786f902520bf423c847d113622447038831125609345308f31086e111c4428fd91b7a0bac1b6c62306d922863f589870f96255c4358123053e38541fa88a094bf0ef479749ff9fba22824f2c09f0fd5261e09d87a087d310bc1f4495988663ffa4abc1410f41255622b84108d6f107435b45218a8614822acc50d0ab1254e21986510c0925360d98fac8a4f105c08685268707053427283828c5f170431740a38146043a4a2c143118d23ce0a188170efe1df43a8465f86960d1c17c865e9033050c09f88ae902f205c4a28aa8902f27fc40c898711e629a440b8a751c0e0f9c53f8aa51e5232ba479caab013e27fa40bc8f3028627fc5548817013e2aaa40bc94d14fe31ac40b8106929b27fc09182a91eb2255240cc13b11e50fa607183e8902f25344c38819102e1a4a4a6c9451552177c3278953129a36a44aac3e71549254e14c8ec714fe0a74534494d8e561b8412b8ec3058d25160a188f29277231c474800d11e1177620585dd1d8117d620b82eb073e0c342fa493591d20e94473492f98f231a40b98c5e8cdb00ac336492b802e00840808ffe85eb0ab417a492180d23aa20e9cd0d19b2074c69149199f46016c22b8ed68d1b08dc7d146818d1a149a086c68d021916e623b86130b7118b671e83ba8ab313941c380a70ab21b5c3404035806a18b2089c04f022601ca488c0c71f69242601e8efa920b0d9c49b40078c42001a47fcffd060523d61478d33058923b66058c0904522f8a46bcc0d0c463052462c5df1d8d22fe21685c704d63a4a1a7c5c7069d21f60748de890f31c6c74f40a39c76028a437c3f1157115960918e148a0f09ac21b85df1d2618342e285b70a0e1592436c437069519b625e866c90cf219c6778185194d219e0ad8191194d219669b832318e917a60b58fa30bd1213604f800c908f20ac2c848439b2e34c40ea8d1c903b3aac75747fd851e29f23fdc8cf001a24aa110c2210ff6284c14e8a008ff70a6c1508a028f8b0c8c24e47a581f21d523d1c36b09391c9e2628f948e1316ac51445c3957628141548aae8a8b29940a188de8a7f358468181751a3914e62ba882a8a3f008c095851e8a6f15cc4154039822e00e405a87e08927235c1fd895704ce24bc04f87fa87f705b41338c6b125d0bfe1fd876882db05b44aa8267028a24ba0b6c5371242235c0918299092622fc7568e010842401c0b682fe8a6f099c497864d12b2119c46b813d117e3d6c490871f1b9e32bc47f449384ce04f449742678b86099c48887fd092625543d287a30c9214e42ef853f12ae107c75787230e3636d42d185368a73170c324826712221ff424989550a72255c20f8eaf0e461c6c6da85a30a6e151c47645398b861924630894d18a2154c24989550f4a1e8c2d985450e4e251449d901b2091099e133895709261f12133c2670e3e373c2e187091d22207414c8921117e3ec446b42678ffa124c4aa85c31d5e107c4ab85e3084222fc133841d0a7224ea3fec5c309262554232816c8cd33bc416245c38b86235a318c28f053a0b0a2e1c49312aa1ff424982b9103a0522249c49312b2192c30988d7090e18c44a2800d12ae170c33444939086124c14788d70f4a1e8c813874b12ae09242198eda89f7095c3a544939242211c4ab88d7090a0a4c32a891111fe13ec07a85d908e604fc249870f129a02b449d8f4d014a0bd41868bdb015d211e30d88d70866177c328863d0e6623fc48880f51c8a158c4a2894d014a0d44762839d092d210e09f88be82db18c44a2405d80ba05b2415c7310c2e3f2a3aec46708423bc43ae481d8f4a1e8c34947fd800e255a3fdc14512a9042e0788255021518c623f86130c62255c3238f5511d918c6476861308fe153c318864b0f8b255404f88d68d1f0e846d6868f0e3d1f061e783d108aa115c7df479989a20c1a0ebc51103ad16ee07d84390b751dae2a4837c8ecf0cfc0734765836e3eba33fc59b03ed020e04186d3014e19fc359475d849a17da1ddc24d1e750bd605280eb81ea04e2073c4d10a1503761dd80e71d0e0bd475180dd1b9a03aa03dc0a5054a04dc704807a8eb3031c06a475782ee06246884745993a0c8c6c1473983ca29921d5c47d06a60eac6184725823201ca2f6c61b0bd91c5e2b18ed8892f10cc23984968dab00440b646c38a662a1c39d469580a201da347c48308ca3ba2344c5eb0c8918f630d863c82d308dc0b44677804e12ec1b5866d86460bba31ac0830339181e14187048bef0a6c73445d78a3a19b22e6c123053e04da2d2c0fb0bc616922d4c2b70e1116961338ffa8a8b16cc74045078a0e140471445398cb23742297c139026e0fc4541438f8d3a3db438083ed071d14b6233848e87b710541ed42078bce081a293c4171e7114962938f1a865b1094196431d81e20c7220cc4191e45143e327868e8973053c25c43a980560ea227dc2a30f31078607a81e502ca029409c81e10d3904ce2f8813289ab0294481444985460a9455b44438a920e02220c54907720dfa1c6c0a50719100e38f8f6b0dfa1d121f9ce3d02110eb612582c68267) (ReplayFast.packedGroup 6 0x79e0cf8c691a16065c68b419f833e079c0be817f1915079e0cf8c79030a35020cfc17b0306060463f417194a629642d58a56826f28f451b85ab147502a60e5851304f2067a03dc0a5054a04da007c17100f6003c05481e7001a0f6444b41e78f9601ee03d817103ce215a0b8c00f013e02a20a3c5d901e21c42010ce1904320f92007c07b0fc60e343d081710fe2081421f8021001e005c00e825d1fee02a420f846709161c8c38d83e9028e1f921f4c5d905c6093c6da8e9f0b460fa20a3c1470ef510fe1d1877b105a1f9a12ec20500f61f8c05485cb1fba17bc17184b3094e319c2e8420582e21e84054807b0fc61fc43dc8fdd0fea119c20f820509161c8c38d800f0042007400b812904ba1fb46d58f131fed097609482e7079e11e412e43e987d21fb21c6cfdd0fe905c603d87cb0fc502a605481430ef602a40a1838d02e21e4a1c6c145015105c6054807b02e2079e0a1878c82e3079c05481710ca21cca0b8c0a902e2050c3c24171815205c40a1878082e3005c2568171003a02c415182b90f4202941c682b702ca334a1c6c7cb015302a40f3807b0f42215c1c682b5104e1fc441c80f5014a186c2ef83d9112e0d443278ec5073a0e7c795888a871b02a403d885703ce193c46240a9815211bc0f3807b071a10fc1fd87e2887f1e8403d81e708de02a41c683fb087d12c60ca818f18b910fe258884f10961074739871f0dfa3e0c052881e871b12c47ec807b0f42154c313838d0fd241243f3438d896210fc440841d1fb21e842ef861b104a193c1c6443f89623f643d083e70cb21bf438f8e731e0e107421f46598aa612c471a8ff11045189e427884b0a5b107471a86fd0e9502a623780a903cd0fee2ef864f0c7902a63ce80a900f631ac3c640a98f420e841a8807b0f1a1e4c3bd80a90f6e14b438f8dcf0dfa1e040528ed302cd02a61d082e31f0219641fd8e330b4602a46dc446f87b23f8c03d878c83cf1fcc0f387b100f6216c0a1813311510f6630d82e7079e04a478641e78f6204ec44c87a10f62050c45487d50842050473988770fe61c7c0778dcf02ce20a20b6c3d919cd01ee0b6807b03ce05043d8438987921054347416d82da027c1c4814500f508161d0877b1fc61fa20b6c07b02821dea03dc7c7040a05b43d0807b08de189c00387b719621dfa313c16d0f8e08143d0807b0ef611be7f1882d013e1ee43f4841f1ce621ac39586e10e3e373c12d8e11058e07943ee416d840a01ec313846f0df23f8c0b646f98c4e01ec23787aa8c4f01ec09f882d0f5511be0a182e3001e0b9400b843107821f32102c1e70f8e0814454807b08de1f543e488a51b521c7c6e78e110fe511be3e488a5087222a47ef883d0fe60a6e14d8830840b079c0a187b082db1fc4006889680f71f1c0f387a100f6189c0a1813f0f2e297c3ba87b10f3a1dec1cf8351084a0b9c23983cf0c26118408e827105c60a7c7088dc70d32033c37c8dbb08de05b423482eb04091e5e09f87750f621edc813877a8c4f01ec0a1879680f7079c03d888d1116027c3f3407b87121f4c3d0846506a20e8c3e381e70c4e1fcc091807b1051189e20e8e730e421d8c42686270fea32c43ed462788ca184414786271d62168c171874d0fd91f4e3d083890f8e1f4c3ce87a10f8e0e243e984430efd1f4e1d1841d1fc6209467d829d1b9e1fa40918fc48e9b03a43a643898fa60e2444b476b877e1daa3e9c1e7115200343f847cd80e60d123e3c7930f8e050c43a47c783ce1f1a3e4c42b1fd11f1e43b809f0fc9110e23e82e305ce110a2d7c4151b7910fe258888683cf079c13581e70f8e10fc2d787750f421dec3d585df0ca610846e887810f2e32bc052830d07463daa3e3c14103cf079c3c98fe307ea10fc0f3887510d211943d083510962218c1d185af0f8e120c43f86110fca048c53b87211ff20f9c43847bb85c60b9c23e8cf08e971c7c73945af827a16ba389cf59092516be09d81e70f2510fe0f3814502861e4a133c5df0ee1079e0f38267087e050c3ba443f827e079a1c4cfe30f55079e0f382670fa604ec3d541e78f421c4c0f383891d2a1fd21c4c7a10e26079c7f280ed19521a746e787010e3e36a43a582e3087e119463388a70926225476c8fe10aa60e2444341e79fca03b417283cf08763f3c14785ef001e008400e801703ce3fdc14d85af0e561b8412582c28b5f119c7bd848f0fce0e747eb877a83cf119c1478611053e048c65486991b9e1b2c3b1871f04fe0a043148e0b1b52123c2cd851109820e842d781e70a651c4e13387a10f721c4c23387bb1ef61f2424747bb82460a7c38f8dcf026e02943dd471384ce1ee43d082e30fae1c4c7c087cd082a177c3238613071a1eea3e4c7c9073a3caa3a5c48f0e271e841d1839d1fb63cac44745f58866197472244b187863caa133c7a109060b8c17387eb0c220a3c258829f1c22048c3a586991c2a09243b1826707ce228c1e4846b0e2618a41a8852b1e15099e0a18ef70b46372c1f382668963177c3f588510f4212c43f886510866177c1f382630fda3bdc306846b0b4613dc6e88e450fce17d43f444b18c22119c2108ab90e421d8c14786290a5612c2435c29d0fb912c613884b1003a06c43ed90350ef52146081800f0042007400b810112b221447fb875d0fe12146147829f02461d2c70a824d1071))))) (q (q (q (ReplayFast.packedGroup 6 0x19261a887d08b7319242dc469f853e1a7a351c1c3037e05840d281a70d451f461cf8e7e8f9b158c7e542c984ae0794164453195c6059458a447188e214c23e0c7c104391f2e2d1848a8f9307944c447c780ba091a3e0ce890435017620884f300b9146632a8e448a07027428c8b4a875b0a840f283ac85cf33646a58d22802f0b9c00b44fd84c6193c09684fd0a061cc471481fe8deb32ac55c461982ca34421f8c3f1205d14c61de8c308a5314c437a435986b214a22f2c1cb05010b6630c85e4859f0b646a682cf1af10b6616882d91a891eee54b8db48f73134c26e860a8f6f01e464941f785da07da38bc12305563d5c65741f783ee2d9a1c7c5a31c150bb60a0849283ef292c17681f713a50bb63db8b9b112a224c04f8421173a1c5c6e7871f15722e7c176838f17051c5e3db8b9b013e2e740778e1116820fec570856302ce2e621c7c7b71736027c5ce80ef1db21c5c2a98b9915c202941d1838f02cd1ede0a184928f430e947ba4797993a340c3c2c1911b1d1e061b485588eeb108440e474b88a60a320e8cd2f03a2335a3a3c44f08a6023a3a0c74119fe33e40c98c648e831d04649818719011d060c68f0285cb0b941738393001d0a5e1008296835f06bc0b1423b88d208ea393c0ef185d1c962418f668e3b073468344ab82463acc76844a3894612aa145c12905151c462798f9c8e1709a403c45a1840616822d9c5b3031a064c67b45b39a82062467e45af9222061411842ed8b6618aa085ce3b07d2033c08542a7844216bc17682a7055a2882176c2ed14291bb612c825704962692161c123053e1d04161462b886e177c327862a8daf11fc6d9463f898600c417743778c8a15e431f4095812a19d4352837683ab144c0ea81a08d4f10b418346a382ae181c7e046959e7a3d0420a841b13cd04d6437813484fb35e413e8d568c33185c30c8e031ec109f613e8d30802f0b94007846f002e158c1cd468f9ee6241a343c069185d19ce0918fee8bff28b414e8a0e8bab3b7c68e44cd853e0a8c57c43cf879e1a3c62344c98a1a0dac29944b980fe12e2248c6231895105e25d8532879f0d9c20b43c1899205721d3c513057a138c35a86d70aad0b563118bba857b072c7c641758396144c6ea81a082b71bb433d809a806700cc5ef8459089a3e240ba815b17e62fdc15e817b1f322f8215ecbf702b62fcc0ca8c0082eb2ed40ad8bf302ea064c5fb415b82ea00cc5ef8bf702b62ed40a9818103322f8460084ed09a617520fbc13b0925056e37c815b009a02d47bc415b82ea2fdc0198bdf02b63eb47d784a303ee30020adc03317be1be410c8c0502ea00ec0a9845908ae11541e783cd07a611340dc808f17f218cc60180230c4601440ad8be118062f1c5fb803317be11542038409089a2ff41c0836b041e091c5fa8229163107de0c18f9d17c105d60198bdf04261be20adced51be60ce41bf403385aa3004019815b02f22f820adc2bd017a05d45fb811900f20b4c16a840507fa07dc01e834307820522019c03302b606ea1a2c03d20a50b5616a834517b90b5616a82bd079a3dfc5fe84cb006e05d45fb811700f20c6c1a0815d17fe1aa433282ef06ce2f1a1bcc11900f10d1606786f885ab056c01982bd017a06ea15ec455080a11341fe8bb505aa0e9c5ff8491057a13342688c0306f22ff41a28365064224da15ec2d5176a05dc5f084ed02aa0af45f985d58b0216162ba87c0892300cc15e81eb17e50e9e16a82bd0b1a2fca16acc0103222ed215ec1891769035627386948067035460380330b460af422b844d0b0a18ca0fbc3cf07a60554028802308b2115403980b5011d035601980d51806205c3118bf8806700cc06ac3a7057900ce6018c05057a078c0ba8bf708b2115c60385ff05aa041c10b820d17f22f745fa828d0066052c35186a70b621a1c33980d511e60a3c3fe871d0eb2109c6da875b0dc212444f840d588ae11645fb8c05041a0a345fa821717ba2fe460382d5020e17fc1e680d5051e1ff453d871d14f21a443ac40d583c62fdc60382d5020e301410b820d17ea2f740638bf90bfe0f3406a81031e02035c14a8273058e1b7436f871b1c2e36a455387b31b6a17540fb46f988b2113409846ad9cb236a215ecbf3057a062c60042bd857a05cc5f042bd97f205d45fb8189176a3e9c11b8bfb057a097c083469587a20f3c2668f1882eb05d45f0818f180213b47ce818d17690e9e2c28c06850f0bbc14383a68d1f0dac61f435b86b61ab220bc369188502ae4a388d9109a256a00bc017003a02aa11dc4171cc108e611c823b12a919661d2895a8c77102c31d83928ba317446638da106d2368a313c321120917462e88da506ce33322e8c36506d6332a2acccbb0ab232f22e5c7d1056d170e23e837e8ab30d9465c40498092077c03f855889d3179c27443b3876611cc73b41db8b561c2a041c1db010516be11085c2897300bc39344b3813e1512085c427021512b60439016894f02f439240dd8f760372245c4650b5d006e00e801a88ef177c4a94035898e00d21aec03b0d290236046835c88df3f54007443f8c3640121f4c0f11fd90f8623b83e080cf106c03343e588423d1200dc01b1e290f6628884b8871b1084746425d81d21d1a103c12308ce0a3c82542058c3a081a0f3c47d08f20c220cfc19f03ce36bc0ca819318d9) (q (ReplayFast.packedGroup 6 0x6dc0b143c5807600c4307838599c6041602680b700e9029e0188105014e19d43388ddf1bce0e146c784bd063e0bba1c2c5690eca365c1bccd3101020af20aec05b198a00c408a80bb1a9a340c0ae86a90cf2029c6c5857f06bb062c6c7415d9a06132c018815c814f041404d405b998a045405d80a71b160d7405f8d9509863534018805b090e0f141bc8ce30c1e19ec29a84c91b2e15cc2b08d8f1f3a1a7a1bcc03b009a01d21aec0a71b16331405d8115038602fc6ca836b11d10b460bf87f4814f33146ca836b098602ec6a68031022a016c61d83630136365c33a86711bbe19f430e83a3063e363c27382d106f200ec09d835d00ee3474022804d19c601fc0e680a686f3353468181731f3a3472168c39d0c7e24d43ce8943038600ec26980790a1601d421d85dd0f49045605d8d4d193a0de408a8d8b193a02ec6a68cc505a20e146ca43a9993a0e6e2988d4c85a3362c01384c306d6026c33a867b1bbe14d433684c91b1e15cc6cb41ef8326358208ac115198a327405d8d4d00b6050409d83791a9a0c841b38b59147e271c04f83eb170e0b4458441158176353464e805b022a07bc6c583858afe13420f7ccc51876189c6c18df70bf6135c23c8a89126a40541d886e9037504566628c9d0176353402d8d95022a362c0f783799b0637dc29841ef993a009c174836b098624dc04d87450cf6363c29a85730992365a08accc51b2a0da449a893703860c8423740bb998a02ec08a85810b0e06346c78d8b121207bc6c141158176331402d8487070a362c060858d0af60f146c7811506f2340a08ac03b00f201d4029804d0736113c22e811502610de60c783791ac10e166ca839d020a0ea405a8ce300fe0e146c785911f2234740f78d831bee05e468141ef863e07ba1d4c1051b2a0ea46c78937063e360c01e88ff00f10ea608283858aea33b46cb8d830062130c1b1c09b1bde3e7a05dccc5193a02ec6ca85810b0e06346c78d8b064a0d8c0f7c367036b12f424e40bb993a016c24381b51b1616342bd8d8f1b2e07bc1c283c50176338c03f836309760dac3e241ef9b1e32740f783639b0637dc3cb41ef8a1a138c33b86e50e3215520dac369036a24dc0f58a8e836b0da401383250642363c6c185751bee365c681850d098a1b0a0c6c08100fe06d4698410586d20d9c6ca89091b0503661b4836b1b160ce46c140ab820a036202dc05b0286016c09f8473195a01e464e80ab06c605140f740ab80b604fc23980ab195a01e464e818d06c7353461d818902fa064c0cb8d031a3a35846c78fb709da134c11e823f0a1610cc02e418d827e11cc6568079031a16040dc8796831b04fc2398cad00f204a41388d9506c634c41ec8c9d1a061e5c0bb818d1a3a35847db8fb31c190d8e6ca8c9d0366340c3cb84c50b1a0d8c6c585d10752360a1eccdf7198a0f646c145318312340a268c1971b1d11be6fb8d8286c713445448130865f14e44b5405b81561fb4399805b0de61f8c19785df06c60fec30d87c308de3e8c68e85310baa353439c86a387f6157c2ad861b0b7e3d8c29086a28bab15ec2b78d8b1b2a0da4662436387f6158c5688b71014a1754671432f8fc6016c197813b06c5016e399805a836b06d467147ed815605043f1c8d90fc6338c056856307f61fca3f4cae3001a2ba23f2c1b702211f8e48080a50fe6253c3eec56307f5016e5068c3b1436059468e8fa300b6100431e46f39af21bcc3999037118a0cba379ca0d14720a843998a1a8d3f05fc68e45d596062b447d086f28b4b1d146c742b39b061f8c66240ab856602aa29cd045139d02ae0558473195a050c09f86ff015a338c29c85a500f232743e785d5014a13ec48f45d580d223ea2d2c8ad00f2327403488d08a73233c47c80a512590d8e376826f1ac10b462f182631ac237440c9817b030e1fb2055c0ab027614e416883630fba17542d289b28bab17546a684fb1dc117560f181eb0d3e03bc4c14363815604ec1688c39187a2da459989c102462b4465786990ec6041c6588b7f198a184423683628b4b095c1318d608a7302ac09d85390ffa0cbc27d87e88a7302ac168c2d1141902ae05581490baa1f742d28fd113e61f9429c8d4c8bab052443988750d2512ae58a800d16490cbe5b4800d16f90b4651c81e51a9a07ac4fd42b3828a0acc0a0813d1e4a01e464e88c100d224f2159c14505650b3e47e80a512850ace15982cf19622a9c0068a98859f32c44fd42b3827a396c3f487fd05660b445d68b250c220aa425582cf0baa2ba2159c2b31af2050419742d1801a0b4234fc1230d3d1ff65a1800d16a51fa63f489d48feb3e4468e45d5838a07240e585d48dd3147429286e903611f7615387dc8fe7256c3f8c84d128d0b4658a82a904aa0b423f6cc9d1a060d7468e47eb93aa25c43f4c00d13cd1f9e0be8cf285a30b4416587e685a335841688d5c8fcf0b5c6bc45d59b2e175467147e583ca24023f1c36b1b291f7615b8d7880f701ec052855d8aba1a72103c29f040d1f5632787d48fa715243e943179fba1d42172c2e5062d1f5e25d8f9e8c7f316c401461d86d618fa2d0c61d0b41178605984ac82d3015c0b4401b8022006a007c55f0ab6158c00784b68bbb17842ee45078ca6141a3eac2e5108d1f4e2288ebe828f109c0a347d180c2219a2aec7010c910d662ae81a706b1) (ReplayFast.packedGroup 6 0xc04d404b80860f9c183404983a2072c0e48ce080570c6c1824027805601242b780490056012c1af8d9500f2363c25d8cc5012a009c64e8f911a3a060c6b0809906fa137c4a68213078a34c204cc0490af600aa013c095009600ac0248d9500f2363c662835f004e06140cc8d1d1ac208b4246868d19c634c46bc8ddd1bf2075a04ac0791b1e012468183850f2d01e602485750055012604c8d8f0056012403c846f0372012c1af8a95198a360c3a2818d036901e668180991b1e01e4698815d0092365c289802b00960d7c0c78d61198a063405386711bce1b4c0d08ce303b202ac7d04079813201e40248d031b1e012c1af8111198a01f40178094813301242c0802a80f301242a4804a8093365c6ca802b00960d7c0248d8f0fae1cd439b8de71bbe01e404c8c9d016a347406c8d3103aa020466240d9929a137426f8d991b06060c0ee8d61042633a205ac03b187612340288d310da6338c05a897d0fc201d47cd80fb087213ca04cc0791b2e012c1af87d70e7619e404c81851a390266015804b06be12346988cc50102009c04c407980f2365a053c02f1bb901e6025835f0fae1cdc3528d03097e3312024cd951b2e00ac025835f0092134c6628079193a253469880811f32347408281d480f300ac6628d9700960d7c013807909a6143424681b31a3a058c54a814d09ca00fc0c08d8319d2358416e84c3042a08246cc8d5703ba166c25040499b2a365c025835f1a063314017804900f334c404080990ce2379c3698fa519c61a5c42140499a06012c0158d971b2a029c64e8cc5005e0d7c7cc8d1d01b2338c03f80490132362c33a80c106821a9403c853f022e052c67440d9816a12b2053cd03198a05dc68e8d030d2e12e4671402b9a9a06246c780a702ea0364015804b06be331424d8d3102b6020404b86711bce089c0bf81951a3a35840288fab0d1a08d413e418982ea15a406c41759a9a365c025835f02ea34c46628081020a0af20bac0a701b213641ec802a820b041435940e7810205d206cc02b1a9a012c1af8d9501b2363c66280e709761f5c1b1873b0006041633c809681cf0b446cb40d9814e054c015804b09a63ebc0df80d909ce15cc291837d05c63dfc3b384b70b6a0d3c2168e390426182206ccd970b2a36546a68cc50056029c01d804b06be0d0406c8d1d020a338c03f809702f619ec6b08535042a3e7c2608d9881b30d0402883bf00e9029e6a68d0301b23474053835c81b305cc6a640a79f3200ae64e8d4d09a2012c1d480a7193a00ac662802706be026c3388de70ad233146a68d9706f2365c6c581b70bae338c0628327070e23aa015c04b06be0dd46c18cc50056026c33a8ddf0cda15fc6c740a7875232746a6804b06be36546628027013619ec29a80d906fa06242688cc5004e012c1af809b0cf614d43388de7014e34c461d80e702a6137c171852309ce12dc0218fb70daa1d4c27481b100ba0cc430085a0831336546a68d971f3e13046cc821503dd029e28880a7082e363a06cc35f01b2365c2b984d081cf05f468e40d99f3e05f43eb84c3098234746c78d831b3213b4021833701ce171c77240bb89861e8a055c2371af1016e11f84108097012c6c1805b09ae02ac1a28ced1b1e036421d8d4d032a02ea0adc1c9038a338c1168d1c81b3340c0258d83015633b46c7803d01b2062c6a640d9831e05e46b08d1d00a2129a05dc25d1ac102ae64e8cc50096360c05d8ed5004e016c055809100fa02043f28d308177327402d8d030312327405d8d0280b7012c6c1805b198a36540ad833919da03646c784bb07363b542cc84df129a34c407483c5810214446748533005a37c21cdcd8f1b2a3314681802f09760d8c0bc84c882b736540258d83198a016c0ad84df0086079c76a8153193a0b8c1cd8d8b066e363c1e28ce3030a347402b80e91bc50f160258d831daa331401380ab0c1d0e6e0258d83198a016c0ad8ed5193a009c1b4809b015719d434283d504ba03a46b080ab19d1056e64e8d0302b606260c48d4c82b7056c6c583370f2d056e68184c5193a009c1b483631b2e15d43cb404b80b6012c18d815b078a33146a6849d1b2a0e6c1a08d8f093634c4040856d1b2e0e9e0e583a6899334747c88d96893713641ecc03b07b10e6e6a68cc51b160d9c018839b0136126c25e86711b1e379c3b280a71a61127618d8114878b056c02583c51b2a11be26c843b83723eb21e2c15b0096016c18d8cc501b20f121f5c57b1b2d0f1630e86650e76130c24e8f9f010201fc6cb8d3119c606cc75e415b8096331402d831b1a06132c0ad8d4d0736362c1a0835c873700c41b38f0f0135056e662805b02b636540c68d0309960c6c24e83670b0e362a1c2cf9102bb05e468e415b9a06132c018831b0d561872025c15b1a9a32742688cc500b6056c6a6831b193a0e6c02581150afe3652025c31b022a365426c815300620ba46c5834706ce026c33a86711bbe379c177849b098e36640538d310a3a06dc2a884ff100a012a053c0811f0a068468e81c9014d0456018811482b7016c0ad858705d216041a3415b998a00c402d831b1b2a04561b5815b0c3902ee2c08784814f1a5c671405b8176353408a805b1b0637dc676835d1a05016e08a80bb1a9a331402d815d0076029c6c5856d1b2e0f143388de7070a13643698d3107b3))) (q (ReplayFast.packedGroup 6 0x202c406875083db260c7038a71049a205c1658a710c9e07b41fd855f0a8a1ce40b5861885970b2c55342d387ce0a420f6c2d303da23ba169c80b101a1a4c4c180ef07ea205c0f181070a8a095c15282c71fce1b6453d8dcf0c36059c3e68a9c8597003454c847d202a40f40678c8305210b0e12b82c68553119c14782c2852f0a44479813f0286051446388af020e409c81e88e28523124c148814315410a464fc829105da041a148c09f15462024403829114de0fd440b829714f219cc3498980852f186c1488a6f054603d404f8aa31012201c7e5855b0abe1a4c2df89810c560dbc0b28a908523124c7038a79013e2a8c1fa8817053e159409d898084a70c341d1841d01de100c7ba423f8966299a106cb33205628e2105c1571e6d00963e88ca70cc200920f7ca33013e2daa0b2c42503dd04f64ed80a5132500460a080108143185c7ae40119962004200ec6fb0ea5004600e8011066d00760a2801c80cf034c0688662804f0cc480a401d804e244c00e802711b20c140088653027a019c49e80110141019e48087a70f56194c21b8507123202b44a7825102ca02946674027804e245c00e8027119631ac09e88b3120e41cc2b24027804e007463583e711ba0b2c49381230e25009e00e820b07ce0044249802700ce2344078823e8143094403487b680cf194c2ef8dd0804f0f9c249820b01e2119c3298c6b057219cc7ad878d0f121e2c3c388f70d1e1c7c70a836f1b9e047c090813905ea028448f85071236019c33186d10522009a105cc6b027a0f9c456820b1169042e1698e22803b00744ad801d12be00741298297122a042c2108ab90e3e373c154820d14590aa6339892484a704f400e88c2821703a4008887b08f20f340948f110c360ac47028e2504a6080c10082fd034e38842f683590b9e3ddc806401d803a244c00e88d9027a0a5c00e810b002203a400689471c4a248c1548ed107d21a6a085c9710fd603a481e8e8713662734768869b0e36108a00ec01d013e232a00ec41f0022007404f88dd0cae0b6c14c810b15710b5e04f8a1e852f0a5c4ad829712260a5c4ae829705ae09542ec849311b216ac79a800d1dea033c4a38e2512450b5e14b830485a71524055429785a6257c16988db05a6245409e82d3118619cc14b892485a7027c46e809f05a6007609e801c85a70de4465410b82161c8a165d069124d0a5e00890188513119423181f680233dbc008426b8fe22362008c14104d600444af801111ba05140f4c09f12b9004600888db051200441698145027a07a446189490f6211b414b890280230b4c16582d7028a004419d81e90eee1dec0d682d88677027c3f842d385960b5c0f480110886152462d81bf05b214942a642978f5a25244ad873f02ba0e842828950851300440a28923124a027c466423196a608c4515425f94b200345d14231801a2d0a106ced111b5082e09182a90e2505ce69a8d5a80230b2c0b980110c2a04a4144417380220b5c719408982e602243ab87e6802305140084173811231940b98c6e811332043ab8cf880bf0dd40e1401182820ac412f82d7002239bc104847908fa11442f482d3203a1904200840b038615a419d870b068a15b41a140118596097c16b835d0252094c1358103203e08c4124861b1e224074320801105fa17a414b820b041a100420784070816174c0118e2310fa022434a805f00c20e1452b8a5914361064529438581de043c3458e5f095639ec3f4435d84620c1609e88c08463097c1184269a0060e32118c23102822374635809f06b908c6135823102820b2c16b82491e223b1c10684010ba621f448a8ded013e1c8c43c8a1884630504134824904e20b5c18282cb08423c4476381f10ba62ae4078871f1cbe08c4481430581e2108415c85d91bda1c7c3918e5f0e3638ec53585f91eca043c0138291060a1b421bcc691092509a60a082691186007604f88ac80230074008800b00320d62118c16504610d8e465800d12190d760a0895e86b3407c28f4357884203bc4008f5a869f108407783f31eb50cde0f487148663083c0dd43298b8a088a193c7930d2624ca18ac603067506b625281610a8606b2182c6bd0b5d08d62338234834309540d041d184ae074217fc61f06b10b9e5ab809f145d08f61f3896e83af168c70581d7047904d670b8bbf02690b8e23386f4847b119c11e42d18c9e098c2f584fd1d063fea11fc2510d0d07fe2db81fe847b0bfc7af423598aa37b2113c00d136907be128902883bb095c03484250a520ca2057c48501ea17640578ed080f33fec7c5807883af0fc43b041d3890e06d20e8c1030e52094458241cb80d2149a0dac7fb126506862ec85c8831b238c81388c683130d5c23841778d9617920bac2a50dcd05be19283231ac9052e18d850a8137026c0a54163836e175a02dc23d00b5057649f8659129103ee07d83a507422d6a0adc3ff08163df20a5cd85192e0c8c6bd411788fa347a088c47d02dd04161c9863b062a3c8207dcb5f073e2dc2024c04905cd025601d8051012a16ec03a40d98c2611ea027c04f0ea9025e04b81d2816b10b421b8df28157114c77340a7959a059457e409b813635f41928c9481370c7c1908c988097137c025409987ce3b5201acddf0069025e04b8cd7038a334204bc1c90e39025601d8fbc80f31d4c1234003812e) (q (ReplayFast.packedGroup 6 0xc425e8367050d110618a863c887f0c8c18f8c88830f061c63f443b8c9e0b62029c05309e910b62d9842d032233d2216c1970b65109613f81f68847193c73e41d783ae39521edc2e9194a0f6a20cc7430759105e0f28668881f36a439087630e3e1b242338123053e184410382810c52078c206c19b0a5603ca033cda903ed005e00b8066803b0074033440b8882019a013c02700cd042e085806688071ffc033405f80be019a0d6c1ad00cd0fe640d80668313062403340d981b2019a1cdc39b00cd0bfe17f806687e711c40334385870a019a1f8c76b00cd0fa63e9806687b33d1c03342bb8576019a0dcc1b900cd057e0af8066836f06dc03341b38366019a0d3c1a700cd06a60d4806687ab14ec03341eb83d6019a0e1c1c300cd0f162a1806682c3058403341bb8376019a0d2c1a500cd0ede2a7806684db05640a980df04da086a1d5cdcf0db20eb21d4c65505b1082e1ff840d08161f1a00bc0170415007600b801c85a3005c1684079802e01e2082c0170209044600b81108747005c7b4439b802e1a8a1c8c01720b90e3600b8e3885b3005c16c4385802e14821bcc01710550dd600b853686df005c724435d802e10fa1acc0170ea10d3600b87528257005c095433b802e143a19bc0170d250cce00b8eda8663005c2df4317802e1cc218ac0171c390c1600b8e2885fb005c6f142db802e36fa169c01706990b3600b8dc28577005c29e429b802e12da011c01700450a467c7859284ff294c0068ba884cb151c033423f9962019a119c61b0f8508ae62d8066837b06f403341c99eb21c7c0908dcf038300a482341bf802e055c75d41af884203bc151824d06de043a0c6c54900cd05061d58066820f0c7c65140f3837e019a008c01100cd02160e08067810a205c033818d01e622bc463809f1d2a23c2079c13b010a205c03380f3031a027c1fa898481e7019c09d8960810b03cc042813b118d0216042829101e6063400383e7027623c2079c067031a258416d82d3010b019c0d78085130a063404f8960810b019c0d788af031a36a439087630e3e1b246e78467045608940a08e0712c2041c4bd8123040e32a414f8611051e382c1c885cd050209fc0798629010a07247d282cd0cfd08ae03381af031a36a438f8dcf12f208ac0838c6b12c23b444bd422b80ce06bc4bc818d1b521cac370822b12f6092c2fb422b80ce06bc0c68da90e3e373c30d89610f9a25dc17a897e835f063409d877f0efa231c04f869311e1037620f87bb1bd9035e2e287b90445022623c80d680cf022470380668113019c0448107035e03740a088e2835f0224782810681bb063421086bb102e2ae438f8dcf195e050446f40d78c26191c3174089831a108404480d704ae053440b83f501b905366ed8ab881bb022406b814d118e02240c684210fb227f44f685670dba1b7c8338e1713ea36a4757829108ca03744fb414d84ae06340778fe71ab21cf4654881703ca033c6e7871f1b520a44720823e81af02240c6842113e203bc3a182571d4a0b1a044d04d13e20a744f6406780ce06344f7809f14e60b4c03382650112041c74589ee811306346d4872b0dc2019c13281070586079452e4047829a05441154029808e034401480f10cd6397c044817d0465022636085db03f205f41154067831a0994083829b0eba035c15d8691031a09940838da908421c8c71d83bb019e019c53e85df0c9e0ec43b84067831a36a408382a30e3e373c8238a610242063412680f1185e36a439586e1058e10843918e3b07760eb430d81e3008e018453387f70ff2193c7e580670ab63e8c357819702fa022431a8d211a12134c0d742bb831a099408380d71b521cac37083ad13d90a6e13280d7102e0a6c3ec87db0ea10a6e40b818d020e027c14d83f510220c5c53e40d781ae0a443ec87db057616e440b42bb831a1084132810705220bf406b89f708ca3abc3918e3b0776033c23c875d202a27c206bc29104ca041c12680f1031a1084151809f06de0f940878029060a205c55c8e150e3e048408f8dcf01ae411c341804707ce203c40982ba860b06341328107049a0a8c1f280cf013e390440888150b710bf623c8265020e063421083050776033c098811d02520c541518e1505f90c561328107031a27c43ae82fc860b063471d872315720bf66e2881685630f0c19942658562050417e830511c2040c15c82650282063447888e30ce6205c2e0866e860b050408182b904ca0bf445f89fc85fb063404f88c685630ae4081826508f20f3409482b11ba50b6e04f8984852f0e9454641ed84ae1a1a0c6c1ed027e050c45781ed11e60bf414b82db020e11cc12d8c83019e40540f688f305fa0b6c083814303190bf60f6814305fa194447842fd85fa25140f642fd860a0b6c08381ed11e60c5417e8fe7049a050c47042fd85fa07b418a8305090a050c0f688f311c223c449d82970b561bac1db831d11cd0bf618a830505b6041c0f68143066223847428107049a186c24b839d0286177c75384470dfe0bf218ac1ed0e660c54198c14311c50c5616d8107060a07b416588f2860b20640f642fd81de3f1c76288ea85b705140f6c2db03da23ba176c31501110b6e09d88ee83db27ec1fc880b101a07b43a8881683db260c0f68e0714f60b2e12b8fe683db260c538824d0596205c0f68b488597) (ReplayFast.packedGroup 6 0x177c21986ff027e11cc24b870f011e0054257801f063208ac2bd858d1f96190c76e895504720402047c0a90ca210cc0a28497011e0dd423b85c5056e0ea2054c61b0f86177c1fd855f0ab60cc41a9831708ed023e1318332811303a4711407b802222dc03c8473115a22c40c486ff0e1e22ec45e87cf1172192403d870302461a8445a82f5052622ca03cc011029100ce3bc803300f2027c3d7407980f21dbc19b407980661de43b9842107960b7c03c8783011e1ed405487910c9a393414c878b015e048c3d78f590112124a054c033090e0ae2047c0790f0600cc3bc87730842121c24083cb05be2ae4339871f0f16051c3d78c6b029101e603c87910ee61de4019876f1c0e1e2c14f856506b21ed203cc0330ef21dcc21083cb05c21aec3da846715721c7c17d80788067023c3d787a900661e4423982dd0312197409f83b3195a1e6c3b9879f0f2a1de407781dc811f1ea40c4879b001a1de203cce070f1500ce0a287a8800b11341e680051daa1154205400586360dec37c82130432004405d800500f200cc0478c0f11ae02a41b58bc881532db412b80df13b1023e18d86f90426086403c80330a561164226808f032a064c0bd82d906de13b47ce82d51785023e18d837b0df2084c00280790066004418d808f057e30cc08a8bce811f14ac5b681950326023c5e88c41177a0d041e7408f86ca0dac5e98bd506822ec2019cc25022a2f32002c0bb0df2083c10c82130636054c22b83d1078e11343108633057606dc2708033029e023c6118c0b184a30b45d78c19179a0b74263859b04f2020401882950da21b3c35e8ddf0e921cbc6f3800503f20bc42d685170a2a067406480cb07ae176422581c7038a3a3a047c4570df2083c10c844d0c66054c1e882bb0426023c2038409048e00440548501030102a6008840707fa182c0c0408f88ae1be410c844d0c6606dc0a983d1057600fc20283fd09da02da03cc0bb0df2083c1098407081203041238079006606dc6098c29032a064c6248f99178101e620384090df2084c10780c1048e089405d8219007e0c6c0a9819b011e01e46118c2d185230642cd8279037207d406a86bf18561ac4054408f982a303c6068c091826131c13c800517921b9401882ef06ce305c2c18c1080f31be4107819b080e102410980c1048e00fc0a9840507fa060c05b819b080e1024123845908aa0f4c276897d011e01e40b04183844a00fc1148183032a30720c1c19b080e1024123845908aa0f4c276897d011e01e40c14229857e09e40028dfe818308a40608032845302ec37c8213036e304c614822902f62fba114c40507fa3edc7cd8348837310141fe80b68183054c1bd86f9007e084c10c820f017603040cd840507fa3edc05b418383262eda0b0c193177502de1a48343016e11c2060c011080e0ff4060860b02c2060606f81d082c3302c613817f17cd03060cd80f3002203540b0834101822f346058c25185a30645f38c2b01020b74263859b0a260e0c35a82bc81830604060817b03062f12060c45708b2066c1468c0911da09e4060418388ae11640cd828d057e05ec5f28beb17da09e41b38b2c83033034611817b17d105860c08161181a2fa40be8bba8303302c5f3817d17710586008816108ae11640cd828d04f2060415f88ed0181060657688ed0452064c5d9416198122edc0be8be481832bb412b80df133102ee0b086f9041e0864109837b0636054c22c8457080e102422681b3037200cc14686330182060c12380bb186e30a460f8bd717de09e41148af1079e06041a08bc0830713b42c240bb830630cc05d8bce8307101c20482470306110c311848501762f2c23d8bc4890b306c5f5847b84f208a457c4443988a02ec5ec4183979a02ec61240c18df2086422b844d037218cc22c820f03660a340198213063603040c18442818310141fe83430692030437c847180a23de20c1c40707fa182c0c1847b01762f645e58bcd17aa11c413c85f316ad11ee2038409048e0ff43058c45184a306c5f58c410c4608a42f98b288307308c61a818317d1110e37c821308863122238cbcf0c462f6205bc45908aa0f4c03580b708df023c01140bb810202ea1bdc3b908aa11341bd444793c225bc04f89e283330664258443f864a10fc6b244439852060c5f743a39abe060c68d438b9b1a326c0cc8d5e83e71084316822e824f2a2c09381f286db095c49041058f9a116c32785630faa04141c9415b8f9a116c3278563076a417c3ea810582b60412160c35107420a9405282c1027214bc1fb838a81b3191c06c42b9857205221a9c4b506a505960788164806f00dc72942ff87aa0bfa0acc1590b3a0a6a082c105074508ee17586f70e0e0db411d44358aba09821f9c8dd001a257a1f6c95109aa236a1dec4510e95074639486ed03a2270a1bbc0111265062628c843503110d560c6837c831314642188429080205142fa83bd092a0fcc0c681890216116c1aa837d0082136c6f98799038602142c881b105260ddc137860704390dbe5f78bf10c462fa216cc45708aa0b642488c3486a70cc42d040e582c2070a06dc0e501b6008a0f9c3530a820dba0d1c3b706f900166f385b103e607d4002849f03450b6662484608583373c38f869d0e0239cc1f6870c81630c5416082d88033006400980b080ef0c6c03b4287863e)))) (q (q (ReplayFast.packedGroup 6 0x1cc4d380391342105403189990022266c55c872b0dc201941638133133a027c4d287bd13120b040ad803480cb0044709899a80c70a3c207405b802200e4039806500b6018c583801115da0a9c2b2406384ae018c233822f05520d5c38f806100d2373c577822100ff095c21080ef0105018e2108b23099a2be42318e5d1f61016e032809f007201cc099828900fe016c420883f1646095c13884211d5e09a41ab871f01a603440318dcf153637d4756829502423b3202dc25702660a2421080ef045e09a41ab871f019e01840348dcf00b62c3c22480839f7609840f1809d0ccd016e43d81eb00b501fe0088065013e2c140f58011105e016a032c14300722c8420d80111606095c419883701de2ad481b81e50146399c163806900c6019408f81210db21b7458686631b9e38ec33a826102ce3a34254809d163632dc65f8639206500e6008814300722854581809f00fd00e60a1813b010a00e44d1809f010500e6042814300e60f9c01c808f164d00e61f380e904ae11e47f3901500722bd2042c143027601cc50f8a1b12ca08bc23387210ec603a41f3903d143a00e41f1828f1ebe37ac50b408387ce269203fc3e7160901ce03987df06b101ce81c8073028601d4592800d1b8a2c52039c3f5002201cc04f8b0480e701cc09d809f0dda11fc57b89a5025204cc58b84651cc609a2039c27100e601d600885a880e7027c41d835880b70cec2ef839a809b004415b40459aca35bc1b5855880732bdc04f8a12806b095c125899e8067027c5c5402d828a19540c48487002a06d40198015006a11cc656813f0312121c01c802d07e6252a016c0150dfe0624243828f09f22334016891c8073005437f803508e632b409f807b0312121c2498039129224dc4a5894311a6409c241891d05260b3c47e8363063a05d201cc493079200cc00a86ff006a11cc656813f00f6062424384690072236c46a88d111ba120c1a8830d073e08ec1478147119a0a4c1b14039827e11cc656848703121bfc00a802d801a00b201ac47304ca02ea019c6ff002a195401980ad07da338a019c0330caa11cc387813f0dfe05140c4807b04b6358401a88d311aa23441cf8d8b0072233405688c919c60a746bc82b7046e34740e681df07d6353201cc13f002a0514149826e806b1bfc32a8189090e003405682cf19c500ce00a81450312074a016c3ed00f624fc4a488db12a2240c15284348003000432a8d94800300446ca80011b2202e40a485790ae235246c68197032a044c64d4001806a337c0168085198206cc69680330da61acc33c807f070e02440008082806705e46c3402d9a9200e464d802d1abe06540bd8d8d1f32346a016c0850072326c01d803519be330405c82130412339c6aa80c702a200b4019807f0c1e19d434286630eb201140818072807335240428193032e05f46af8d8d1a363ecc1098d77010a154c008820901520ec406a4035806a326c01c81c71a9100e60fa80351936021405c8d8d0716061468d848d02d208246968d77050a349c0ec88f6806b021405c8c3700723304042803500b602e40d98d2d0102361c01d87e1009a01d468d81d50d6619e408c83a31b1a0cfc6bf80310125016e66080b900761f840268075087230dc6a480f3037e03dc3888d1b02fe363419f8d7f06fa05b201accc10172021401d87e1009a01d421c8c3706820cd46c680351a9206540bf8d5f1a36016c7d04035810a02e461b81b31a5a020401a803992fa02547d04035810a02e40d98d2d009a00ec03a83391afe0d046c6831b1a360e8c0ea821500721abc6c9803519cd044e08c8d5e810b02140c78c9b0bc2044a0c7cd0103f206446c641139a02070c08981c302f3163c6ca411399be33046c3838703de326c0fa8d8d050e35fc089818f1abd044e01e80b9186e044c0bc8d1b0e220cf4809409386ce024a0f7c191045107762678158817308e46a480b903ee085c7c78d9103ba07bc7cb8d8d1afe361c66f8387050e330211cc1ef042e07dc7cb81e3052107be11c81ef1935085e11c8c9b042e07be0f78d951b1a163c0cb8d48842f08e40fb8057048d077611c81f703ba0ae46c681f50d2e03120eec1dd078636546fb8216857313dc0fb82b919be08b40f58592857308e404e824783d6031211cc0bd017e08e40fb80511f2e164a11ccf9103ef077468d8239193607dc6bf8ced03d6091a0fbcd1b0472326c0fb80bd048f36340bf8d4883ef07e40f78d1b03ba07ac6a48cc102db361c174836702f6357c10a816d0e9a07da0b6c215042605b46c9423982fa06146a4822983ea363210bc58f038507e66ca858b038507d62c58d9483df16246ca41dd87e20fe40ee81ef1b1a02247bf41ef83ba07ac6a483bf09ee164c0bf8f911a3507760f58d4919363bfc0e3c17d032e346c34b8d8c838b147414d414f885a053a0decc8d190e0dac62641b988023bb20cec5a10535060e2968f51159602945184107820e32846cd83231b3d041e0838c9f064a3672083c321020d02de05b8b7e830306c43828f4a82c315641b387811ad1053e6458de118bd04563f589d7013e25b2080c3150c89035614c8689054d032e0dd86e9038503260a9815703790306498878f119e052404f83268177192c75a40b7813e28f2057c1ef16d102a61d88a6c811f0b5c594401f8c1a085c30240158ca2) (q (ReplayFast.packedGroup 6 0x257c48182c112a2158c17f80ad1572123c6d48413073a0574249865b1dd636dc18783cd062a0d6a056c37712062454056872a8283256c2318465092602244a440ad8dc20eb2043c10300f1012e21f8d6c803305040e180190a12012c6e080ac803308ac0e180f3003205040564019810e05041f883bf00960be417b80c70166006432f40b7855a176412a842701de29ac3d9874f1b9e397c09c81cd034101160b080448023004405b40a78022029a06ac01101a902be00880ae8183004406041d180220742106c011041904de00881368477004415342398022172a11bc0111d4108a60088872844300445b24217802228ca105c01116d1081e0088b7283f300445b741f7802226f20fac011165d07be0088a3483c3004457f41df80222dc20ecc0111661075600889be83a700445bb41c780222dfa0dfc011170106d60088b6c836700444dd41978022270a0c9c0111389064600889c0831f004459a418580222bb20c1c011165905f600889a882f700445994179802221120bbc011157505d60088acc82db0044568415b80222aba0acc011131905460088a3a8293004451c4147802228520a2c011146d050e0088a20824f0044502411f802228f2089c01112d103ee008826e81ef004458240eb80222df2069c011166d03466898d3d02fa3212063c4370d4d00161e680051be501c60388024817308547c940a3868e0092049c45d08a6102c22e845307020dfc6f9858f00bd023e1528f1d040e048c147861102ee1a62042c5a50b06026a041c01115a500ce0af81c28053098c19d4025804a00a411f8a48805300940428028804b004405d80250292009405d8093047e02a40198007128100ce49f8025805202ec04980250106212404f823f167a2cfc19b83e702b626ac051803301de1c7c6e781671579020e05d823f0276048c014829f0126027c0418b9713a20f9c05c8b911eb22c42041c029053e02ec049828f0aca273c1f3840f1395009601480bb0106023c0128a46811f02ec01480832072023c063802515b9031e07780930052034c117871f1b9e020c068816700661f7401480c7161d034e0148083004a2e5a068c0b9005203bc049822f0e3e373c0b382af0065031e0778421054a106205dc1430059023e0478487027e00540c4832e811f00a4041808f004b009401440b98052024c04f8b971c0e2cfc7088dcf0e3e0f9c6d48b90814736a411789ca811f028c4e74029802224a40088029012628c404f8b6107ce2d746d4871f1b9e04ec4dc830b002200a40498a31013e2d84430815b00660f9c5ae8da90e3e1bf409983fb16b2154c07d8182805300440a18928804b0f7c81c809301520094014808f149100a61f38271054603d405c8133051208cc2ef83fb0c9e056c2ad855f00660cc41a983170c0a04b420982491d5e1d0c163871f1b9e397c53080eb05ea011c0908adf131e2b6441081af005207ca05cc2a300f601fc0f288fa804b009448540a984da0cda041d0390152020c52440a9813e024a051c13b127d024e0088b5f148a02a45c980a3167600345c28093127902a600880a31676186c5af8adb1c0e2c341508a4507f61f342a981e10065028e0518b9511120d62051c93d00222d7c522813b0596273204acd8b198a0d9c6c14093825204cc23e8889027627341df812700662b6c077812908fa04c406781670d3638ec74e8b9307be2c341f383bb08362e3a042c093010a2912049c467011e285c0418a4711a204ec4b5822f0e421d8c1ef8a23071e0b42047c8d10276050c4b58a45045e1cac37083ad140d020e0428083148616ac5228ded01ba1c8450b87631cca381c5114083810a03a40478479202a020c511408f88f2291420f808f12d6096c0a690611445023e09d88d0810b050c4684083853a281a019c9390066050c5c440339482021459c8033171a001c0418b8a80670fd401940858066004430d888316b60f7c19b842315ae2c2c4e4829903ca01fa041c01116b6220c14f812307ea2e3470a8337139101fe07a8421049a3eea039c405041500e62be857f0071019664a836b189d00ee01d81c280c7056416640399b0632741908d8a806b00441334025802201cc09d803504de00e40318065160e0f9c59180ef0492050c5938da9185e07b438f80611622373c21b850907860ac47088f3310da2be458f837302662c6476a83a1004901960088073027600d4137803900c6050c03284671eb61c7c6e7824906ae01a4030832b019e03bc04181eb076202147f38aef00fe0a64211408580222bec57683c3024611d2041c011027600d413781eb0456016a032c83500ca056c58d406580222c0c1248fe715ea03bc0328b0d06da1a2c6e781671569019641a83fb0c56157c2ad833080c7018c0a189a280c700441f389a1134e266c124841515721cac37080650f920b1a01cc13b12ca00e40a18a1a8073004409d803504de01cc1248a1f0fbe08bc39586e103d600e4509805b8c36177c1cd84228073004450a8631140100d609d8073028600e401a8a1f143628644b2806300b62872031c011142a08bc3918e3b0e36108412b84670b560f8c707875f07de285c1748f49021d016e01a8073027625940a18011142a287c50d822f0e561b8412b87df140207941638299067500d6008813b00b6266c3e480110276016c4cd81431346) (ReplayFast.packedGroup 6 0x7f40bc8249030600f4064802d00d6035c07a80d2807b018401e848b074a0bac19681951a9d03c60f4808708060312069c2fd00461d1c0d4829b04d20a4205ace4b022e168c05a822280eb005403c8af30e4e284a01ac3e7000d007e054818d0b25005600f8225000e01e40a1801500ea02ac069846704a20d5c03080dc803f02ec00f4007817600d45168161158e0a9400380cf00f202ac12b83e4800f00d456380f1006a28b40b082a500f203bc0038b4508ca0b047ad8b4b0e3e373c09c809d01fa158c0f58396806b02ec055809f00f2058405d823f145e02ac09280fd084e2ae438f86fd08ce001c512825b006a040c51383a103d2021c0ae85531ea6239404e83f7091203120aec23f145e01e40b080bb0156109c55c872b0dc2280c09283b101aa159a081c15d050e38ba07ec44f1df100d611f8a2f00f202ec54280aa800f03c415880fd05ce00d41588161000e0494085403582ee00d207ece810b46040c0d183db01f905de03c8a2d01de05842108ab90e3e373c56382a502ce140c09c412580f2096c0678c8301d228a2023c12504de008c1a6804682c303c40c7809f02850436064826d04c63b7201ec03d052501e609d807881fb2d3c04f8a2881eb3b54194830880f301e44da80f5015608fc4db800712cd01e603c89ad02fa03d400f89990f7e091c16883e91f9501e603c823f136d01e64b380f50156001c4da817d01ea007c4cc85e301561efc327824713160de47e582630582183403c89ae81eb121c0c48967135a005411340f1817602aa06ec17702860f9c0ec813b02fa05e40f483f50176034c055846b1eb61c7c6e786fd01ba00a4130809d018900a614c80290475037615881eb010e060c48781f480ff021c051404784aa104200fc13b003e02ac06e82a3008e0f9c07889b710be21745a8824d035e01fc1f281c91b5103c606e82b9008d037600f823f145d011e05586c5003e00d611f8b56803f02ac09d801f006a001c4da885901fa11e40234035803e02ac09d862112ce043406e8a2d049a03c200fc13b044a02ac00f896703e600d406783b0803f04ec1f382250156007c4d880fd08a200d200fc0f5054604ec1f3824b0bbe02ac11284151f76078c01a864f0456114430b83b1003203f418b80cf135a007c0b082eb019104363108a2d0e120372078cded0b461c8c71d896701e203a46f4892104cd037651680dd145d02ae0bd813b1366095c0868b53046237145aa82b1031a042c05580cf190602245a6410d821a0fd45aa410d82f604340f28ac4821b043409d89b303d2098c0bd82570c9e350a148c24f0521072e76a8741068a070a00cc1e9031a0ac400c83550b323dfc062410d82f604ec4d98257145603bc42a85df006a193c1f3861707622d3418b80cf08d6007c0648069039604345a182e905620d5215dc15d07310ae61128074808f28b40238b4e856f03240ae802480df05741ca402d80de00b2043c087005901ae035802c80e301c401642b1877e00b20f5c3b50059030e061802c817b02f401640bf817e00b2059c0b3005907a60f5802c833b055c0ce4019831a0062025c04b014506460f4819080ff0a8c03f4093831a024a01ac64f006902c680f80b0855f17fc0a84103876e040a0b0c41502c10a9e18d843c85430c6c180429586360c1a149c31b060500961a5802485230d0c0124287875e0092137c2f9004901be037802484db1424012426b89fe0092134c501004901ae035802480db01b401242678856009212ac3130049093e1888024819310dc012401d8192007207ec2a303e639c470a40cd81fa0332123c55f0ab60cc4168413b827600b2062c0c500590916432831f064a31ca120cd3b1a720c8463b4133868e00941208245026631f2122c31f064a31ea120c347004a354c63f83211aa1082666a81cf19b5039e2bf857d1a5632fc6b58d431aea35c4018836701cd0136115843b00b60132086c41b021a0f720f4c9e9051e26ca0dfc4390049004600881be833b14740d883c5088106660dd8209051901e622d83ff20be01e20c3c331071a06720a7c14f033216cc0c38c6283af13ac2738398839b05241d083a503de070673c8024837304a41464107820e028a0b0c4631bf905060778d58827f036c17e41339a9e0c8c6a9412184823e82081c47901560f8409840a98772009202ac0431bee3b540f381b9085603a402a82fc810b013411d81d11ac500e601c808481370d1c04d8024810f0f0c012407b9b020d9c661402d80f60d6401680a9010e1e9c04f87768183380480340a987ea01ee081807b0152048409f8161018204cc00388cb028203720d0c28f1c59048609080a98152021a090c13f11b2058448980c10266093c13586e30be2248a023c24d05463d646d4807f06e207cc0d781210e3e1b1c6e78047038105860b0801502c202a403c4161820601ec09f8161010e030409988d90282381c491828f053e048c12c86ee82c3021c081807b027e05040608133013e119c20f8ab90e421d8c7058e071199030601680c08267040c03d80a90266021a081c103005a01e20aec30f004904ce09f81328283168c03c8e55092616ac099c1e911b902b62188024810f00b4043807b11b6256c1bb80ad124a08fc4af8467051e103c0eb8492815b021c03d824511b6256c0998949025205043d68377047e))) (q (ReplayFast.packedGroup 6 0x3ec4075869907ce074c39280e303bd00ae05d813b007e08fc0e381e5005500fe11f813b0176037c0338465053a00fc070809f024627ac060c0c11d59038614e897514b610842d3403f853a07a411583e7007e25d452a81e504ae1ab201fc0e10e3e373c01f80e383d60412070cf5b0e59019e018823f13b22944657809f1b9e2e9438f83e700cd037e01880df015e0fd40da40df847e064c08f80c1195d00b601680c481bb01fc01c80f281b704ec0e84037823203ea015c271006d00661388018800f00ac00340d984e203c2014c2710051035e0c3800681ab06e400340d38332001a068c2710321018e031800680b7016c00340cd84e20602065c27101a9032613880ca818f29b400340b18162001a061c0cd000d02f62208006816b08cc00340ad84e2083200bc017000d007600e8006804f009c00340ab84e206b2054c271055d028e138823a81331b5c0034093840a001a048d039000d02261ae8006810b3d8c00340818256001a03ecf17000d01e6703800680e73c4c003406d85a6001a02fc61b000d0176146800680b304a400340578406001a02ac283000d013e0fd8006808f0804003404382b20a3c4cb4041834e001a01fcfb108be173201bc007051e064452c8257028100d60d2800680630ac40f48355031a00140e140198032001a017d03d000d00ae095846e8017021c061800500be070c0dd84d70a3a00ac150800b008211e480a81b0802b001415083c50385001600280151daa137c021802b0062005476a800501c6137c021815303ce00bc17e403182a601b416d80e0800b005404c8004803f0ef4003400583d2005476a80e909be010c0f390150762054c17e802b04ce21f42de825d09be010c01582551daa099c0028153003e02142f580ff0821007e0358087001e031402c805701aa18dc2f581d101a100560c681e9056203cc00a85250b85006611c8018802b07a40c680f30062137c0a980150432083c1c886b9003e09ac00b40318086137c81e8294805f010c26f803501f2395c07182150235009600180a302de359a00dc2b5000d000e0f48037033e00dc6348031003631c401781b7191a3134001867b0a6a1264338871903d231e40128c8f0a1a073c2ab4037803631c40178c9303d200fc2c48036807f313401880030cf614d400d8c71005e06dc6468c9303d2322c25d8f9f191e15dc01bc04f018900c600d8c71005e06dc6468c4d06be0da40de8c8909be010c01f402f83d2313400d8c7102ae317c0e1802f031a011c01b821b043a00c417986a9190e19e47d4809118a601f402b80da808f07a44974037803631c40f481c30a3a313462f802f18f200dc35486790c1e314c34b814e806f3134017818b0782322c64884ed03b900c662f821d006e0bcc643401b833607a401881bb01e6011c012856d0035011e0f48031004a067a018c1e9191e066c63c8c4d01e602040c682bd0d6619e404884a90062315c64380e91e8500fe0158086804b15c4649401b82aa011c01283ff00a2031402b822d003601e44be803f05b602ac02a813107620ef411c403f807e002407e839280ab03140288047003601e44be816900ae00940aa82db01563b2417e821f08fe17f4251401b818a0144023801b00a203cc26c802502aa146c1d8859f01560a6a010c4790041011e26f800500860554062802500ae08b402a8047018e00d416d8089054e024a012c05101e61364062805702aa017402181e705fa03a414a802512f9017602880c50266028c054805d0df20ec4039801b8242028c054809b020e0a2c00d407380f206e40b482371f42090c3e3405d813608b402b81550426083c06d807d00f225f47d0807309e2090c02e89550372001c13c8c21074e307203cc28500f2001a055c4ef0432084c06f80e9012602ec153864f025902a612282408127164c051818d1da9014602780c500a23e3c7cc81b70b25013e11681630d2e164a00cc27d009e006203cc0a3020e026c13a8273048a349203ac26d050e0ada027c17304ea09cc6944047815a10a414a4035837e10bc14a4025849e0092016c2710805006e13a800680330a1400340158562042a003c079000e00d405d80ab084202d4016801508c636a439186f10036006403481ed00ea0d5c3ba83f7019e098c14b8c93144a024c711401b805a03740034019800e0324016803504da04340f4864f010e028c0128edd003202641b982ec802b02d403c80bb015600d400a800714522bcc00d828906ae01a4086401b800e00d400a8af30bc628a442980b5017602ac03c847d009e01a406480a9017a2d4419580cf0df204c400d8047022d02f606c8006809f01e401a8a29016a02ec055800706ae119c027402d816a01e405d80ab006a001c030802d14520d5c2338289009f03645a8402d800e02d401a80bb0156018403a85e3017a08ac05980bf00f210842318da9185e1dd41ab87210e4603b41fb80cf1b761bc41d886f903fa098c0ff804f144a0a5c064802d00d6035c20880f505fa008c1278045038a1d1a027c6f9009d02d603c80bb0156108401a8015000e092412b8179030a050c0ec80dd0bc6118c6d48061017e0d3c39080cf1b761be4069804f822202d402740d3800e005403c8257030a03740308143017602ac01a81d908c60d3c06783b103fe36a43918e3b0de202f405980bf0bc6) (q (ReplayFast.packedGroup 6 0x6ec0af822b00b2017c03c805d1f36009c02b8047089e0e140298006802b00a4010822b00b2165c18a855f00c60222007c1e900520004010822b0afa15a405e4009801e000401a80090b0615b40ce400980020024007857d006a15a40ce400983d2003c0db8029000204ec015802f00120054131804c802b016403980fa801300c40f480c50052006400a90531e86002403a8fea803307a404d807f02660afc001802d0049003e0f480290002008411580590376001400c8451003e034c027805700b60c5400780db0356039c001802500fe00b6190804a803307a4000802700be0352006c0bb003200343f7800103d2016a006c0190002003403c8a1a801b07a4000800d0032295c09d897100b200b40988479005605c4535875b0dc20eb4506402d8062006452681e9000204ec006802b14b225c452b825b019e320c017827e805701641328099207608641ec4029878a0392010c04107aa03ca00cc00103d202d402d80210002003403c8b2515d20eac0188021001a00040f4813b13ce2e840778079164a2ba40178ba90d2a411c0b3809d174e07ac2b18397003203f2010c031000204ec00685ef109a1fac010807916290086018809104be17bc01784250b5602dc571400d8052008405d8031001a082a014c0bb0291008600081e9017608a402d4019819e002c34081c08017033c0848061018900060f4822b017604ec005802b0002037c11f81c6800300c400580bb0276008400089e907ea1faa000c021003204ec05d81e90456002c015800100c232bc077854b0d3638ec11f8bad07ce2eac20d8257021d008600c813b017607a4115800b005600846578dcf0e3e401c0334021803204ec05d81e90456002c015823f011d006609d800b00f604ec05d81e90456002c015801901be0a74210806708ca3abc39586e103ca0b0a005c031000202fc0f480bb02761844005802d004205245268971051e11b401486db0ec618a40f28cb306d2351a014c2c902910086016813b00521c7c70b86c9004100a66f68ab91b52108411e8972804300c4233802d03d204ec05d8001017e002c30886210dbe1da4010811d005200e4147827b042e02ac764814501c2054409b8e0f0c4a0dac1b2852b196a332410881c28073119c30880d90c5214ac0e1803903ca0b1201cc031000a085c3278094805308ac014827701b1008601884810016184411580210052028c054829d015e37b439080ab06c2051407480a10762003c06540218ed2119c3088021051e0a042068628804300c4089842115721c8410b84810c2200e40a883610042051201cc0310156085c1f380ec805b00c40f4813b0176000405f800b0c2202cc1158123055600e470a81350d9a00b414780f503660f9c056403980621844310822b007203443f5802d0d9a2efc78e8105027900e60188611045632bc34c86cb005a0a3c1058039001b003407540398062082c091861107ce074c392810503bd00b615581230502066c04b8f910091002e005802d0062048c310822b013e00e470a899102b2010c4ca82a907ce193c12481cb0129002e308822b12c628340938421007e0a3c0d082e3005202a429585a30b56070c0648a0a800307a411580bb02760004015800b12c6283409384210eba08bc0d08a010e4214ac3b180f30bd600fc14c802901520334732808b1d92282a01fc96301fe049a005c13b017607a411580010056002c016c993007e13ec0b6400b8062048c09d80bb03d208ac000802b0c42002c04f80391c2a00b44c8403980520a7c041402d80862654327802d00720aca015c03100ca048c015823f132e2b940608aea80cb08fc508402b80520a7c11f8010800302ec015800100ca0aac11f808f1f62373c36c80dd0592071a06ec03105563ec46e7871f013e3d6c803828907ce2e92047c03103d208ac05d813b13b227a40c982c1109a277c07189ea80cb000409d806500f708fc4ba4065800200ac05d813b0032037c14e8031084208fc5288465082d006611f8a58800300c40f480bb001604ec310807b00021fac00c8149149a295c236825b0c621b6c3b18e0b0b461d340b84019806201ec09d80bb00021fac308802b03d2002c115812305563ec438b869903e21b2c140819b01e603741e280390afa15a413583050031000603d8611005607a405d800b045604ec014802d007203cc0cd800102460a043668bbf195e3c7404e813d03d60312000c03100720004526897100d2019203dc1e9001608ac09d807b005203c4016841d03ca23d2016c26d00fd002e0058005005901ee018802b017604ec0f480d9013e048c15580f51c2a045416089dd03d6158c01680c5000a0274047807b1b11036606c829d01f225cc07fc42104ae053207cc41f04b2053206cc6110c42054411a8c590a56168c09b81c3019300143a6402b806207a405d813b00560a3c01f80f1015e03d4089815100420a3c0a88ded0e421d8c23384810c2218840a281371c1e3ac41b0862506d6021c06c827b06ca32d41088cc88043119c1e680e908f20ec4064800500420f8c13340f5813e048c1558e15032d03c601881e9045600a41f380f10366159410b40f183d208ac01480ab015a03b60a280e1809a04343e582d0815b1844091856503aa0e2407181f6807f00c414786110c4207a411580d104160524056800d0246) (ReplayFast.packedGroup 5 0x103d208ac02d803103d2001400380c5013a000400a8003001a121c09d80af01220044005814702a2044c34880088017027c0cb808301ee401c07782ad1f0d001e0188087001a121c1ce8f750e4236ec38f86fd03d6000400180af000e024432480110016054405280828017027c0ed8009805e0512003c1ef013e081a002c00103d2008400283c5000e006c05840078062000409d800503d208ac001800d090e016c05780b3017e0184001800d03d23e6c06d8037000e00242b4856b1ae634640bf8d4280130e841d28465090e073415d835703ed001e0f48d3f1a2a35c40bf857d1ad9001609d8005000e07a401d80b3017e08ac03b80130ac60b92002c00703d2070c002813b00060034004800b0e461e82005c031001a000c0048465083a02cc05f806103d21bc471d800f03ee07bc1f180ef06ae081c0058fd3007a07e2007c52d0d6e154c27b8592801300c40d9821702ea08840528252800f00040f480f3006a00ec0e180b3017e01841158003001a01c4035808100460024003805103fa00c400780a7042e05d411080a519a9003e232848f0e3e1bf4007848f0e3e373c3b6811303ee0bd40ac400f828e056c0f080a504123d4a004c06b000207a40798035007602cc05f822b00de113c09f4007806201840f4822b000600342438001000e016c057400788ca0e840fb81ef069e0d5c067825101860782001c1e9000208ac02d803103d2003c00480c5013a00540038001005e00a4019830901e60034144848702761a5407d80db1d5e006400180450e3e1c8c27b81151b9e1c6c034826b002e015c042807d0b460a641f78261149d002600a800f03d20004014813b010e002407d801d02d6052c0cf401d806207a400380f303d602340438015001e0004017802900660c2409d802b004208ac02c80fb01b6128c001805f062a157c04481010b12015410f812f08c2309c1918c24802b000403c400f806207a400381c3000200bc0148033061203cc0068289004208ac09d8487017e0144007801701ae01b402b8695018e3abc14c872b0dc2005400e85e70172024a00ac031017e018409d8487006e036c02282c7022a07941ab8a08801f00c405980bf00c207a40038001005e00a40198309001a0a24243813b00121a5475780790abe1c8c01b80db0b261bc471d804509ee09ac0eb81150d6e05941f18b1c801308ac02d4007806207a4000800d090e04ec00480bf0166003c00381b700c200bc144802900560084115805b00f202c434a80551d5e1c846dd80fb01b611143e080cf0eea111a003c029004208ac00a83150ad6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23982 : (runProg 6 (evenMask 217) (s23982,get4 s23982 0) p23982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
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
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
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
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s23982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4332 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1286 90),(R (R Z5223 u79 79) u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2229 107),Z6430,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3092⟩,⟨⟨(R u1 Z200 1),Z4592,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1490,(R Z5464 u22 22),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6828 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3390⟩,⟨⟨(R Z559 u79 79),(R (R Z4821 u8 8) u87 87),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1778,Z5666,Z1778,Z1778⟩,⟨Z2662,(R Z7457 u94 94),Z2662,Z2662⟩,Z3684⟩,⟨⟨(R u20 Z997 20),(R Z4960 u22 22),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1994 u70 70),Z5786,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2879 120),(R Z7779 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩,(R (R Z3996 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4387 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5258 u79 79),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2249 43),Z6522,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3158⟩,⟨⟨Z317,Z4668,Z317,Z317⟩,⟨Z1577,(R Z5494 u22 22),Z1577,Z1577⟩,⟨(R u49 Z2505 49),Z6857,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩,⟨⟨(R u45 Z633 45),(R Z4853 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1850,Z5693,Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z7560 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩,⟨⟨(R Z1065 u22 22),Z4996,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2051,Z5829,Z2051,Z2051⟩,⟨Z2942,(R Z7822 u64 64),Z2942,Z2942⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4507,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1397,(R Z5278 u79 79),Z1397,Z1397⟩,⟨(R u45 Z2300 45),Z6634,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z398,(R Z4746 u8 8),Z398,Z398⟩,⟨(R Z1647 u64 64),(R Z5535 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7005 u70 70) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3560⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4874 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1882,Z5726,Z1882,Z1882⟩,⟨(R u120 Z2772 120),Z7647,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3823⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z5016,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u120 Z2092 120),Z6014,(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2984,Z4081⟩⟩,⟨⟨⟨Z141,Z4554,Z141,Z141⟩,⟨(R u90 Z1442 90),(R (R Z5421 u22 22) u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6787,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3318⟩,⟨⟨(R u78 Z498 78),(R (R Z4801 u8 8) u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5560 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2575,(R Z7142 u94 94),Z2575,Z2575⟩,Z3619⟩,⟨⟨(R u90 Z927 90),(R (R Z4922 u22 22) u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1949,Z5758,Z1949,Z1949⟩,⟨(R u120 Z2819 120),(R (R Z7740 u64 64) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3873⟩,⟨⟨Z1173,Z5042,Z1173,Z1173⟩,⟨Z2201,Z6350,Z2201,Z2201⟩,(R u107 Z3033 107),(R Z4208 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4348 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1335 90),(R (R Z5227 u79 79) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2234 107),Z6450,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3101⟩,⟨⟨(R u65 Z233 65),Z4602,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1515 u94 94),(R Z5468 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2456 u64 64),Z6842,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3420⟩,⟨⟨(R Z587 u16 16),(R Z4839 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1782,Z5672,Z1782,Z1782⟩,⟨(R u120 Z2671 120),(R Z7500 u64 64),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3708⟩,⟨⟨(R u20 Z1001 20),(R Z4967 u87 87),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2017,Z5797,Z2017,Z2017⟩,⟨(R u120 Z2883 120),(R Z7784 u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4412 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1362,(R Z5262 u79 79),Z1362,Z1362⟩,⟨(R u107 Z2269 107),Z6554,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3182 u64 64)⟩,⟨⟨Z333,Z4700,Z333,Z333⟩,⟨Z1584,(R Z5501 u22 22),Z1584,Z1584⟩,⟨(R u113 Z2511 113),Z6870,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4859 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1859,Z5705,Z1859,Z1859⟩,⟨Z2731,(R Z7587 u64 64),Z2731,Z2731⟩,Z3763⟩,⟨⟨Z1078,Z5002,Z1078,Z1078⟩,⟨(R (R Z2075 u8 8) u56 56),Z5854,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,Z2957,(R Z4031 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4518,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1413,(R Z5283 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2311 45),Z6674,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4770 u8 8) u79 79) u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5540 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7025 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R Z4880 u8 8),(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1887,Z5733,Z1887,Z1887⟩,⟨(R u120 Z2776 120),(R Z7656 u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3845⟩,⟨⟨Z1151,Z5022,Z1151,Z1151⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6054 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2989,Z4088⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4560,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u90 Z1451 90),(R (R Z5429 u22 22) u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2334 45),Z6796,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3324⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4805 u8 8) u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1731,(R Z5578 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3635⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4927 u79 79),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1959,Z5763,Z1959,Z1959⟩,⟨(R u120 Z2867 120),Z7750,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3878⟩,⟨⟨(R u120 Z1242 120),Z5049,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2205,(R Z6366 u94 94),Z2205,Z2205⟩,(R u127 (R u107 Z3042 107) 127),(R Z4224 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4358 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1342 90),(R (R Z5233 u79 79) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6470,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4624,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5475 u22 22),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6846,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3436⟩,⟨⟨(R Z591 u16 16),(R Z4843 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1818 107),Z5678,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2688 49),(R Z7511 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3716⟩,⟨⟨(R u20 Z1005 20),(R Z4971 u87 87),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2038,Z5805,Z2038,Z2038⟩,⟨(R u120 Z2887 120),(R Z7791 u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R Z4011 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4488,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1384,(R Z5268 u79 79),Z1384,Z1384⟩,⟨(R u107 Z2273 107),(R Z6566 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3208 u94 94)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4737 u8 8) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u127 Z1602 127),(R Z5524 u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2516 113),(R Z6972 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3522⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4863 u8 8),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1866,Z5711,Z1866,Z1866⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z7604 u64 64) u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩,Z3773⟩,⟨⟨(R Z1094 u87 87),Z5006,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2082,(R Z5954 u70 70),Z2082,Z2082⟩,(R Z2971 u26 26),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4528,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1421 20),(R Z5290 u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2316 109),(R Z6725 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u127 Z3296 127)⟩,⟨⟨Z463,(R (R Z4775 u8 8) u79 79),Z463,Z463⟩,⟨(R u80 Z1661 80),(R Z5546 u87 87),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2551 113),(R Z7086 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3601⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4886 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1892 45),Z5741,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2785,Z7668,Z2785,Z2785⟩,Z3859⟩,⟨⟨Z1158,Z5027,Z1158,Z1158⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6074 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2993,Z4103⟩⟩,⟨⟨⟨Z185,Z4568,Z185,Z185⟩,⟨Z1466,(R Z5449 u22 22),Z1466,Z1466⟩,⟨(R u109 Z2357 109),Z6808,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3372⟩,⟨⟨(R u43 Z522 43),(R (R Z4810 u8 8) u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1755,Z5655,Z1755,Z1755⟩,⟨(R u113 Z2616 113),Z7406,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3654⟩,⟨⟨(R Z988 u87 87),(R Z4932 u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨(R u120 Z2871 120),(R Z7758 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z3974 u8 8)⟩,⟨⟨Z1254,(R (R Z5211 u22 22) u79 79),Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z6394,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3056,(R Z4236 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4364 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1353 90),(R Z5252 u79 79),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2245 43),Z6494,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4640,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1572,(R Z5483 u22 22),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z6851 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨(R u80 Z608 80),(R Z4849 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1833,Z5685,Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R Z7530 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩,⟨⟨(R u20 Z1009 20),Z4991,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z2047 u111 111),Z5817,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u120 Z2892 120),(R (R Z7796 u64 64) u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩,(R Z4017 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1392,(R Z5272 u79 79),Z1392,Z1392⟩,⟨(R u107 Z2277 107),(R (R Z6597 u64 64) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u80 Z387 80),(R Z4742 u8 8),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1625,(R Z5530 u87 87),Z1625,Z1625⟩,⟨Z2522,(R Z6994 u70 70),Z2522,Z2522⟩,Z3546⟩,⟨⟨(R Z749 u16 16),(R Z4869 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1876,Z5718,Z1876,Z1876⟩,⟨(R u120 Z2762 120),Z7613,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3814⟩,⟨⟨Z1134,Z5012,Z1134,Z1134⟩,⟨(R u120 Z2087 120),Z5990,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z2978,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4543,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1431 20),(R Z5305 u79 79),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2324 109),Z6758,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u120 Z3301 120)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4779 u8 8) u79 79),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u80 Z1671 80),(R Z5553 u87 87),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2555 113),(R Z7109 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4892 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1930 109),Z5753,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2810 u56 56),Z7708,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3863⟩,⟨⟨Z1163,Z5034,Z1163,Z1163⟩,⟨Z2175,(R Z6094 u70 70),Z2175,Z2175⟩,(R u43 Z3009 43),(R (R Z4194 u22 22) u79 79)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4581,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1471,(R Z5458 u22 22),Z1471,Z1471⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6819,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3378⟩,⟨⟨(R u107 Z547 107),(R (R Z4816 u8 8) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨Z2642,(R Z7433 u64 64),Z2642,Z2642⟩,Z3672⟩,⟨⟨(R u20 Z993 20),(R Z4954 u22 22),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1990,Z5776,Z1990,Z1990⟩,⟨(R u120 Z2875 120),(R (R Z7775 u64 64) u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩,(R (R Z3983 u8 8) u79 79)⟩,⟨⟨(R Z1279 u26 26),(R (R Z5216 u22 22) u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2224 43),(R Z6414 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3077 u64 64),(R (R Z4315 u22 22) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4338 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1287 90),(R (R Z5224 u79 79) u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2230 107),Z6434,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3096⟩,⟨⟨(R u1 Z206 1),Z4594,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1503,(R Z5465 u22 22),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6833,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3412⟩,⟨⟨Z565,(R (R Z4823 u8 8) u87 87),Z565,Z565⟩,⟨Z1779,Z5667,Z1779,Z1779⟩,⟨(R u120 Z2665 120),(R (R Z7460 u64 64) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3688⟩,⟨⟨(R u20 Z998 20),(R Z4961 u22 22),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1995 u70 70),Z5790,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2880 120),(R (R Z7781 u64 64) u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R Z4003 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4388 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5259 u79 79),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2250 43),(R Z6534 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3176⟩,⟨⟨Z318,Z4676,Z318,Z318⟩,⟨Z1578,(R Z5496 u22 22),Z1578,Z1578⟩,⟨(R u113 Z2506 113),Z6858,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨(R u45 Z634 45),(R Z4854 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1853,Z5696,Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z7569 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩,⟨⟨(R Z1067 u22 22),Z4997,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2054,Z5830,Z2054,Z2054⟩,⟨Z2946,(R Z7829 u64 64),Z2946,Z2946⟩,(R Z4026 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4513,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1403,(R Z5279 u79 79),Z1403,Z1403⟩,⟨(R u45 Z2301 45),Z6638,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u80 Z399 80),(R Z4748 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5536 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7006 u70 70) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3572⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4876 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1884,Z5727,Z1884,Z1884⟩,⟨(R u120 Z2773 120),(R Z7651 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3825⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z5018,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u120 Z2094 120),Z6022,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u90 Z2985 90),Z4082⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4556,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u90 Z1443 90),(R (R Z5423 u22 22) u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2330 45),Z6788,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3321⟩,⟨⟨(R u90 Z501 90),(R (R Z4802 u8 8) u22 22),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5561 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7144 u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩,⟨⟨(R Z932 u84 84),(R (R Z4923 u79 79) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1953,Z5759,Z1953,Z1953⟩,⟨(R u127 (R u120 Z2821 120) 127),(R Z7747 u64 64),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩,Z3874⟩,⟨⟨Z1201,Z5044,Z1201,Z1201⟩,⟨Z2202,Z6354,Z2202,Z2202⟩,(R u107 Z3035 107),(R Z4212 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4350 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1336 90),(R (R Z5229 u79 79) u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2238 107),Z6454,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3102⟩,⟨⟨(R u65 Z237 65),Z4604,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1516 u94 94),(R Z5470 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2457 u16 16),Z6843,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3432⟩,⟨⟨(R Z588 u16 16),(R Z4840 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1784,Z5673,Z1784,Z1784⟩,⟨(R Z2678 u84 84),Z7502,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3710⟩,⟨⟨(R u20 Z1002 20),(R Z4968 u87 87),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2018,Z5799,Z2018,Z2018⟩,⟨(R u120 Z2884 120),(R (R Z7786 u64 64) u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩,(R Z4007 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4470,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1381,(R Z5263 u79 79),Z1381,Z1381⟩,⟨(R u107 Z2270 107),Z6558,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3205⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4704,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1586,(R Z5506 u22 22),Z1586,Z1586⟩,⟨(R u113 Z2512 113),Z6871,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨(R u109 Z663 109),(R Z4860 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1861,Z5708,Z1861,Z1861⟩,⟨Z2734,(R Z7596 u64 64),Z2734,Z2734⟩,Z3764⟩,⟨⟨(R Z1089 u87 87),Z5003,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u120 Z2078 120),Z5855,(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2958,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4520,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1418 20),(R Z5286 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2312 45),Z6682,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z4772 u8 8) u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u80 Z1657 80),(R Z5542 u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2532 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4881 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,Z5735,Z1888,Z1888⟩,⟨Z2778,(R Z7657 u94 94),Z2778,Z2778⟩,Z3847⟩,⟨⟨Z1152,Z5023,Z1152,Z1152⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6058 u70 70),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u90 Z2990 90),Z4096⟩⟩,⟨⟨⟨Z174,Z4564,Z174,Z174⟩,⟨(R u90 Z1452 90),(R Z5444 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2335 45),Z6800,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3325⟩,⟨⟨(R u90 Z505 90),(R (R Z4806 u8 8) u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1742,(R Z5579 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R Z7282 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3639⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4928 u79 79),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1962,Z5765,Z1962,Z1962⟩,⟨(R u120 Z2868 120),(R Z7753 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3879⟩,⟨⟨(R u120 Z1243 120),Z5054,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2206,Z6374,Z2206,Z2206⟩,(R u127 (R u107 Z3044 107) 127),(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4359 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1347 90),(R Z5247 u79 79),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4626,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5479 u22 22),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u80 Z2479 80),(R Z6847 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3437⟩,⟨⟨Z599,(R Z4844 u8 8),Z599,Z599⟩,⟨(R u107 Z1819 107),Z5680,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2694 49),Z7523,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3719⟩,⟨⟨(R u20 Z1006 20),(R Z4974 u87 87),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z2043 u111 111),Z5808,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u120 Z2889 120),(R Z7792 u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1385,(R Z5269 u79 79),Z1385,Z1385⟩,⟨(R u107 Z2274 107),(R Z6574 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u80 Z384 80),(R Z4739 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u127 Z1605 127),(R Z5526 u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2518 113),(R (R Z6973 u70 70) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524⟩,⟨⟨(R Z746 u16 16),(R Z4865 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1867,Z5712,Z1867,Z1867⟩,⟨(R (R Z2757 u22 22) u56 56),Z7608,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩,Z3774⟩,⟨⟨Z1122,Z5007,Z1122,Z1122⟩,⟨(R u120 Z2083 120),Z5974,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2973,(R Z4041 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4530,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1422 20),(R Z5298 u79 79),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2317 109),Z6738,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u127 Z3297 127)⟩,⟨⟨Z474,(R (R Z4776 u8 8) u79 79),Z474,Z474⟩,⟨(R u80 Z1668 80),(R Z5548 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2552 113),Z7087,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3602⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4887 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1918 109),Z5744,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,Z7673,Z2787,Z2787⟩,Z3860⟩,⟨⟨Z1160,Z5030,Z1160,Z1160⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6078 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2999,Z4104⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4570,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1467,(R Z5451 u22 22),Z1467,Z1467⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6811,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3373⟩,⟨⟨(R u43 Z525 43),(R (R Z4811 u8 8) u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1756,Z5657,Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z7410 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩,⟨⟨(R u20 Z990 20),(R Z4934 u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1975,Z5771,Z1975,Z1975⟩,⟨(R u120 Z2872 120),(R Z7762 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R Z3975 u8 8)⟩,⟨⟨(R Z1275 u26 26),(R (R Z5212 u22 22) u79 79),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2218 43),Z6402,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3067,(R Z4244 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4374 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5253 u79 79),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2246 43),Z6506,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4652,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1573,(R Z5486 u22 22),Z1573,Z1573⟩,⟨(R u49 Z2491 49),(R Z6852 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3463⟩,⟨⟨Z615,(R Z4850 u8 8),Z615,Z615⟩,⟨Z1837,Z5688,Z1837,Z1837⟩,⟨(R u113 Z2712 113),(R Z7535 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3737⟩,⟨⟨Z1042,Z4992,Z1042,Z1042⟩,⟨(R Z2048 u111 111),Z5823,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u49 Z2902 49),Z7797,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4019 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4502,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1393,(R Z5274 u79 79),Z1393,Z1393⟩,⟨(R u107 Z2278 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u127 Z3255 127)⟩,⟨⟨Z389,(R Z4743 u8 8),Z389,Z389⟩,⟨Z1626,(R Z5532 u87 87),Z1626,Z1626⟩,⟨(R u49 Z2523 49),(R Z6995 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3553⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4870 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1877,Z5720,Z1877,Z1877⟩,⟨(R u120 Z2764 120),Z7618,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3816⟩,⟨⟨(R (R Z1142 u70 70) u94 94),Z5013,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2088,(R Z5994 u94 94),Z2088,Z2088⟩,(R u90 Z2979 90),(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4544,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1432,(R Z5310 u79 79),Z1432,Z1432⟩,⟨(R u109 Z2325 109),Z6779,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4781 u8 8) u79 79),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1673 u94 94),(R Z5554 u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2556 113),Z7112,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩,⟨⟨Z883,(R Z4895 u8 8),Z883,Z883⟩,⟨(R u109 Z1931 109),Z5754,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7711 u64 64),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩,Z3864⟩,⟨⟨Z1164,Z5037,Z1164,Z1164⟩,⟨Z2176,(R Z6165 u64 64),Z2176,Z2176⟩,(R u43 Z3015 43),(R (R Z4196 u22 22) u79 79)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z4582,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1472,(R Z5459 u22 22),Z1472,Z1472⟩,⟨(R u109 Z2363 109),Z6822,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3380⟩,⟨⟨(R u107 Z548 107),(R (R Z4817 u8 8) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1772,Z5663,Z1772,Z1772⟩,⟨(R u20 Z2648 20),Z7447,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3675⟩,⟨⟨(R u20 Z994 20),(R Z4955 u22 22),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1991 u70 70),Z5777,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2876 120),(R Z7776 u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩,(R (R Z3984 u8 8) u79 79)⟩,⟨⟨(R u90 Z1281 90),(R (R Z5217 u22 22) u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2225 43),Z6418,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3078 u64 64),(R Z4321 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4340 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1292,(R (R Z5225 u79 79) u87 87),Z1292,Z1292⟩,⟨(R u107 Z2232 107),Z6442,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3099⟩,⟨⟨(R u1 Z207 1),Z4596,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1513 u94 94),(R Z5466 u22 22),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6840,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3415⟩,⟨⟨Z579,(R (R Z4824 u8 8) u87 87),Z579,Z579⟩,⟨Z1780,Z5669,Z1780,Z1780⟩,⟨(R u120 Z2666 120),Z7474,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3690⟩,⟨⟨(R u20 Z999 20),(R Z4963 u22 22),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1996,Z5791,Z1996,Z1996⟩,⟨(R u120 Z2881 120),(R Z7782 u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z35,(R Z4392 u87 87),Z35,Z35⟩,⟨Z1360,(R Z5260 u79 79),Z1360,Z1360⟩,⟨(R u43 Z2251 43),Z6542,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z320,Z4684,Z320,Z320⟩,⟨Z1580,(R Z5497 u22 22),Z1580,Z1580⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4856 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1856,Z5699,Z1856,Z1856⟩,⟨(R u113 Z2725 113),Z7583,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3761⟩,⟨⟨Z1076,Z4999,Z1076,Z1076⟩,⟨Z2060,Z5835,Z2060,Z2060⟩,⟨Z2947,(R Z7839 u64 64),Z2947,Z2947⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z88,Z4514,Z88,Z88⟩,⟨Z1409,(R Z5280 u79 79),Z1409,Z1409⟩,⟨(R u45 Z2308 45),Z6646,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z402 u70 70),(R Z4749 u8 8),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5537 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3575⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4877 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1885,Z5729,Z1885,Z1885⟩,⟨(R u120 Z2774 120),(R Z7652 u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3830⟩,⟨⟨Z1149,Z5019,Z1149,Z1149⟩,⟨Z2097,(R Z6046 u70 70),Z2097,Z2097⟩,(R u90 Z2987 90),Z4083⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4557,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1446,(R (R Z5426 u22 22) u87 87),Z1446,Z1446⟩,⟨(R u45 Z2331 45),(R Z6792 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3322⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4803 u8 8) u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5564 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7151 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩,⟨⟨(R u20 Z941 20),(R Z4925 u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1955,Z5761,Z1955,Z1955⟩,⟨(R u127 Z2827 127),Z7748,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3875⟩,⟨⟨(R u20 Z1206 20),Z5045,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2203,Z6358,Z2203,Z2203⟩,(R u127 (R u107 Z3037 107) 127),(R Z4216 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4352 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1337 90),(R (R Z5230 u79 79) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2239 107),(R Z6458 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3103⟩,⟨⟨(R u65 Z239 65),Z4612,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1517 u94 94),(R Z5471 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6844,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3433⟩,⟨⟨Z589,(R Z4841 u8 8),Z589,Z589⟩,⟨(R u43 Z1789 43),Z5675,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),(R Z7503 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3712⟩,⟨⟨(R u20 Z1003 20),(R Z4969 u87 87),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2020,Z5800,Z2020,Z2020⟩,⟨(R u120 Z2885 120),(R Z7787 u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4472,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1382,(R Z5265 u79 79),Z1382,Z1382⟩,⟨(R u107 Z2271 107),Z6562,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4734 u8 8) u79 79),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1589,(R Z5521 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z6872,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3517⟩,⟨⟨(R u109 Z664 109),(R Z4861 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1862,Z5709,Z1862,Z1862⟩,⟨Z2742,(R Z7601 u94 94),Z2742,Z2742⟩,Z3765⟩,⟨⟨(R Z1090 u87 87),Z5004,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2079,Z5866,Z2079,Z2079⟩,(R Z2968 u26 26),(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4522,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1419,(R Z5287 u79 79),Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R Z6721 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3294 127)⟩,⟨⟨Z455,(R (R Z4773 u8 8) u79 79),Z455,Z455⟩,⟨Z1658,(R Z5543 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2549 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4883 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,Z5738,Z1889,Z1889⟩,⟨Z2779,(R (R Z7659 u64 64) u94 94),Z2779,Z2779⟩,Z3854⟩,⟨⟨Z1154,Z5024,Z1154,Z1154⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6062 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u90 Z2991 90),Z4100⟩⟩,⟨⟨⟨Z176,Z4565,Z176,Z176⟩,⟨(R u90 Z1455 90),(R Z5446 u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2337 45),Z6801,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩,⟨⟨Z512,(R (R Z4807 u8 8) u22 22),Z512,Z512⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z7399,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4929 u79 79),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1964,Z5766,Z1964,Z1964⟩,⟨(R u120 Z2869 120),Z7754,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3881⟩,⟨⟨(R u120 Z1247 120),(R (R (R Z5208 u22 22) u79 79) u87 87),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u43 Z2212 43),Z6378,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3045 107),(R Z4232 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4360 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1348 90),(R Z5248 u79 79),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2243 43),Z6486,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4628,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5481 u22 22),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u80 Z2480 80),(R Z6849 u94 94),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3439⟩,⟨⟨(R u80 Z602 80),(R Z4846 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u107 Z1827 107),Z5682,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2699 49),Z7525,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3722⟩,⟨⟨(R u20 Z1007 20),(R Z4976 u87 87),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z2044 u111 111),Z5809,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u120 Z2890 120),(R (R Z7793 u64 64) u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩,(R Z4015 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4494,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1388,(R Z5270 u79 79),Z1388,Z1388⟩,⟨(R u107 Z2275 107),(R Z6582 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3210 u94 94)⟩,⟨⟨Z385,(R Z4740 u8 8),Z385,Z385⟩,⟨(R u127 Z1611 127),(R Z5527 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2519 113),(R Z6986 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3525⟩,⟨⟨(R Z747 u16 16),(R Z4866 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1870,Z5714,Z1870,Z1870⟩,⟨(R Z2759 u22 22),(R Z7611 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3810⟩,⟨⟨Z1125,Z5009,Z1125,Z1125⟩,⟨(R u120 Z2085 120),Z5978,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2975,(R Z4043 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4534,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1423,(R Z5301 u79 79),Z1423,Z1423⟩,⟨(R u109 Z2322 109),Z6742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4777 u8 8) u79 79),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1669,(R Z5549 u87 87),Z1669,Z1669⟩,⟨(R u113 Z2553 113),Z7089,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3603⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4889 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1924 109),Z5745,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z7701 u94 94),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩,Z3861⟩,⟨⟨Z1161,Z5031,Z1161,Z1161⟩,⟨Z2155,(R Z6082 u70 70),Z2155,Z2155⟩,(R u43 Z3002 43),Z4112⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4572,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1468,(R Z5452 u22 22),Z1468,Z1468⟩,⟨(R u109 Z2360 109),Z6812,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩,⟨⟨(R u43 Z531 43),(R (R Z4814 u8 8) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1768,Z5658,Z1768,Z1768⟩,⟨Z2626,Z7424,Z2626,Z2626⟩,Z3660⟩,⟨⟨(R u20 Z991 20),(R Z4935 u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1981,Z5772,Z1981,Z1981⟩,⟨(R u120 Z2873 120),(R Z7767 u64 64),(R u120 Z2873 120),(R u120 Z2873 120)⟩,(R Z3976 u8 8)⟩,⟨⟨(R Z1276 u26 26),(R (R Z5213 u22 22) u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2222 43),Z6406,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3074 u64 64),(R Z4248 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4376 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5255 u79 79),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2247 43),Z6514,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z300,Z4656,Z300,Z300⟩,⟨Z1574,(R Z5489 u22 22),Z1574,Z1574⟩,⟨(R u49 Z2495 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3464⟩,⟨⟨Z618,(R Z4851 u8 8),Z618,Z618⟩,⟨Z1841,Z5690,Z1841,Z1841⟩,⟨(R u113 Z2714 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3756⟩,⟨⟨(R Z1063 u22 22),Z4994,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2049,Z5825,Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z7798,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4504,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,(R Z5275 u79 79),Z1394,Z1394⟩,⟨Z2294,(R (R Z6599 u64 64) u94 94),Z2294,Z2294⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u80 Z396 80),(R Z4744 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1627,(R Z5533 u87 87),Z1627,Z1627⟩,⟨(R u49 Z2525 49),(R Z6997 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3557⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4871 u8 8),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1878,Z5722,Z1878,Z1878⟩,⟨Z2769,Z7644,Z2769,Z2769⟩,Z3817⟩,⟨⟨(R Z1143 u94 94),Z5014,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u120 Z2089 120),Z6002,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u90 Z2982 90),Z4074⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4545,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1433 20),(R (R Z5419 u22 22) u87 87),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u109 Z2326 109),Z6781,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u120 Z3307 120)⟩,⟨⟨(R u78 Z492 78),(R (R Z4782 u8 8) u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5556 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7136 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4896 u8 8),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1939,Z5755,Z1939,Z1939⟩,⟨(R u120 Z2816 120),(R Z7733 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3866⟩,⟨⟨Z1166,Z5039,Z1166,Z1166⟩,⟨Z2177,Z6182,Z2177,Z2177⟩,(R u107 Z3028 107),(R (R Z4200 u79 79) u87 87)⟩⟩,⟨⟨⟨Z194,Z4583,Z194,Z194⟩,⟨Z1477,(R Z5461 u22 22),Z1477,Z1477⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6823,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3382⟩,⟨⟨(R u107 Z554 107),(R (R Z4818 u8 8) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1774,Z5664,Z1774,Z1774⟩,⟨(R u120 Z2659 120),Z7448,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3680⟩,⟨⟨(R u20 Z995 20),(R Z4956 u22 22),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1992 u70 70),Z5780,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2877 120),(R Z7777 u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R (R Z3990 u8 8) u22 22)⟩,⟨⟨(R u90 Z1283 90),(R (R Z5219 u22 22) u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2226 107),Z6422,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3090,(R Z4323 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4346 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1293,(R (R Z5226 u79 79) u87 87),Z1293,Z1293⟩,⟨(R u107 Z2233 107),(R Z6446 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3100⟩,⟨⟨(R u65 Z232 65),Z4600,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1514 u94 94),(R Z5467 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2435,Z6841,Z2435,Z2435⟩,Z3417⟩,⟨⟨(R Z586 u16 16),(R Z4838 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1781,Z5670,Z1781,Z1781⟩,⟨Z2668,(R Z7492 u94 94),Z2668,Z2668⟩,Z3707⟩,⟨⟨(R u20 Z1000 20),(R Z4964 u22 22),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2006,Z5793,Z2006,Z2006⟩,⟨(R u120 Z2882 120),(R Z7783 u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R Z4005 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4404 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1361,(R Z5261 u79 79),Z1361,Z1361⟩,⟨(R u43 Z2252 43),Z6550,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z323 u8 8),Z4688,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1583,(R Z5500 u22 22),Z1583,Z1583⟩,⟨(R u113 Z2509 113),Z6869,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4857 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1858,Z5700,Z1858,Z1858⟩,⟨(R u113 Z2726 113),Z7584,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3762⟩,⟨⟨Z1077,Z5000,Z1077,Z1077⟩,⟨(R (R Z2072 u8 8) u56 56),Z5844,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,Z2949,(R Z4030 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4515,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1410,(R Z5282 u79 79),Z1410,Z1410⟩,⟨(R u45 Z2310 45),Z6658,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4769 u8 8) u22 22) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5539 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3578⟩,⟨⟨(R u80 Z820 80),(R Z4878 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1886,Z5730,Z1886,Z1886⟩,⟨(R u120 Z2775 120),(R Z7654 u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3842⟩,⟨⟨Z1150,Z5021,Z1150,Z1150⟩,⟨Z2102,(R Z6050 u70 70),Z2102,Z2102⟩,(R u90 Z2988 90),Z4084⟩⟩,⟨⟨⟨Z156,Z4558,Z156,Z156⟩,⟨Z1449,(R (R Z5428 u22 22) u87 87),Z1449,Z1449⟩,⟨(R u45 Z2332 45),Z6794,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3323⟩,⟨⟨(R u78 Z503 78),(R (R Z4804 u8 8) u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5572 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7261 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩,⟨⟨Z953,(R Z4926 u79 79),Z953,Z953⟩,⟨Z1956,Z5762,Z1956,Z1956⟩,⟨(R u127 Z2830 127),Z7749,(R u127 Z2830 127),(R u127 Z2830 127)⟩,Z3876⟩,⟨⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z5048,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2204,Z6362,Z2204,Z2204⟩,(R u107 Z3041 107),(R Z4220 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4357 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1341 90),(R (R Z5232 u79 79) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2240 107),Z6466,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3104⟩,⟨⟨(R Z244 u70 70),Z4616,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1523,(R Z5473 u22 22),Z1523,Z1523⟩,⟨(R (R Z2459 u16 16) u64 64),Z6845,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3434⟩,⟨⟨(R Z590 u16 16),(R Z4842 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1815 107),Z5677,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2687 49),Z7507,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3713⟩,⟨⟨(R u20 Z1004 20),(R Z4970 u87 87),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2021,Z5802,Z2021,Z2021⟩,⟨(R u120 Z2886 120),(R (R Z7790 u64 64) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩,(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4474,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1383,(R Z5266 u79 79),Z1383,Z1383⟩,⟨(R u107 Z2272 107),(R Z6565 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3207 u94 94)⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4736 u8 8) u22 22),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1599,(R Z5522 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2514 113),(R Z6873 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3521⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4862 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1863,Z5710,Z1863,Z1863⟩,⟨Z2751,(R Z7602 u94 94),Z2751,Z2751⟩,Z3769⟩,⟨⟨(R Z1091 u87 87),Z5005,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u120 Z2081 120),Z5915,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z2970 u26 26),(R Z4039 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1420,(R Z5289 u79 79),Z1420,Z1420⟩,⟨(R u109 Z2315 109),(R (R Z6722 u70 70) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨Z459,(R (R Z4774 u8 8) u79 79),Z459,Z459⟩,⟨(R u80 Z1659 80),(R Z5545 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2550 113),Z7085,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3598⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4884 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,Z5740,Z1890,Z1890⟩,⟨Z2780,Z7667,Z2780,Z2780⟩,Z3858⟩,⟨⟨Z1155,Z5026,Z1155,Z1155⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6066 u70 70) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u90 Z2992 90),Z4101⟩⟩,⟨⟨⟨Z180,Z4566,Z180,Z180⟩,⟨(R Z1464 u84 84),(R Z5448 u22 22),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u109 Z2356 109),(R Z6805 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3339⟩,⟨⟨(R u43 Z519 43),(R (R Z4808 u8 8) u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1754,Z5654,Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z7405,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3653⟩,⟨⟨(R Z986 u84 84),(R Z4931 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1967,Z5768,Z1967,Z1967⟩,⟨(R u120 Z2870 120),Z7755,(R u120 Z2870 120),(R u120 Z2870 120)⟩,(R Z3895 u8 8)⟩,⟨⟨(R (R Z1248 u84 84) u87 87),(R (R Z5210 u22 22) u79 79),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u43 Z2213 43),Z6386,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3052,(R Z4234 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4362 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1349 90),(R Z5249 u79 79),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2244 43),(R Z6490 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4632,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5482 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R Z2482 u111 111),(R Z6850 u94 94),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3460⟩,⟨⟨Z605,(R Z4847 u8 8),Z605,Z605⟩,⟨(R u107 Z1828 107),Z5684,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2700 49),Z7526,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3733⟩,⟨⟨(R u20 Z1008 20),(R Z4977 u87 87),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z2046 u111 111),Z5814,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u120 Z2891 120),(R (R Z7795 u64 64) u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4495,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1391,(R Z5271 u79 79),Z1391,Z1391⟩,⟨(R u107 Z2276 107),(R Z6586 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u127 Z3244 127)⟩,⟨⟨Z386,(R Z4741 u8 8),Z386,Z386⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5529 u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2521 113),(R Z6993 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3540⟩,⟨⟨(R Z748 u16 16),(R Z4868 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1875,Z5715,Z1875,Z1875⟩,⟨(R (R Z2760 u22 22) u56 56),Z7612,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩,Z3813⟩,⟨⟨Z1128,Z5010,Z1128,Z1128⟩,⟨Z2086,Z5986,Z2086,Z2086⟩,(R u90 Z2976 90),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1430 20),(R Z5304 u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2323 109),Z6754,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4778 u8 8) u79 79),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u80 Z1670 80),(R Z5552 u87 87),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2554 113),(R Z7098 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4891 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1925 109),Z5750,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7704 u64 64) u94 94),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩,Z3862⟩,⟨⟨Z1162,Z5033,Z1162,Z1162⟩,⟨Z2172,(R Z6086 u70 70),Z2172,Z2172⟩,(R u43 Z3007 43),Z4116⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4580,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1469,(R Z5454 u22 22),Z1469,Z1469⟩,⟨(R u109 Z2361 109),Z6813,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3376⟩,⟨⟨(R u107 Z542 107),(R (R Z4815 u8 8) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1769,Z5660,Z1769,Z1769⟩,⟨Z2628,Z7429,Z2628,Z2628⟩,Z3671⟩,⟨⟨(R u20 Z992 20),(R (R Z4952 u22 22) u87 87),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1986,Z5774,Z1986,Z1986⟩,⟨(R u120 Z2874 120),(R Z7772 u94 94),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R (R Z3982 u8 8) u79 79)⟩,⟨⟨(R Z1278 u26 26),(R (R Z5214 u22 22) u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2223 43),Z6410,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3075 u64 64),(R (R Z4313 u22 22) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4380 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5256 u79 79),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2248 43),Z6518,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z315,Z4664,Z315,Z315⟩,⟨Z1575,(R Z5492 u22 22),Z1575,Z1575⟩,⟨(R u49 Z2499 49),Z6856,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3465⟩,⟨⟨(R u45 Z631 45),(R Z4852 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1849,Z5691,Z1849,Z1849⟩,⟨(R u113 Z2718 113),Z7552,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3758⟩,⟨⟨(R Z1064 u22 22),Z4995,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2050,Z5826,Z2050,Z2050⟩,⟨(R u113 Z2937 113),Z7803,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4023 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1395,(R Z5277 u79 79),Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z6630,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u80 Z397 80),(R Z4745 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1636,(R Z5534 u87 87),Z1636,Z1636⟩,⟨(R u49 Z2526 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3559⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4873 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1879,Z5723,Z1879,Z1879⟩,⟨(R u120 Z2771 120),Z7646,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3818⟩,⟨⟨(R (R Z1145 u70 70) u94 94),Z5015,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u120 Z2091 120),Z6006,(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z2983,Z4078⟩⟩,⟨⟨⟨Z139,Z4547,Z139,Z139⟩,⟨(R u90 Z1440 90),(R (R Z5420 u22 22) u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2327 109),Z6783,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3317⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (R Z4799 u8 8) u22 22) u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5557 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7141 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3618⟩,⟨⟨(R u90 Z926 90),(R Z4901 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1943,Z5756,Z1943,Z1943⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7737 u94 94),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩,Z3868⟩,⟨⟨Z1167,Z5040,Z1167,Z1167⟩,⟨Z2178,Z6298,Z2178,Z2178⟩,(R u127 (R u107 Z3031 107) 127),(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4584,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1489,(R Z5462 u22 22),Z1489,Z1489⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6824,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3388⟩,⟨⟨(R u107 Z558 107),(R (R Z4820 u8 8) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1775,Z5665,Z1775,Z1775⟩,⟨(R u120 Z2660 120),(R Z7452 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3683⟩,⟨⟨(R u20 Z996 20),(R Z4959 u22 22),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1993 u70 70),Z5781,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2878 120),(R Z7778 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u90 Z1284 90),(R (R Z5220 u22 22) u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2228 107),Z6426,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3091,(R Z4330 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23982 ok23982)
