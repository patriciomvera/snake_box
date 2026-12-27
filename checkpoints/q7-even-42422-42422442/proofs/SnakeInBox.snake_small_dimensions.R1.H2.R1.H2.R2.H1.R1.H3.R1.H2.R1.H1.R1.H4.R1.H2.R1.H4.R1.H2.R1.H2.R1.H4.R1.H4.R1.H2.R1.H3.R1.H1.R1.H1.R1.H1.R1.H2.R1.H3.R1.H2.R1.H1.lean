import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s13844 : Store4 := (node (node (node (node (node (lf 90117) (lf 132503030800529) (lf 6778560549) (lf 3285391)) (node (lf 79174300680324) (lf 1144019871287689374) (lf 13503584177088541573222) (lf 131951999451166)) (node (lf 10805780631) (lf 131405666967695) (lf 1693419988264583256) (lf 136352327729216)) (node (lf 128104984289447) (lf 15101272217) (lf 3473695) (lf 129754184122416))) (node (node (lf 2483200005) (lf 2007229) (lf 15638257831) (lf 3219847)) (node (lf 927828394254614662) (lf 869299194305052832) (lf 62129856913457) (lf 131952938975276)) (node (lf 10551960982613777367054) (lf 16174948559) (lf 2072701) (lf 6493992581253686394892)) (node (lf 129205167038635) (lf 2056395) (lf 3326251) (lf 129205167038635))) (node (node (lf 9597689991) (lf 34638576115755) (lf 16712016041) (lf 92368640737296)) (node (lf 114908697059469) (lf 15638143173) (lf 132507057856721) (lf 136351925076026)) (node (lf 1008911880453079192) (lf 102762974726248130400632852) (lf 115457101795695841518534718) (lf 10738581518)) (node (lf 59926403915789) (lf 778271) (lf 3522881) (lf 59926403915789))) (node (node (lf 2885787659) (lf 1135012671898730668) (lf 8389533805) (lf 94568200896536)) (node (lf 7674638247921714299016) (lf 13893197963) (lf 16443662549) (lf 136354475212896)) (node (lf 1384489) (lf 2023623) (lf 3326217) (lf 8707655926492527198244)) (node (lf 8707709974640019669132) (lf 876645) (lf 3375457) (lf 8707709974640019669132)))) (node (node (node (lf 1138821) (lf 1080969475564830864) (lf 15638241445) (lf 3457393)) (node (lf 94567664820356) (lf 1581121) (lf 140203907735783) (lf 1376296)) (node (lf 14563942553) (lf 8191291231262545068174) (lf 1121531563521933528) (lf 9298239982621621616704)) (node (lf 97318121808009) (lf 778315) (lf 3195173) (lf 13154877508))) (node (node (lf 11074084997) (lf 16443220133) (lf 1908841) (lf 3441021)) (node (lf 44531361898509) (lf 125358554259588) (lf 62129722499121) (lf 1572928)) (node (lf 8191075032088930599054) (lf 132505178595473) (lf 1711436586065690716) (lf 6494019602851450667020)) (node (lf 1053944578930204810) (lf 6510321749) (lf 3309873) (lf 1053944578930204810))) (node (node (lf 11208417415) (lf 7010609527555859234970) (lf 7315742763) (lf 105562780467216)) (node (lf 114909770817679) (lf 14564335753) (lf 1085498367919390896) (lf 131954281152576)) (node (lf 10773348923201055662084) (lf 680007) (lf 1148555359906676926) (lf 104463134605326)) (node (lf 95119232770189) (lf 1826975) (lf 3293511) (lf 95119232770189))) (node (node (lf 11476787339) (lf 69823350956091) (lf 139104127639725) (lf 116558433779736)) (node (lf 1243039678052057092) (lf 7315529741) (lf 16980549861) (lf 139654083887216)) (node (lf 26940786663433) (lf 6510288981) (lf 3293453) (lf 846770199574429734)) (node (lf 35737416605713) (lf 1925349) (lf 3490145) (lf 35737416605713)))) (node (node (node (lf 80273610948740) (lf 12550824083) (lf 16443547845) (lf 3252619)) (node (lf 9961376916589078724614) (lf 175926223028272) (lf 1144046262788374758) (lf 131952670539816)) (node (lf 2080595979) (lf 6510223439) (lf 17114833147) (lf 14161526846)) (node (lf 11879653513) (lf 614427) (lf 3162407) (lf 15973449838))) (node (node (lf 13221601413) (lf 1396180759831953430) (lf 13282160193960349040680) (lf 3359103)) (node (lf 26939175837705) (lf 1892551) (lf 111225344864161882050265136) (lf 1966192)) (node (lf 123705863954585) (lf 132506252353681) (lf 1139548161054703836) (lf 8707655913298387664908)) (node (lf 26941055131661) (lf 8389369941) (lf 3424567) (lf 26941055131661))) (node (node (lf 9740061023700435124228) (lf 9224218816401005428890) (lf 16846266603) (lf 131951059927056)) (node (lf 114908697043081) (lf 972891882010476680) (lf 9224480056519836713138) (lf 131955220676686)) (node (lf 15369347237) (lf 974871) (lf 3227907) (lf 1062946279820984368)) (node (lf 130304007577765) (lf 1585320401457348688) (lf 3457359) (lf 130304007577765))) (node (node (lf 1155085) (lf 4228341791) (lf 1135039063399416036) (lf 92369580261406)) (node (lf 204823) (lf 12249124504285802479628) (lf 991351) (lf 105563719991326)) (node (lf 57727649128485) (lf 6510288921) (lf 3277077) (lf 12617826342)) (node (lf 62126769446929) (lf 133056612319460) (lf 3309923) (lf 62126769446929)))) (node (node (node (lf 4630585349) (lf 12685041813) (lf 7047274535) (lf 3449251)) (node (lf 711647915559436422) (lf 12953575585) (lf 1974385) (lf 102266124582956)) (node (lf 1302559) (lf 7584096337) (lf 17114816747) (lf 7674485122781442850828)) (node (lf 1342104577746755594) (lf 1810635) (lf 3162411) (lf 1342104577746755594))) (node (node (lf 2617319431) (lf 1384601) (lf 136905372803301) (lf 3506559)) (node (lf 10035389090457605750792) (lf 14027382921) (lf 132507192107217) (lf 105565599039546)) (node (lf 123708011454617) (lf 1990867) (lf 1139544861982818492) (lf 104463000387596)) (node (lf 59926403964941) (lf 16980353237) (lf 3408193) (lf 59926403964941))) (node (node (lf 11342651529) (lf 16980091067) (lf 16040943819) (lf 8855193839290336739344)) (node (lf 97317584773257) (lf 647243) (lf 68727597867093) (lf 131955623329876)) (node (lf 15436415143) (lf 2023641) (lf 3178761) (lf 6494019616045590200356)) (node (lf 6936768500368374268044) (lf 8302034753247350751392) (lf 3490135) (lf 6936768500368374268044))) (node (node (lf 9887652990688889487364) (lf 106115691405471) (lf 1135037413930598572) (lf 105563719991326)) (node (lf 1253401) (lf 100948774286038799349235726) (lf 17114783987) (lf 138550008840236)) (node (lf 92919941079177) (lf 16711885013) (lf 3490073) (lf 8707718980185845383210)) (node (lf 132503030833321) (lf 7315693637) (lf 3309929) (lf 132503030833321))))) (node (node (node (node (lf 90119) (lf 864788446778294416) (lf 15906709733) (lf 3342703)) (node (lf 774698310208405636) (lf 1144019871287689374) (lf 13503521126143666995278) (lf 136350046027806)) (node (lf 10268893321) (lf 131405532717199) (lf 1693419988264484952) (lf 138551351017536)) (node (lf 15637749927) (lf 2040025) (lf 3490079) (lf 12617924658))) (node (node (lf 4630683653) (lf 1351829) (lf 16040911015) (lf 3375485)) (node (lf 1187857) (lf 1613893) (lf 62129856716849) (lf 136350985551916)) (node (lf 105014166282395) (lf 14027448465) (lf 14020088513050675347548) (lf 846766899294666764)) (node (lf 102266125508746) (lf 2056347) (lf 3178801) (lf 102266125508746))) (node (node (lf 10134560903) (lf 34638576115739) (lf 9150666052579048063144) (lf 94567664025616)) (node (lf 97316511015049) (lf 14564237449) (lf 132507057856689) (lf 138550948364346)) (node (lf 1008911880453079184) (lf 9003002018649834406084) (lf 140204310388927) (lf 7010555459613533536270)) (node (lf 97318390292645) (lf 1843423) (lf 3547567) (lf 97318390292645))) (node (node (lf 2885804043) (lf 1564735) (lf 7584194605) (lf 1245208)) (node (lf 3422724115) (lf 128656686538890) (lf 139104933028053) (lf 138553498501216)) (node (lf 26940786663461) (lf 1630359) (lf 3178765) (lf 96768029491236)) (node (lf 8707709976289488437388) (lf 876647) (lf 3408225) (lf 8707709976289488437388)))) (node (node (node (lf 1138823) (lf 8855301943827363070096) (lf 16443613413) (lf 3482023)) (node (lf 1171471) (lf 175926223028272) (lf 140203907735759) (lf 102265856147496)) (node (lf 14563877001) (lf 8781650092566125265038) (lf 8523849851) (lf 1540179)) (node (lf 128104984289445) (lf 680011) (lf 3227941) (lf 13960183888))) (node (node (lf 13221568645) (lf 1098981675118133396) (lf 66528037642343) (lf 3473789)) (node (lf 26939175854089) (lf 1630279) (lf 62129454063665) (lf 1687630)) (node (lf 8191210140627843104918) (lf 16175079633) (lf 1711436585663037532) (lf 846770197829599244)) (node (lf 128655344099466) (lf 794717) (lf 3195187) (lf 128655344099466))) (node (node (lf 13356032135) (lf 9224227824150620029098) (lf 7449960491) (lf 113259361976336)) (node (lf 114910844559503) (lf 15638077577) (lf 1085498367650955440) (lf 136352327729216)) (node (lf 1315106069458231300) (lf 778263) (lf 1148553160883421374) (lf 129751902421006)) (node (lf 130303739125925) (lf 1843297) (lf 3391821) (lf 130303739125925))) (node (node (lf 13624270987) (lf 4362592287) (lf 139104396091621) (lf 131951596797976)) (node (lf 14295441557) (lf 7315431437) (lf 16980549845) (lf 138555109113976)) (node (lf 57727649128487) (lf 8120901717) (lf 3293455) (lf 855787294433984550)) (node (lf 62126769446957) (lf 1990885) (lf 3514795) (lf 62126769446957)))) (node (node (node (lf 872488965) (lf 1548467) (lf 15369543845) (lf 3375481)) (node (lf 9961593089371192508422) (lf 175926223028272) (lf 1080995317913796814) (lf 138549740404776)) (node (lf 3959676955) (lf 7583965263) (lf 16980599027) (lf 1062937482117349384)) (node (lf 15637815465) (lf 1007643) (lf 3211559) (lf 16376103028))) (node (node (lf 13221798021) (lf 1581225) (lf 13282196222757368004648) (lf 3383707)) (node (lf 44531361882121) (lf 1630343) (lf 13577312605488510795824) (lf 2031736)) (node (lf 123705863954577) (lf 1080987069898670224) (lf 1139548161054703804) (lf 96766418878476)) (node (lf 59926672416811) (lf 1024093) (lf 3506487) (lf 59926672416811))) (node (node (lf 9740061028098481635332) (lf 9224227823600260169882) (lf 15906726091) (lf 136349106503696)) (node (lf 97317584773261) (lf 1044949476048404616) (lf 2007157) (lf 136353267253326)) (node (lf 1026915284316102788) (lf 103367511432038938879508502) (lf 3252619) (lf 11812470832)) (node (lf 130304812916909) (lf 123709890896033) (lf 3391829) (lf 130304812916909))) (node (node (lf 1140957195) (lf 8523341883) (lf 9298240007368016167084) (lf 94568603549726)) (node (lf 253975) (lf 1695823) (lf 8523800691) (lf 138549069316126)) (node (lf 57727112224777) (lf 8120901657) (lf 3293461) (lf 846773498377797674)) (node (lf 11216124826914660876304) (lf 7315726437) (lf 3178857) (lf 11216124826914660876304)))) (node (node (node (lf 1409392645) (lf 16443220147) (lf 7449927719) (lf 3506553)) (node (lf 927820697673220230) (lf 106115691323553) (lf 62129856946281) (lf 113261241024556)) (node (lf 10551960965571011592206) (lf 6510223377) (lf 17114816699) (lf 81373255860236)) (node (lf 1342130966025822218) (lf 2056413) (lf 3195179) (lf 1342130966025822218))) (node (node (lf 4764803079) (lf 2039977) (lf 16175145189) (lf 3539327)) (node (lf 79724190736521) (lf 15637995657) (lf 132507192107185) (lf 113262180548666)) (node (lf 123708011454609) (lf 1744981) (lf 14093884496544902529118) (lf 114358605185036)) (node (lf 26941055082509) (lf 794719) (lf 3440961) (lf 26941055082509))) (node (node (lf 6198790635083801870468) (lf 12953559213) (lf 16040943787) (lf 116557896908816)) (node (lf 114909770817673) (lf 876619) (lf 66528306045013) (lf 138552693194836)) (node (lf 126455112851590) (lf 1777815) (lf 3211529) (lf 846770199440212004)) (node (lf 8707709976289488486564) (lf 1013431976714764448) (lf 3391835) (lf 8707709976289488486564))) (node (node (lf 95117487743115) (lf 140200686117023) (lf 1135039063399366828) (lf 113260301500446)) (node (lf 1261056275853262868) (lf 100949364644900102929465358) (lf 17114783975) (lf 105565599039546)) (node (lf 128104447402149) (lf 14564368537) (lf 3359007) (lf 104465013653546)) (node (lf 106114751766673) (lf 7315693605) (lf 3342697) (lf 106114751766673))))) (node (node (node (node (lf 1161938600137375748) (lf 1080961228892078224) (lf 16443580645) (lf 3375473)) (node (lf 94567664820362) (lf 139650863194270) (lf 140203907735787) (lf 138549069316126)) (node (lf 10805780617) (lf 131405532684431) (lf 1693419988130267224) (lf 138552290541646)) (node (lf 128104447402121) (lf 1007709) (lf 3522847) (lf 129754318340146))) (node (node (lf 4630814725) (lf 2007205) (lf 16577781927) (lf 3391869)) (node (lf 9346855575561) (lf 1459221260487139332) (lf 62129722695761) (lf 139649520484396)) (node (lf 105014166282391) (lf 132506252353743) (lf 1711436586065756268) (lf 8707601870102859120652)) (node (lf 128655344107691) (lf 9224371956932425629850) (lf 3211569) (lf 128655344107691))) (node (node (lf 11208302727) (lf 67624193450035) (lf 1925227) (lf 1179664)) (node (lf 114908697059465) (lf 15637979273) (lf 132507057660081) (lf 139650460008506)) (node (lf 1008911880453030032) (lf 9003002018649834406036) (lf 1148555360443678942) (lf 96766553096206)) (node (lf 97318390292621) (lf 1827023) (lf 3227973) (lf 97318390292621))) (node (node (lf 9597722763) (lf 4362592315) (lf 8389500973) (lf 102264782405656)) (node (lf 12013707411) (lf 7315529797) (lf 16980582645) (lf 136355548954736)) (node (lf 22542605918217) (lf 2023575) (lf 3195149) (lf 12617809956)) (node (lf 1450033) (lf 1594336947366314084) (lf 3440993) (lf 1450033)))) (node (node (node (lf 1204359) (lf 1466419) (lf 15906676933) (lf 3506545)) (node (lf 43431850270731) (lf 175926223028272) (lf 140203773485263) (lf 113260972589096)) (node (lf 7969714099905612644488) (lf 8781650092016033906830) (lf 8389615675) (lf 1728700)) (node (lf 11342749833) (lf 679963) (lf 3309861) (lf 15570796648))) (node (node (lf 10000375941) (lf 4228276263) (lf 66528037642281) (lf 3506557)) (node (lf 44531361898505) (lf 1468229558850871302) (lf 13577312605488510992464) (lf 1736788)) (node (lf 8191210140077751713934) (lf 15101206673) (lf 139105067180221) (lf 8707628891700623392780)) (node (lf 1417261) (lf 8389402717) (lf 3309875) (lf 1417261))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 7181262891) (lf 116557896908816)) (node (lf 88520417976457) (lf 15638143113) (lf 1085497268139327664) (lf 138551351017536)) (node (lf 1315106069726666756) (lf 974919) (lf 9408965512754617893054) (lf 12617678868)) (node (lf 130303739125901) (lf 12986944728738600517712) (lf 3490125) (lf 130303739125901))) (node (node (lf 11476885643) (lf 8523358271) (lf 132507057823917) (lf 136349643374616)) (node (lf 954846693886673028) (lf 12249124504285802479684) (lf 9298276040563618513108) (lf 139654889193596)) (node (lf 57727112241161) (lf 5973385241) (lf 3457297) (lf 1044938478783889446)) (node (lf 62125695672337) (lf 1925351) (lf 3539297) (lf 62125695672337)))) (node (node (node (lf 1409359877) (lf 1466533) (lf 1892455) (lf 3408249)) (node (lf 113809185431691) (lf 21475369008) (lf 1144046262788374734) (lf 139649252048936)) (node (lf 12550660251) (lf 5436465169) (lf 16980598971) (lf 12617580552)) (node (lf 128104984289417) (lf 104576584825608356753915930) (lf 3227943) (lf 129755123646526))) (node (node (lf 1105927) (lf 1581209) (lf 136905372803303) (lf 3408255)) (node (lf 44533509398541) (lf 13356277897) (lf 13577312604388730732592) (lf 2064508)) (node (lf 123708011454623) (lf 696403) (lf 1139548161054572732) (lf 97865930522636)) (node (lf 24741897609229) (lf 15101305045) (lf 3350935) (lf 24741897609229))) (node (node (lf 11342520453) (lf 12953559227) (lf 15906726059) (lf 138548129792016)) (node (lf 114909770817677) (lf 1044953874766020744) (lf 68727597867123) (lf 138552290541646)) (node (lf 1324114368224616454) (lf 1777875) (lf 3260675) (lf 1540256)) (node (lf 130304007577741) (lf 123709622460577) (lf 3490133) (lf 130304007577741))) (node (node (lf 1140957189) (lf 69823216705567) (lf 1080994218402152620) (lf 1294366)) (node (lf 10671562903) (lf 61028331806735) (lf 1040503) (lf 94569274638376)) (node (lf 57727649128457) (lf 15101272277) (lf 3375385) (lf 8707655929791062081578)) (node (lf 11216124835161333661712) (lf 7047258181) (lf 3211625) (lf 11216124835161333661712)))) (node (node (node (lf 2483134469) (lf 1548453) (lf 16040927463) (lf 3539321)) (node (lf 927828394321764490) (lf 12953559201) (lf 62129856946225) (lf 116559775957036)) (node (lf 10551960982613777399830) (lf 7583965201) (lf 16846315707) (lf 10738565132)) (node (lf 10994736881380184383498) (lf 1810587) (lf 3244331) (lf 10994736881380184383498))) (node (node (lf 2617368583) (lf 2039961) (lf 16712081641) (lf 83572547584016)) (node (lf 88520417992845) (lf 15638077637) (lf 132507192074449) (lf 116560715481146)) (node (lf 864779649745617040) (lf 64327135043605) (lf 14093884496544902398014) (lf 129751768203276)) (node (lf 59926672416805) (lf 778319) (lf 3473729) (lf 59926672416805))) (node (node (lf 1138699) (lf 16980123837) (lf 15772246187) (lf 138548129792016)) (node (lf 114910844559497) (lf 614411) (lf 13724936101522781798484) (lf 139652204838996)) (node (lf 126455112851590) (lf 2023635) (lf 3227913) (lf 8707628904894762926116)) (node (lf 8707655931444491223180) (lf 1013431976714698912) (lf 3490139) (lf 8707655931444491223180))) (node (node (lf 95117487743109) (lf 140200551866527) (lf 1957999) (lf 116558836432926)) (node (lf 1261056275853262856) (lf 100949364644900102929432590) (lf 2039929) (lf 131953878499386)) (node (lf 11879653543) (lf 1843417) (lf 3408159) (lf 12617908272)) (node (lf 132504104607917) (lf 7852564549) (lf 3162479) (lf 132504104607917))))) (node (node (node (node (lf 1106053) (lf 1080969475564863632) (lf 15638241477) (lf 3408241)) (node (lf 94567463469188) (lf 139650796044446) (lf 132507192090831) (lf 139648580960286)) (node (lf 119307817394313) (lf 8781650092566125297862) (lf 16712130793) (lf 139654083887216)) (node (lf 11879653541) (lf 761883) (lf 3178789) (lf 12752224318))) (node (node (lf 9463472261) (lf 12684927125) (lf 15503777959) (lf 3416479)) (node (lf 26939175854093) (lf 15369674949) (lf 62129722695729) (lf 1523770)) (node (lf 105014166282383) (lf 123709085573265) (lf 1711436586065756252) (lf 90169349013516)) (node (lf 128654404575370) (lf 1810525) (lf 3244337) (lf 128654404575370))) (node (node (lf 11208351879) (lf 103916399583387) (lf 7449976939) (lf 102264245534736)) (node (lf 97317584773263) (lf 15638143185) (lf 1085498367919587504) (lf 113262583201856)) (node (lf 1315075283132653572) (lf 974937) (lf 1148555360443547838) (lf 12617629710)) (node (lf 130304007577771) (lf 2089183) (lf 3342661) (lf 130304007577771))) (node (node (lf 11476770955) (lf 35738356244511) (lf 139104396091627) (lf 113259898847256)) (node (lf 1243006692703223812) (lf 5436383245) (lf 139104664461525) (lf 138554572243056)) (node (lf 57727112241189) (lf 9076798002143725928598) (lf 3244301) (lf 129753378816036)) (node (lf 35737416605737) (lf 1892581) (lf 3473761) (lf 35737416605737)))) (node (node (node (lf 1204363) (lf 1378164162030886930) (lf 15906676901) (lf 3309941)) (node (lf 43432789811215) (lf 21475369022) (lf 140203773452495) (lf 123156577386536)) (node (lf 2080595987) (lf 1712209) (lf 8523833403) (lf 1827004)) (node (lf 128104447385737) (lf 1007691) (lf 3326245) (lf 15839232108))) (node (node (lf 11074117765) (lf 1396180759832051734) (lf 13282196226605860044900) (lf 3539325)) (node (lf 44533509398543) (lf 1695943) (lf 13577312605488510992432) (lf 1835104)) (node (lf 88521357598865) (lf 16174948497) (lf 139104664527037) (lf 846773496364531724)) (node (lf 26941055131685) (lf 761941) (lf 3359031) (lf 26941055131685))) (node (node (lf 22541666230281) (lf 9224227824150619963546) (lf 16040960235) (lf 123154966773776)) (node (lf 97316510998665) (lf 1044953874766020804) (lf 7852679219) (lf 139650862661696)) (node (lf 15369314469) (lf 581655) (lf 3162371) (lf 11409817642)) (node (lf 97318390243469) (lf 1585320401457348696) (lf 3359055) (lf 97318390243469))) (node (node (lf 13624500363) (lf 69823350956063) (lf 139104127590573) (lf 138548666662936)) (node (lf 2080579607) (lf 12249052440094292082700) (lf 8523817079) (lf 102265185058846)) (node (lf 26940786647049) (lf 8120967257) (lf 3227925) (lf 1062952877293404198)) (node (lf 62125695639569) (lf 1990891) (lf 3228003) (lf 62125695639569)))) (node (node (node (lf 2483101701) (lf 2007219) (lf 7449944167) (lf 3424633)) (node (lf 113810124955787) (lf 106115691421857) (lf 1144046262788341966) (lf 1409068)) (node (lf 12550627467) (lf 62127843434513) (lf 17114816755) (lf 7010402336126691033100)) (node (lf 8560081976655523119240) (lf 1810643) (lf 3326247) (lf 8560081976655523119240))) (node (node (lf 1006706695) (lf 2040001) (lf 16175145191) (lf 3473791)) (node (lf 44533509398537) (lf 15638077639) (lf 132507192107241) (lf 2080894)) (node (lf 123705863905425) (lf 1745107) (lf 1139548160517701820) (lf 12617613324)) (node (lf 59926403964965) (lf 16980386013) (lf 3375425) (lf 59926403964965))) (node (node (lf 11342585993) (lf 12685107373) (lf 16846282987) (lf 139647641436176)) (node (lf 114910844559501) (lf 1044953874766004360) (lf 66528306159701) (lf 139651802185806)) (node (lf 11275657350) (lf 1777863) (lf 3318163) (lf 15839002732)) (node (lf 130303739076749) (lf 1013431976714764496) (lf 3359063) (lf 130303739076749))) (node (node (lf 3020038157) (lf 8523341855) (lf 1135039063399415980) (lf 102265185058846)) (node (lf 10671546503) (lf 100949364644900102929465414) (lf 17114800375) (lf 105564659515436)) (node (lf 97318121824421) (lf 1777877) (lf 3424537) (lf 12617859114)) (node (lf 106114751766697) (lf 7047258149) (lf 3228009) (lf 106114751766697)))) (node (node (node (lf 4630618117) (lf 1548437) (lf 15638257863) (lf 3187075)) (node (lf 927828394321764486) (lf 106115557105825) (lf 62129856913489) (lf 123156845821996)) (node (lf 10551960982613777399822) (lf 15101206735) (lf 16846250171) (lf 6272631652368769122316)) (node (lf 1342130966965346314) (lf 2056403) (lf 3309867) (lf 1342130966965346314))) (node (node (lf 4764852231) (lf 1531963) (lf 16175145129) (lf 86871082516496)) (node (lf 97316511015053) (lf 14027366537) (lf 132507191877809) (lf 131953878499386)) (node (lf 1008894837821472912) (lf 102762974726248130400632900) (lf 14093884496544365527102) (lf 134149814779916)) (node (lf 59926672416781) (lf 1040479) (lf 3506497) (lf 59926672416781))) (node (node (lf 1006739467) (lf 16980091053) (lf 1941613) (lf 92369177608216)) (node (lf 114910844690577) (lf 15772278987) (lf 139104664576213) (lf 131956428636256)) (node (lf 15436406918) (lf 1728663) (lf 3293449) (lf 846773497975144484)) (node (lf 8707709976289488486540) (lf 1013431976446263456) (lf 3318163) (lf 8707709976289488486540))) (node (node (lf 774698310208405636) (lf 105565935583390) (lf 69826572574799) (lf 123155906297886)) (node (lf 88520954929289) (lf 100949364644899552838074382) (lf 1693419988264583272) (lf 136351925076026)) (node (lf 97318121824393) (lf 16711950553) (lf 3440927) (lf 104465416306736)) (node (lf 132503030833297) (lf 7852564517) (lf 3244399) (lf 132503030833297))))))
set_option maxRecDepth 524288 in
private def p13844 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x189c3e6879888af143c181c4ef077d0b8e22b830305c5189e07880fc8c4313bc3cf461f85460cfa30cc065010d185e1bf83de8c230dfc1eb460b8fee0f3a301c4ef0a160efa300c461096517f61c882f88bf7108c0af45f18a2215222f5c5110a890bde16c82f68af70ed41eb43bb877615ea2efc113103d0c2e1e2830a8bbb10043e9453d82da1eba08fc3c1023d0be61de82f886830cd41a0433f866a0cfa1e8c3bb07a10efe1df853c82370f0408d41218782048229fc3bf0a7d14ee1df853a8a830efc2a042ff877a0bfa17ec3bd05f90bde1de82f685f70ef417d43958bd60e521a9c5eb06a5154630885508abb18442ae45898c4216222b6c60b0ad9176e30c86168aab189c2aa45cb8c4e172a2dac5b50c0517662da85fa8b8f16d42e342ad8bbe0ab22b5c5df0ad5157e2ef855e8ae318042b8454f8c3e153a2e4c61f0bf90f962f883e4872b17741ca45558bb60e521a9c5d906a50ab62e482ac800b155400245518aa20012420c4ef0497143c089824a907f03cc08ec3c102390f361dd83cc8f3313c43ce449787821e621a1c3b906850f1e1e3849687bb0f0c1ee43db87860f6a1ebc3c307ad0c261e2830887bf0f0c1ef4307878a0c1a186c3c5061915361e3854c8a8b0f1c2a24549878e1522094c3c9025104ae1e4812a8a8f0f1c2a3454b878e152a408c51110210ce627c8338825b0f24096483d804e016a1a1c33709ce0d0a233c467100920ee1e282af06cd20e602682a305a120de31685cd8bd6173220fc2d305a2101420f8442906b03d419443cf87760f3a419c4f10a0120c63128526903f03bc40f482f878203bc08e45778aee18642dd828e905b0edc2e1481b877e143c40d47df87861f7a415c50f077e09cc27a853c86f713c428140eb86f603aa414c3310279160e1db882889c70f042c1437986f2138a075c4eb01d518ce02780fc8bab17ac2ea45cf8c66173a414c51504b2139429a4827876e20961e1813107020f6a271c33709c5208e2e082948c13182c3044343854e0d0a408c3c709ee151a271c4e3102103ae19b83b901d5207e28684ef049520361e0880c8c4b207c31247d984ce03bc14787d90fcd20863f485b8849709d41df824a902f205c28047f1877e1fc23cfc3bb075a142c3cf481f8c4e1852125c24b0239204e1e38812903b0e6c1ce824c903713bc13487f08b07160c08e481986020272318c6310521205e2e986148b5f18cc2d745d78c66175c1a9480589f213ec1f847db84d61f6c40245c387860cac1be83d68b83170c2e048158c6e174630585d0902714442a3460f89d6183a3cfc53d0fee0f3a1a2c265051d0ca61e4827d0f3d03ae075834486170ca4185481187720d123e0c3370f8116162e185848b6318642d8480f8c3215da406c7db02391fbe31386250a5117a628587d68af716dc2df86330bd615ec2f4811d070e0f3a3ebc26d0fde1fca318c7d70c61202e2db828c90130f1c13d812b0746151a3fcc3010925145e28c851707e11346007808686730ce428b84d08b07160c3fc8290900f0cdc1a2480581e61f9a401c337068520062f585e88fff113c25b87c8887303bc3f34435887210d2244c50d0a4d1216242848907e11ff63cd87fb851e17a43fcc5eb0b7d1fde2f087f58c6618c23f9c3bf09ea09b429e47f18a7a1fbe31886330fdb16dc14747e387861f8a3f5c2af05a91fa631386248fcf0f04133811302391f561df850b0faa14f43f2c6250c4e18d23f1c37f0fbd1e9e3d38624886b13dc1e3843507e2146424285448fc317ac2c147df876e0f6a3eec5e90bd6186a3edc28f0fb315ec3ebc6330b6d1f5628585268fa700940a447d186e603f22c8c06708f5109e02885910c3e1562212c427084a0d9a3e7c42700951f3630d85798bd615e203fc06700fd1f2e20184428f93100c23a47c7817e01fa297c52f081611e2036c06d074902262058534810b021400480888303130c20184210302110a3e2c44b0f851ea621081810f790d5e1ab83590f51124620e84908f87018c0cd47c1876a0d123dfc069034d183e1dc85348bef16642c34011856600420aec05f014e01e2025c04b02b915be30885f68acb18842b245578b3a154c3d9454f8a9e001229cc56f0c22159a26ec4dd01d2155c30745338a660e6c29c47bd808e056a2cac61f0b21154e2a9859488a7114422983a48f7701840d881988b27164c2cdc6210b351ee622a81a68ae716642b145578aae15ca2ccc61f0b3116ae2c986210b5515a62ef85688b8b18442e247b78066104c0a9458b8c22162a3dac45d00de06a22f7c5530bde0f9223dc45b034d11de23b83e908f51ece01e81548f6318cc2bd409f881a14c204ec09d0016027a3d7c0390f5b10640aa47ab8c2e18642dd47a987860f542a283a1060d0f661e1837d065a0f623d2c3c306fe0f6a28fc3c50f49147603381c500fd116622d849285af094428f851d07e10b4e16b835705a5115e22c84570749174e31385d28f4f189c2f142ef85b20bba3d1c37d07860c7c3d1839907ad0d2e1a8834b0a791e96157830a8f470abc1e1831f0611125e28d8548892b125c1f68494849714f42c185eb0c71091e123806d0351092612583a304911e8620b844b090511a6234846f07e11e7e08a812a8f3b0dcc280479984d61e623cdc3bb06d20ea41e7479981e604723cbc02d0101) (ReplayFast.packedGroup 6 0xa4a44fc4610a4920be1378303072620ba44ec2690c62225244dc5cd0c19148e31285229133118c25944e78362139a282c2d505a2101c15444ff866a0ebc2aa434789fe0d1c282489784d2225a3eac4ef04de1f52146c1eb0519225e27783af09b21f523b3c7670d311d6e1d9875a8f3f0dcc3cf47cd86e61f32447c455111d10460b7841086f70dcc1bd462786e6189a3f9c50b0fe520f60bf883c883f107420f409780ce025a0d1c06903451de61c0877884f704d413d4611876e18421a1c37706852256287826906050e9628a82590c1d0b8e30484b480d70e9403582e291270454094463989ca14ca189c3130c7122461ba83b510050efe0c4815287470e8c29b411d84ea0efc1a8811c8813062c204488f838e11d204ac09505c20c22300c20508e211442a2452b863a1802292c525070a14aa446c031110f103415440a1800e002405047b980ce1ee226ec4cf09b920f6067883c83fb00bc0fe4409881200bc0a947f9818e02720c7c409031e00a40a94185830a1fe243fc55f0b1909de0d8827690e7161c2cc87c490cb11240cd442388460562430c47f0d55093610a824c90b7011c0ab481d85ea1e82409c04502b51fe6022842102b513d627a88608f9715a403c44fb807213ea3d6c17f0edf0114211815a8edb16940f9476b8896066a3b4c4a10dff105c21845f7807a13ee20d815489f300f43d644e986d22192247c0510aba169a237c5d90b2d119e21187bc88b700740a344438bee066a1edc38107b510460d78405802e0522150c455038e1efa124c417049109de030822a84930fdc43f822c8483113c21184b90ff108b600e81488457112c0f9859b03350836030819a8177009c05d8886840b113c23841fb8806102c28441ab808e15320d3c455081e072c23a4097839200bc043400f881a1044299400d8a22097400683e90a92204c27c84fb035608cc0fd82a106c20d9427485350a660e641ce83b708d2119c24982350d2e025c0078591027f1df43b281bb0e6d025e09f822b025a025c0d341fb844a14cc22782408357097440984fb09f200340d5846910e506ae0d5800d0a22152440984fb07d2081412e8493080a13a4299840d03f506ae00681ab040b144412e8549097621ca0fdc36106b20c8c16741ab8466081208bc0df0ea90036006825d102614442a48805089e14cc10b8782801b204c1198443001a09742888549041a06ac22d844f022d0036106825d049220442888549102613ec22d8233083e003411684670d1607ec37f422b810a081413b41fb8dfa10b43b6400f854209dc06a885a801b14442a4845b089e204c402823f0a22152422d844f045a097430781ab041a204c27d84e9081e08ac1198235001a056c0fd81a90012003c076400d800e0034076445b835609742888537102615241168533041a2074274888f09f208cc22181fb0d2e1dbc24284630d7d07ee0fd8768888713ec0ac422d845a223220fc4b70f95045e08b888a8483103c40241fd881e054a0d5c25d102613e427d8511035611a429b41fb84821daa0d5c25d102613ec27c81ab08d2089429941ab8a22152440981ab089e11bc40241ab84ba0edc40984f906b214442a488110a6613a40d58805090a123c22d81db03c207dc0fd802700620ccc20f41ab84ba083440e85110a9207f40ed81e308b6019c0d541fd83ee07f40fd8442911f116c4024443902613ec408825d088614cc27483b905520edc27c836106b214442a4848f06660b3a446c25d0f0d1de609c87de88871014221476780ee191a273c1bf0ef1027e1dc84e7013e200a3b1c7630e4e06fc3b342478f6a116c12383a49117116c0d2485d88462172444c031110f0194040454d82be13ec211854c822f09241268117034d03ee1b980fa910b0dd41da83da8c730b6423f82f10c7214ea441c29d07b522061cd839d049d0f961bb82d48717069c22d845509910b6e032809a80770e2c16c82db0bae0f9401d82ac90ff10c443ec5d90b1d21ee28086250a5521a62188051109b157c2fc481786020cca404c2d905f509ee13d83db06b20d6c404427b873a0e6c13d884d04f6151a395c4d90e551dce1be832d07bd1d7e19384928eb7118428685288e5f0df419583de8e57205c19f4395872a18b2391c4650a5109de13b872b0e461dca395c1af03761caa391c1b50e5d09de3af875b03621c8a139c27304ee1bba15bc2c7056e0d9a202c40510d11f760d785dc879b14043ee83cc8333018c0cc4879864a0f723dcc1cd0f710d061b584d907620d0243bc37d07b5166e2cd85a490eb0abc19082d4877709ac07983bb051d21ce274853290e31364280486f8fd215f2436c7e90a4d21ae07880fa90d3100c299486787320f5a41ec045107921961d483cc907f1ec441f445d86ca04b2037c45d00de069a431c57901f9213e089884e8b8f171c2c7448f891e12341f8486181e6092a31cc5cd0c710d4e1a9861a90bf20041e7446b855e0c1a233c46b08cd2176023815e90b702f418448598a22215e27b854490ab104c15448538406133241fc271022620fa428c44f08e90d0640b8340909f09d4417484d86ca04aa422c50b09de2112425c27d1093146c2a348478ba21602422c47f0a75210e1c7853a8af70dd42bd481f8ba20bea3fbc50b09de14ea3e6c6270f9a0dea3e9c11502591ebe034847a8f3f)) (q (ReplayFast.packedGroup 6 0x11fc17b41218a1a0ef416c81208c2b1ddc3be81b30f1d0446077811089130f0426c84890c290e8e1ce83a28adb0edc1eb453f86fe1422275c2230f2e0762268c25d0d690e56103873286d720d41304121872a1d6a08fc47f0242023c08f431386d613642b642f78c6214fa016c02d09a203b2053c84505b211fc18982f70c6e029c40f42f9889e0be442842fb89d60bea319c0f10c651ece190846a8e9f2214414857a88e7100c25b84728c9b113c25d8474833f018c17a864d033d11be20c846e8e3b10640b6846f886211bc3d9454f80c600dc2a741038b92120a02dc0cf0109010e021810300b518ee03287c68c6b130c3e443bf80520efa2e8c0770cb5161603b86528b03160438e875303621d3a2c0c1ad0109008e19e802309bb038c26e410f826e043a090c5850c7616042e8808f08fe04822bec37d063e219c235434b8c6a15f4287834b0fcd171e20082a50b8e17723e0c047013506a613781a88f6b09bc08e880a8c4b0b6431247b189ee21223d3c4f710951e7e1c182d4892f13dc24b87a482ab106c22581548963118425847598b2a16643d983e30f851bc620184708353142c318830280db1ed422a806d03511bbe13582650ddd06e60dc87588a771bec13886f08a570edc43b4487890e11aa1adc13106b5042609387f8820304240808366869b03d4098889285ef11fc18b850b0a5618142e787f505ee0d3429d462186de18823ccc57905211d061d683710e5715e41a2460b86de182c44a472389de1fc22abc5570f851c1621087bc8cbb11243e1435b87020f7a024c35b00910f46224819c80931f3c0ad804906cd0026005800900b5006600c83d100a11936049856b0b3d052e1fb814a8b2f165c2d0815582aa000c0cd42d1911202ec168461d82661dca2a6c32d06fa0f5a2a0c13707b5117616f830c87a321fc2ee412d84fa045442483c706ca1ebc0964391806e004c0528050869f0fcc20c84a5086106ae2008589029501ae035845c81ef15340d580f702590bfe0b8822c85fb0eac18d83d085f70ee4288853082430bf417d834d1085047e090811f069e0d441c8839305fe20542a0461b8a361512309c26d0c621fca1c4c4550f7d00ee1c4803a823b044c3fa87b10a1e0472294c50b0a5117f62e787b1011e048408f834f0bf902561918094886f10ec21b83f0852709ac14945e18f4e14a22ebc1ed113116ce21f87b6890b0ce424245af86ee201a087c10f0d5116ae2da85968af3217c2df44e384ce09bc36243d98d4e1f64331410f89c60f6408744e387761aba1ecc3b707b113560b484fa892f0e6c2a344898a1a0ec44364231881a102c401410f821e1aa2117c36b09b220ca079c11304d603cc271420f8e0a023c32e410f800a1ad201ec3b109b21222002c0050fb60dbc2e985ed0b8217942ed85e10b5e1ec4278826b01e608bc30d84970462140c149812109aa043c01e841902d6083c2d58154800b0014357414d87ee05321e0c36b10e10d061c0857881f707c4148400581f603e42d984d907620dac19a83c109e209ac07988330e560d0430980230f62175c24b8005024116ce44286ac896b229425a452384d603cc1d984610fdd0d4e1d884d90fa903f604e874081f71cbc33187d906e60ecc44280fd08c21dcc27880fb0c9a13641a9879881fb03bc1d983c10db21364278879f0ca20df419680fc8917095c350435386a6148a08dc11b09160c941cc839b060e0d842a2452786de174a1c3c50d108e149a117c4f101e608bc2d988010fc20e1a30dc8330c26186c3d88801070f125c1c383ce8ba70eb41e743cd86de0f322d6c8230c3915fe1d98529071e0bb22bcc33107bd15d623086de87770dbc1dd4571839201fa2b6c4f110f515561d9872289a70df418f83d6899f2084147438d83e20a52177c31505dd0d4e1c986130f62125a17cc3e709250ab61ba87c085570df4157831f05a103ee3cf80ef06e60f04278826b01f60be4451857f046208bc24b8121007a133c1c6810f011e02ac10787d10f9a16b42ba8419055a175a07ec33506e603f428082ab06a50d5e03b873c867f103420182ce81fb0dcc28086150c36174c2bc833f107203f21a4c5650ab50be607784f104d603ec2dd8292817315b405c42a3863a01dc23182f08237122c192887906ae0f5a088c3c105b2023c18a82f902360d242aa857c81cf0a8c2698890807f06bc3b24005807e043c08880050ae2039a406c0f3101913fe16c84fe8b630ecc45340fb8bb6203c2d8837b0f3203ec3e8822f0462133c07188b4916f14f401c8426916b083c2d5853c9167079c14a48b189b2149a3f7c28f101a16e41c987ee915f10940ad43ed87ce0fb204cc041013121560198854915b12e42a2415982ae056402484249157118c0f680770e6118ae2318756809f013c21687cc85c70b8c31543ed87da11c2276c04100b50fbe0eb847687d30fa41f784ec87d722ac1f583ef08e1148e29185009157102c27648a985321d52125c4ef0495229e286872288af09d422b462588ca01dc1784095855e0252292c4650a490d1e3128346914b18242de424b81de092a423c821052120be003800901310be616c808f0236211c17c47ed84de1fb43d887f5105d22860f482948f3f09ac077879f0f32184c30e87b10b822282451c0ef0b6616bc2bc87e10b6e1f44450c1210156) (q (ReplayFast.packedGroup 6 0x1d943c687710072005c029814881df16643dd408d85421d1a025c36306c2012c3b8400d801a023435780ef024d0f7e19582718f1602bc32241278eaa04d41388127092a1e1a138c64506561e8c3c583150d55023600686af011a03be0998754811b1ac43aa813504e21d5409a820704120f7c07a8135092a1e1c04681270e8d023624a878703ca1aa414885b90fd205840d686a70c8a1aac3ad808d0d6a0edc2888537032205f407781c70e2a1dc427d8776892b1aa413286a687bf0c7c3c5831d0c890a1e35482738d4e09a435b42718efa08ce35481f10c8904a61be83de81eb12543c888610d6d02de07a8128816b05840c98191030e05f43c687150eca1dc41fb840510fa0e7a006c00d016a19d435786e3068202dc11941fb8f6a1b5a05bc11b011d02d60fd82710ce902be05a80af016e17da047c08f0ce907ee00686af0cea046c318808f813a1d1c027c645011e1aaa006c04f03f600342da80fb876e14b2077c26301f6229422f81f10efa12cc08081d50e8e02a439b400d846e00340fd86750cc61adc07786a710821aca138c2870f0e09cc13886c485071eb43b8400d809e22a4006423385061e1c27186a883f708cc0fd43d58c92023c36342998d3e193c042825380ee1cda119c04f0ef21aba027c1fb009e094c3574231822604820fdc27f0a761e1a08ec6cb09b21ab2027c755009e1bcc08e867f02761a04342863f08c20c743c7878b07da07ec1ea83d30d0608c4102851705321522118c40b04621e4c26c867c809f1bcc08e87550d5e1ad435883b302761c2c027863d0cca0c74089878b02420f4c2698666809f11843c781fb0e0e191c360804f04661a2a383c75b107e188a37ec4770b5e1e3a1a3c4d9068d1bce33a86e387b21aa221cc6c10eb621bc21c41fb89ee0dfc0fd4529876614a2318c13b0ea9047631886e30d7e1a04373811d0dd11b8e35a86630cea1a9c35b884f10de1d6a2fbc7470bee1cda318c6310d7e1a0427a86e88c63118435a45af88da1a8423286e688db118c34b411d8766047423645758aea1b8a2b9c477035a069c2078777040a01843c880790ae61daa113c229044e16ba300c3b506ea220a2ebc46308ca1c222e3c4650e79094e09c875482870a240a1412d842604b412945ad864a18da280c5ad0a0104a6094882489d70a3c3d5879c8837106c24140cb8196171a1afc49f103901261af8048869f05b41a742538a36094a0a4c01702910bfe1fb82fe85bf0c8416f434b843e13aa189c3b1062509d613a834a855b043c37941af85ea06ba10dc6fd10361c1a10cc21904360ab20eec21f04420ab2073c0e7113d05460a881dc8ba705a43b845a18eb620841a2404b86ce1094025457984121d4a05cc0b90b790d9620682d286530ca40a280c7109609f41b287d284a709f408a8252820b04143aa4129873a04a22bbc57710d512be23084ae825720941ce812a8a5b168443b44ef8bae226c151446d8c4614a217ec80105f9115e3f28456814f13bc18e84610a160ecc053443b88da10ec26643df863e0f7a1e4c4f703f707ec30043c7861a0e641d085348287050c3aa424d8f7200fa0cbc197043a0932136c26d06e20a3c3eb83850af10ca6318832880d7146c08a83c904fa212c03583c68a272294257450986e21fec2e9438187fa20dc2aa410d870204c407a810c82e71c543b281730f1913fe1f282d28017001c005808689bf00e420c886886131df40dcc1b90eed00fe3bb803f0ef901be3d7806f06110fc61f883b98772144c26f8534833f112c0cf43bd877a13fa0dcc1b10e6d042608481b88923113c25b84908373142429681c1037114b639081b70e5101b6296806c837707943b181bd03761cf232cc757053e1e022f5c5eb0fbd124e18d83190cb10c8e19184928e4b04cc3f1450982121d843ba81b50e61140e1d8850b09de136441883c086bb16b4281406b86ba01aa04dc06901350e0e1c182210a1105261fb817302911c7e01c816500a1166e0b6859a8ddf01840b281b509f5166e00988b685b702fc16d453d82f6119a213c0390a7a005421341b3836602ac29f859b03e517de05d87148b6b05043aa412b81ea04c409545a18a9a04f2171c46105c61d6a27cc16b09f10f8e1f1819a8a8705e4409448188961dac25084170b4216d424043c58056221a1cfc3f702ce10642184305897a205a142c4bb089e124a11cc037015601420d7c41b0bee16ac2414109821206ec0df81b10eb904260848725035e1cb2084c1b3037a1c7a080c101024e0a6c08480c7028604f4192823882030a1409380c702120f1414d813d02860e7c1c083d707320e6c1838545060a0402183c3610a860c1a11cc23904110a16093829b0509014e43f8052873f0e7c1ae83970536031c093813d02860e042a2881907ad164e1db820489f7112c27d8593033503b600980b300a1039607280ec83a7074c103462580ca030418087c08b8f12fc40b404986ca012229dc6ef0a7506ae01081aa87fb0ecc312402387fa008a012c0250b8d0bfe0dd82fe8a7f06cc32e448789ee14fa239c44f08e50b7e16f84868813073c20441fd83ae07f22ebc31d0bad0f961f2888c8f870fec2024625862a18923cbc2eb0f110d0609b83408c6f0edc1ee856d070204f22f5c3590bd518c61b2884a862f04ec3b9411f862e047a17bc50f04d2) (ReplayFast.packedGroup 6 0x103407280db01661e2c02482bd07ee1e32072c7650e2a06b40da864d0eee1e4422a82a1111e18d43a384990f1a05cc1fb84170722213421840db8e6e00443b2801300f2159c2b1858b0aba16640a4878d01b61d1c3d4871f0ee1036e261888f0eee1d9439b83910f8a05840b2879108461dc2062c71500261d940e080c50efa02c40b787c30b1a15a406cc55f00f2000c02840c58eca070438a8013000e0f2c174878b057a1e340b981490b1a15a40be874701961e4424d824880d71ddc03083ab00d61d1c06280bd0f22128422584170ed612042ce856f0b8a17bc21782a509e6135c1e6406b80c2007c0ae85670ac6154c2cc84f90ed61dc4035879081a701f439b40cd881e07441df40c785fe05c42c6858f0ad217640ae87690e8e1e4406280bd8972205a020c041017a05840b381570ee102f622584430bb9028606587ad0e8e1dc40b387590b0e1772046c1750ade15743b4805104721e4401c874704821dc200cc7370efa02c400f8765027e05bc2ee80190b1a000c3e5407d85ce1e2a024c011000e0f2c024878d0292161c2c685990ad205f43a380cb05421e443b5877680931314008800707961c343878403111e1ddc03e80790ace162c202816102ca1dc40c084210092141c15b407d81460294199874706021ea40ca407b8ed61e42039c0db0ea901ae0bc876e80bf000c076402d82ea02c413b877708aa0fd43b485f50bf216242af82ff07221d943a381cb0f7d0046030805f011a1dda006c747017a1d52005c0d90ea9001e35780070146003411f806b09320cc41a0857b0f161dcc03980d3019a02f43be87150e8e00dc008800b005a1d3403d8777033e1e442fd877102d2109c0d9878d096e1e3a03dc0070ee601cc066871500d60cc42bd8341002200b43a68015017a1d1c069877d00ce025c0438765006205bc07287888023001c3b9807300d60334069800d0a9a0e741be83310f1615ec21d807d00f60aa4282878905620044077821105ad01ce003806b06621e2c2bd873700961cdc003806b0662028c006823f0e2a004c05080c70efa03840808777037201ca080c0690715031e003877300d60cc43c5857b0402031c3a387a305d20b9c3c787890976130c42a879102e60bd434640a18e6e001c2a683990c3a01ac198878b0af607fc21d80e1014203e6173878881430df442a82a903c6028408d87b3092221d2077c1cd05ca1e3a072c1ab0ab608e2035c00700d615343b9832d076a03343c5804b0e6d02b6066875480d701ac3be80070146003411f871506fa15343b9832d0ada0e6c1ce83b5026e1e2c37e81ad015a02f403e87470f46141401b82b1056603bc3bb82510332067c072859d0f221d342ae85fb002a174c11c40ef839a11643c7879109520bd436840ad8f161c5400380a3001a1cdc00982e90f1e02b42b981a103b102b623886f106c9023e23a8455007d01d606a875480e7018403c80ef0ac501ae003806b01b21dca035c0070146003411f87150a9a1dcc19683b7018e034c3c586fd0e8e1e8c39b803705d21e3c0e383ed0eee0a140cf8790800f001c357404b82be0b9c3c783c50f11001e003877d07be1914003877d015e1e2c3aa83d300d5001e006800700960a6403981910b860e741cd83990e5e080c09c8135053600240478127049d01ce02580850e6e0a64003871506561e2c059864480971abc00381f9035a1264386870f00e60df42e1832b076a01d425d84c303aa07441e287910f1a0b3c39b87650492059c0254075800e0cac3c5807303f21e3c0bf81c505d21cda039c00703f2003438a85c30e5e0cac3c580730e6e0ba4059878f0c82130c0e8817280e71c540e2888102021d1c056864480a707e43444007801a08fc00386df0c9e0a6418e81ad0f16014c34780f905961e340a281c703aa07443bb87370eca01cc03a81670ee21eb43c8844b033a05362ce858b0299051636f868f085a1b843c786390ae903e634786df063a1e2c38a80f903aa074439b876502e602940b287470f521dc207cc68f001a1e3c2ba85150a660e8c07c821704a103e60e181c502e61cdc07ac2bd0f2d014e003829903ee06b43aa814501f2014a003c00d000e1bf404283b70a2a14d439b86970a6e102c4478777036a08943b2400781ea071c0038193001906563c886ef0ee103d6003800d01ea064e035888104120a6c13c8129011d05fe006817f0176009c3d1808100120d34047417f8f1e1cdc0f082eb0f12215415f857a81eb1e3c00381c504121cdc174878b063e023c13d80f482bf0bac3c482bf00ab0ba43c54007835a003411f81610326071c0ea81d10eee1cdc3b2806100d60e6c1ce83b7076a09441f680550e2a05fc443840d000e164c3c886ef02be1dc20bfc7890556177414285870f221664225819c80ab058402c819502fe01541e280e50f1a1dc43c4874d07ee10642ee8025067a163c3c985d907d613f42194193801a08fc0c9818703121c543bb878f02c206b43b281e10f86161c2cc83d100ba018c0408747000e00c415582da80d70034269808f00d603d607a86b083271e3c0d681c50e6e0d8c174819286c70034269808f00d603d405a41938f160f4c3aa41898f1e1ddc2248161035a06540c4817f0f1a07843b880bb0832155c3a3417d80be029403c412788f61eca029c1610322061c0c9817d0e2a)))) (q (q (ReplayFast.packedGroup 6 0xc051800d0f16006439b813f00be163422d40198e2a000c3be8001049a006201ac3110d1900663b2816f002e051c2c6855f01050036051877d0eca05bc00b8001001a1cdc09f80190f120af43c683f705fe02342c6856701b100363be876502de005c06087470472156c2b085890bb200343c683f702921da40d68179007d00363be876502de0af40b58789035a1772004c5a903e5000e38a877d0eca05bc00080070796000c39b813f0162190400c878900121e2c02f83190b1a194417f843f0f19002615e800880071d943be87150002001c04281ad001a1e2c05783110632192c32882af000613fa006c7650efa0f2c04780098f1a042c0a4400180021e3c39b8055001a002408b803500021cdc38a801300121e3c01c874705d61e2415e878d008a05843db81ad0386088c10a817d0eee1d343c1856301c6153a022c3f3014a004c1c886410ab605dc2b2877102fa118c26f40398e2a00e43c6804502c205b442d8770808b00243c7803500021cdc1758789082600cc02281ad030e054a022c78f00721e341f98009000e0f2c0658791016a17cc2e484170936111c022833305e6120a022c69700a6002201cc0010e6e03d43c7403580021cdc3c780c50f2d002600087370f1e0154004803500e61c5201ac00900021cdc3c7877d037e0bac3c482bd0f1a05d400ac01501da1d1a00ac0c90ea900260048715001b000439b815f0f1d002600087370f1e1df40df801301620ba4321878b05d6077c3c482bd0f1a129c1f9817509be1944076877106421d1c023809a80031e3c00380010012035c05f80cf0f161d1c38a800d039e10243c683f3094a1c743b881770f6e0b4a006c765006a06b40db877700ce021c0188158801300043c78007079602140e281cf0eee1d9400680bb004e062404080150f1600e4022878d02ce0a0c004404582b61e2a01cc31b0c8100560228164801b02140e78765038a1ddc0d683cb0e2a00d43c581010f86161c2cc800d0cba1d1a006c085035a073c3b287c30b1e17642c385990b2a0fec0e2877701961e440aa87710f5201fa000c001015a0004013877d000e0214040806703b6040c0ab827080031df43c7871500e2025c01787770c2a017403a878b095200043c6817503660032000c78f0efa1c5403880970eee1854017805d00ea00040b081690ee2085411187830e9a038c00a80390e8e00dc29f80630aa2167201cc46700c900063c7877d0e2a01c404b87770c2a00bc02e80750f1612a405181b30e8e019429e8771007207cc2d385a30aba1664028800110c901963c7877d0f1612a426486b080bb001c1e5808100ba01943a380ab006e14fc2cf85990ad6168c049809105e60c4408c878b066612640a181f480e31c543be878f0eca005c0b781bd0f8616342af80710efa020e11c800c80e31c543c7877d0eca06f40b787c30b1e17642c6855f002e001c1e5808503b6019c04080310f120b943c580710f22020c3c684a7073e08e43b886250e8d020e18282390e8d01c638a81bd02de1f0c2c485a50b1e17642c3859507f6127426a81270ee21d1c038807f816a1e32038c1830e0900261fb878b0e8e1e4424f82f50f4217fc2b786ff02c204140044025839a1ddc0d680270e1a1c3c162878900fe1e4415d82cd004a058420f850700e1009616287890632009203fc4a3004a058c0c2877080e3010c1b340258fba162418d876c801f1d943be802708be01c418780d105961e340b8819100fe020c3bb803f00ba06043c884b910a211dc007802483230f2c06882cb0f1a05c4187845f00e206b40e6877703021e4425c88170e8e0afc03180258f121f740128587075213a42cc85e30336172c22682f083030b2c3c683f702e20afc3b487890bea16243ee417f897221420bcc5910f2105ae3b2877d0806130415e847510a21e2422a879108021ddc01f88730821000e0b78017093212dc21f87910dea07343bb822b03e6000c247410b87ee05bc00b858d0b1e157c2ec82390ed21d1c05e8790811f1d943be84030982042c0d6808e82170af43c4840107960c3c0b7801708be01c420280250b0e16341d484e90b32157c2f182390b961d1c17880bd05ba1e443b587b90eed01160b080cf004e1c3438782cb0f1a059c3b88043107a011408588ae82cb009c067851d0eee06dc1fd82cb0f1a0afc3c480a10bba1e442c785d90169055e0b080270e1a1c3c06882cb0f1a05ac3b8804500860b2445741038f1e1df41e581030f1612a401385710eee185422481650f1a13341f98157092605e43b841658f161e3c0adc2c502b30b943c441038efa009c3c780d1057e1e241fc85710eee185416581030f1a1d1c253853f08de16743b8856f086210542a141038f1e1e341f9877d094e00bc03280c1010607243bb844902ae1dc43128791098e1da420b83330be60bcc0814157883210c42ec8596828b13542d5841a824f02ac0f941018eca1c54386870f02c205cc0b28771058e056205ac49b0dfd00d63b287150e1a1c3c1728789006a05840b98165058205643b84035861e1c5400b87c30b1a163c2af85d9063604041f384070f1a12941a780510ee200d405a815a820300c438a82a906ee014401a803700721d1c3b887a90fd60b6a077c31b00f1017e00985690abe017c03c40ed802605f41a4823881b71d9439b87150026) (q (ReplayFast.packedGroup 6 0x6c2dc4015802a19ba030c373007a1224316835110c5003e367850b0d5a003c31187f5050e180a022c045001d017e12c86b480bb192c0f881fb0d75016e343867705ee19ea02bc5d10d3901561338007070d014e27a867880a3044c088404b84b21c0a024c24b0d85011e1d8800f008e18b421485d50c3e0b4a023c347001d011631485db045d010e0f5869680830a24020810f0ce901061ec8674806f00dc1a286770c8e07c4149403f8ca61b0434181f101e500de2dc87e90a4600da01cc2070f0100be0178345071a191a017c5b90b76176c01c86c10c8e13c418e83c1005e1af201cc5b90fd21d6a01bc75b0ced00d61448007052900ce0f581f10c8500c614480070c2500be23087e901ce172c3f4857e805b081c3a8402b83d61ed414886470b6e16e43fa85cb06060e141c782a2804f1ba401386e48053081c2c0402790361afa012c1eb1139007e32b881b0c8d00762d8883707f9006e3f485548033206c3534017914216e43f484d90a49004628580110e45005637687ed0d09004e10f810c802309bc33a400f876222c2006c67503521ad2005c6570caa140c32d4009820e03fc1b3400784661ac2001c131016d000600080030012033400480010006003439b8765001e1e2c0088007036a1ddc150874701520b9c3c4840d0c9a1e4428f82f50016192a003c011001e1e2c00480010006003439b800700720b9c157831b00960c643c48643054e1a84061864d06150046007878b0eca00040018009001a1cdc00e8011000e1c3438781ad038e03bc3bb85670ac6162c2e482e70f120b1401582c30f1a0fdc116816102ce1dc43d6879106be1d1c06187bd00861092007c7650002000c004800d0e6e079400383cb061e131406e83330572003c23b80130ca2190c0da87770542223c20583430cb613a42f38609113211f41e34013801200043b28003001a1cdc03b800f0006001c1e580090002131415f878905720b2c3c680dd06660c3c00687370022079422f86a1002611f425982fd0c19004e23b879100260c3422e83990742022423a4013854201043bb400f8006001c1e5800900020afc3c482cb0f1a003439b801d002206b40e3877701421e440208747029a1f12006c1d500b500260018001000e1df4004840f005200343c6800f0f1602bc255801301a61e2415a801502a6015c321865103720c44265806f0c9500560048013001e0004069878910aa0cec39b877d0f1602bc11182150e9a1e0c00d80e3003214e407440138012000c00081d703fa015c042400f800600240148001081e004c0018009057e1e24000800f0e6e007c006878d07ea0c3c3be8007079606b40e5806a802706340a9400f83ae0344042400d8012000c000818f058a075c3c480d30596000a004c77d00061d94004878b001a1cdc09f801d05ce1e24162878d09560bfc0b882490b1a163c3c885690bb205741cf874710ba1dc2006c77d00121e2c05787650006000400380bb004e1d1c006878d07ee12ac0b8800f010a021c02b80950069003e0d681cd0eee018c0f985a70b4615bc2cc83e30861003600180090f161d943be8001000e02b4012808480131d943be80030002001c1e5800f0e6e04fc00e82cb0f1a0fdc063400380021c54001800d03a2002439b80130f1602cc03e87890f6e062c0bb878d0b361dc2009c003022e004c32280010006003400482528027000c006800103a21a5a004c40f03a219343c88097005e07f420480090eee18ec0b081770f1a1e2c22587470ee2127c0d7400d80060004006878b00261cdc06d80f8802700343c587150eca005c001800103aa021405180bf0e8e00dc009878d02e60b4c0288031081a1564043864d0b92019c3c8835f0eed004e3a3878b0002001c26187ff0f22147c17a83190da1003638a8765002e000c00080090e6e036c3c48401009206d4072877708060a843c681730e8e0e442ad85890295002606b81d50109000e38a8001000e1df4001800d0e6e00543c580130f1a0b4c0ba84ab10aa0ddc3f582d50562002401f803908aa06e2004c0b1035a017c00440138e2a000c0068737002a00043be802d01c2004c0198389037100ce00a878b0efa000400987ff0f22128c001800d0e6e01f435085b30f11004e38a8003001a1cdc00a877d0162004c000840f035a072c00c807d0eee158c3c480610b3221543b58791096e107410283b908d100b63c5877d01620004207800705ce0c4418c87890c96194442a803305820b7c21f84b7086e054c23584e103960e64170834b100d005638a877d001a1cdc058801300060004022878d02ea00b419781a706120052016c7150efa000c0068737002602c4022878d02ea000420780470c8605fc0dc879108aa00b423c878910aa0e940d240478162004c0008007079606b40e5801901da1ddc2b1874700c2166405e807a808b0c3c39b800108be001c21484c1057a069c3c487770612018403c85670ac617142cc820d0ed611141f08791054a107427485e70c1212b41918650805b12840164019835a072c03c80610eed0036001877d0e2a000404b81d7005e07f43bb86190e8e00343c5801905a60f9442a82b1007e113c22884cb0c1e0fba01fc40f07e211e201cc3110d3500663ff817b0f221dc4251844b05ea0512006c0030002075c03a808480071df438a876502de) (ReplayFast.packedGroup 6 0x6e001811b001a046400d809d053a09fc29d804f0e91006e001832b0236003408c825504ae021404e801d00420f5432486c700361bda010c26b051e16dc2dc87e9003e190c34d83150bf9007e2aa83931019007608c809d0daa195437c820f00370c5403b8718801b000c006801b076e0f7400e8331064e097c2f5869705f218ac358401d801a006c3ef835504b2000c288825f07860edc2f5824706b20f7412e8085003a00a434b401d84be1a5c0018511076e22b425f801f0a61006e006877300360dfc001800d0c2e01ac27b87a50736151425e83c908fa0e9c00e86850d0218fc2308617061e10a409482cb088219ec33882d903de12c430286070b9e172c40482f1014a1c4a00ec617000601ac27b87a50736151425e827b000e11042bc401b801a1dcc00e401982521b1a006c00d026619d2006c003001a0edc288825f003201ac42c84e50ffe14c200cc00d04be1a5c042825d003619e400c863e8037000c01180030262097c34b808504b220b400d80210c7a194c323865b0ca20dcc2788265075e03c40198463051a14042bb835d0b6e16e42dd84db09ae0cf421585cb101e189c1be803b0ada0c3c176402184ba097c34b8019905a006200dc511076e0f0c19b837505f6027c42884750be2048c229400d801a009414e8678801b000c00e806b0852003401086850cee18fc00d8681063a00ba010c00303ba01ac0988021005600c432385a10ca100c6098828909ee0dfc01a83970736151c42b8263024a11f40038429052216f430484af0cd600c418a883b0da100d6098842906fe0f5c18780350cca00bc335403586fe0f5c1878031885200c435f86d9068a0db42dd880f0c661104348403183e2118425a838c805f07c4171402b8006009e21e806a8043000c0ee806b0caa1b0c36d866f00360db437381f104ca0a2c2dd8441101e18cc349401d801a000c35a8021004a19e433b863f04b602143398077001e046c00e867a804b000c011c27b0d51008635a800d0d6600841da8289092a0a3c2dd85db09e20f043564021805e01ca006c0030a36095c042802100d61e9c42b84730d0a19cc006863e8043095c01080230ce61a0c232831303ba19f2011c257025a000a010c257000604b4342401f8452042200dc4350442084c19c4013810a11dc455869680171a0436880510d7d000e00182370006004c3f1800b0c22037c06a87250b06097c14082870d2e005e1db83c30e221ce43bf81bf03621e54036877a80271adc00986a8802b11dc2d78756802717a435a400b8006002c00980170c921b2412f80850d2e01dc0f68014802f005c322401980ee07a41ca40178026000c005825f010a1a5c03b81e9002b1ccc11d820a802720b400540118dee11dc2eb8356801b01dc2e3400b8d6e1aa4001800b0fae142c28786c28017095c042800d002201dc005800e802317a437c400d8bd21952005c25706fe170c195843d076a08ec1c183610f3e0b3c1e2885280071acc001800b001a097412a825b00220c5c31f86570c86191c22b85b080230c5c32a400d801a002c00886a8801b002c0018015001a03ac00940158016000c0068013076e096412f85410c8e1a5c31f86570cb6192413481130a1e09d401583bd0ca216b43254013855a1952006c00b01f60054366400b83ba003429080030c3a002a006c4d10006017c30e801f0c91000e00186010d66000c11a800304ba1ab400980030146096c37680850d4a136400640138d5a000c00980a304aa096c042801709b2003433085df0d31005e024866e8027000c051825b010a004c26c8697001b01dc0064013814602143428697026a01dc397800f88ee16bc39e40038d66000c367800f0026000c12c882700a61ae2009c1dd0006004c35c86cd0d5a143c02240138006095c05180850dee1b3403b811d001b119439f873d07d214ba001c1dd0d6e003c00183b7105a134c12c88270146009c0f8805b04de047c02e4003801a1ab400780030d6a0ebc26c88970faa19da001c35b0256000c009830f0656098c045804d00c6005a006c6ad0146003401886b4802f140c373400d801e0cac1ad8257002e07a400640178df20d4c339400f80321b2c007825f00321b3c00c800f03ba1ab41d786f7076e20b426986c900ca1b1a007c0190d9e005c00c8703001e15ec195831f0d92029c36340198d66198c00b80190a42097c34b807703d2028c04282950b72088410f8213043a172c39f871b0e6a1c9c1ff8023004213741d782ef076e20b4269821b0d76009436b4019802e077403383730146006436e86c509b2018401e850d009a18bc02385c1065600d200bc0170d96005c3678257002e1bdc00d84650a52188c31687f50b9a1fdc1fe847d0afa1b1a00dc04b002f005c24c80a304b2095c2d780850d2e11dc1ab40178072005c37286d304b21bac0518257010a1a8c0f4858508ca1ccc39e84bb0af9005e01c805f04ae006c36b86e90d4a005c192857b0db9006e28586970036228201cc25900ae07c424c80a304ae11b423b803880af015c1db80738b861ac202bc0730b860cac1da831504ae028c042873b00ae01dc35186a50a061be2039c6e90dce142c1c0848a80e313c4275401180221ada037c7d90d8501ae1108486801f003c36540678dd61b0c40d86ec80cb0b6423f84ee80c707c405c82908037))) (q (ReplayFast.packedGroup 5 0x2e30586b2800b0024002823d000a002c144801104c21ec413186b50a12198a008c2570d4e1ad4006c00b0e82198a002c0050d65002e35482370015001600186af0d6a149c2f685c1001a13f40058005047e003e24a828e800b13f4002869704ae1a9a006c4fd0019001635a86b3035a002c002801106d6003a008c009000a149c2f685c1001e04bc00688a10c89003e004800b0d520eec33a4005801a06b4005800304c2146c002827d022a03dc00483ad06520dbc1e785e50bda176c40785c10cc60a54313837b03ce013421481970d110016005800d000605040028674801b1aa4005c00b04b61a5a005c6b50d66002412a86a70a4e178c3f485b08013000c35740078bc2149a001c0090a5600243b9800f0006096c00480148007001c0078009001a000c36486cd0d72044c44286ad075e0cd409080188007001c004800d0006002c24b811904fd002e003800f00122214006801107b61ad41d3800a802300440028012800f003c12b85af08ee095400480070059003e001811b0012003408c804f01f9002600483b70a9a002412f869704b209740068119010a003c103827f0a76005a007c00904be0214006811904ba18dc34b82590006046c13f853b013a013c2f88717111612fc25c84e70e85002600681190006006c004813b001e0dfc27b806b003a09fc2a3854b0736146420e875f07ad0076001800f00d6006c27b80090276095c3d8861b0b5e098c23e86a908521ac402185130521003e00481370276006c007800d00220464354804100271b9421c866c80231b34037866e801f077400d82570b5e002409b813b04ae003435a800f0d960c4c356400f803a1aca005c119001600fc372400b823200dc35f86d909b20152004c01b001a0464001800904aa096c09c829f052e021423b800b06fa134c3d1857d055e0c7c246839b076a20bc0d185050a8e1a5c2768805029e0422005c01b04b60a7c00883b30b5e11dc04282970272095400681190016004c1da822704321e1432c800f0f2a06ec3b382450486190c34d81110cc1004e1d986ad0d2e0cd4455864b0462191a005c3b30cd61afc328850d0015004632a80130dcd00260068119027a0df400d80030786007c26987a30afa0abc18f848d072e0e641da882f05a2141404c8059001201a41048307100a0cfc0a88010803f006c006804f000e046404e86b50e8a074c3a584610d61004600f80110c91007e2d7847704d61e5200dc01b027604dc00180270006003408c874f0a9a007c130833103fe10ec1cd827f0a9208841098484803f003412b86b50d661aa400ec26b003a1a7433084d900e1007613584cf003d) (q (ReplayFast.packedGroup 3 0x263598007000a096412e828700121b1413686650ffa03ac35e4009800a001c11d825f047a002400681e70cc209b4352400d8cbe09b434a4009801a002400840158d2e079c3444013800a001c12c8272802316dc2df87f510021e6c41586dc801b0a4413486a511661a52005c0050013087c1bc4007800a097435440058d6a002400286b70bd2002c12a82570dee142c1d680070016095400687008017002c37d825b001a142c00583ad0d821a64003c465000d003600682550d51003600582370df5002e008800d00260eb40054013802608fc0028015001b08f400640158d960a1c3104013846a0032008c0050d6d) (ReplayFast.packedGroup 2 0x100061abc00282590d4e001c004823d0d660dbc1d5872a8013001412e8259000e0024359836f001e16fc40083ab079d00260028009000e097c11d881100160eac131800d002a1e62006c36906e219a2004c007002600243fd836f000e0f3c1c287230d6d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13844 : (runProg 6 (evenMask 217) (s13844,get4 s13844 0) p13844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h27 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u100 := (R (R (R (R (R Z5106 u14 14) u23 23) u36 36) u78 78) u87 87)
  have u38 := (R (R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87) u102 102)
  have good : Claims4 f s13844 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1246,(R u49 Z2532 49),Z3823⟩,⟨(R (R Z295 u78 78) u102 102),(R Z1621 u91 91),(R Z2809 u23 23),(R (R Z5069 u14 14) u78 78)⟩,⟨(R u92 Z597 92),Z2032,(R (R Z3075 u28 28) u64 64),(R (R Z5548 u23 23) u87 87)⟩,⟨Z1022,(R u107 Z2275 107),Z3464,(R (R Z7684 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z43 1),(R u92 (R u90 Z1346 90) 92),(R u113 Z2605 113),Z3868⟩,⟨(R Z352 u87 87),(R Z1675 u128 128),Z2847,(R (R Z5098 u14 14) u78 78)⟩,⟨(R Z749 u16 16),(R u100 Z2081 100),Z3158,Z6934⟩,⟨Z1077,(R u109 Z2325 109),Z3525,Z1077⟩⟩,⟨⟨(R u65 Z115 65),Z1477,(R u100 Z2674 100),(R (R Z4752 u14 14) u78 78)⟩,⟨Z383,(R u100 Z1877 100),Z2878,(R (R Z5145 u14 14) u78 78)⟩,⟨(R Z826 u78 78),Z2178,Z3237,(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨Z1114,(R u45 (R u43 Z2395 43) 45),Z3619,Z1114⟩⟩,⟨⟨(R u1 Z200 1),(R Z1569 u78 78),(R u38 Z2748 38),(R (R Z4906 u14 14) u78 78)⟩,⟨Z402,(R u109 Z1931 109),(R u90 Z2982 90),(R (R Z5184 u14 14) u78 78)⟩,⟨Z989,(R u107 Z2238 107),Z3359,Z7430⟩,⟨Z1146,(R u49 Z2491 49),Z3758,Z1146⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1252 u87 87),(R u113 Z2552 113),Z3829⟩,⟨(R (R Z299 u78 78) u102 102),Z1625,Z2818,(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R u92 Z610 92),Z2044,(R Z3099 u128 128),Z5784⟩,⟨Z1027,(R u45 Z2303 45),Z3489,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z64 65),(R u90 Z1351 90),Z2628,Z3876⟩,⟨Z357,(R (R Z1782 u97 97) u102 102),Z2856,(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z772,Z2085,(R (R Z3182 u30 30) u64 64),Z6959⟩,⟨(R Z1093 u81 81),(R u45 Z2330 45),Z3550,(R Z1093 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1513,(R u49 Z2688 49),(R (R Z4758 u14 14) u78 78)⟩,⟨Z388,(R u100 Z1881 100),(R Z2890 u128 128),(R (R Z5153 u14 14) u78 78)⟩,⟨(R Z906 u17 17),(R u43 Z2216 43),(R Z3261 u128 128),(R (R Z7151 u64 64) u128 128)⟩,⟨Z1127,(R u109 (R u107 Z2421 107) 109),Z3649,Z1127⟩⟩,⟨⟨(R u65 Z232 65),Z1576,Z2769,(R (R Z4915 u14 14) u78 78)⟩,⟨(R (R Z484 u14 14) u26 26),(R u38 Z1959 38),(R u90 Z2990 90),(R (R Z5189 u14 14) u78 78)⟩,⟨Z995,(R u43 Z2243 43),Z3378,(R Z7492 u30 30)⟩,⟨Z1215,(R u113 Z2507 113),Z3762,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u90 Z1286 90),(R u113 Z2556 113),Z3854⟩,⟨(R Z321 u23 23),(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z2835 u87 87),(R (R Z5084 u14 14) u78 78)⟩,⟨(R u45 Z633 45),(R u38 Z2051 38),(R u109 Z3134 109),(R (R Z6626 u64 64) u128 128)⟩,⟨(R u92 Z1032 92),(R u45 Z2310 45),Z3498,(R (R (R Z7795 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u27 Z1385 27) u28 28),(R Z2651 u36 36),Z3880⟩,⟨Z365,(R u107 (R u100 Z1818 100) 107),Z2863,(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z810,Z2095,(R Z3205 u128 128),Z6978⟩,⟨Z1098,(R u45 Z2335 45),Z3575,Z1098⟩⟩,⟨⟨(R Z164 u36 36),Z1517,(R u113 Z2712 113),(R (R Z4764 u14 14) u78 78)⟩,⟨Z392,(R u100 Z1885 100),Z2942,(R (R Z5174 u14 14) u78 78)⟩,⟨(R u90 Z927 90),(R u43 Z2224 43),Z3321,(R Z7339 u16 16)⟩,⟨Z1134,(R (R Z2459 u16 16) u64 64),Z3684,Z1134⟩⟩,⟨⟨Z247,(R u27 Z1584 27),(R Z2781 u102 102),(R (R Z5057 u14 14) u78 78)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u38 Z1967 38),(R u43 (R u27 Z3009 27) 43),(R (R Z5225 u23 23) u87 87)⟩,⟨Z1002,(R u43 Z2249 43),Z3417,(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨Z1221,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3773,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u90 Z1339 90),(R u49 Z2579 49),Z3861⟩,⟨(R Z347 u87 87),(R u92 Z1657 92),Z2840,(R (R Z5091 u14 14) u78 78)⟩,⟨Z724,(R u38 Z2063 38),(R u109 Z3145 109),Z6895⟩,⟨(R (R Z1063 u17 17) u23 23),(R u109 Z2315 109),Z3517,(R (R Z1063 u17 17) u23 23)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u90 Z1453 90) 92),Z2665,Z3885⟩,⟨(R Z378 u16 16),(R u100 Z1870 100),Z2869,(R (R Z5138 u14 14) u78 78)⟩,⟨Z822,(R u109 (R u107 Z2140 107) 109),(R Z3210 u128 128),(R (R Z7015 u64 64) u128 128)⟩,⟨Z1105,(R u109 Z2361 109),Z3615,Z1105⟩⟩,⟨⟨(R u100 Z187 100),(R u90 Z1552 90),(R u113 Z2719 113),Z4795⟩,⟨Z396,(R u45 (R u38 Z1892 38) 45),Z2958,(R (R Z5179 u14 14) u78 78)⟩,⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R u107 Z2229 107),Z3351,Z7411⟩,⟨Z1142,Z2483,Z3722,Z1142⟩⟩,⟨⟨(R Z268 u14 14),Z1601,(R Z2785 u102 102),(R (R Z5063 u14 14) u78 78)⟩,⟨Z565,Z2018,(R u107 Z3037 107),(R (R Z5429 u23 23) u87 87)⟩,⟨Z1018,(R u107 Z2271 107),Z3437,Z7608⟩,⟨Z1240,(R u49 Z2528 49),Z3799,Z1240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z1248 u87 87),(R u113 Z2549 113),Z3825⟩,⟨(R Z296 u102 102),(R Z1622 u87 87),(R Z2810 u23 23),(R (R Z5070 u14 14) u78 78)⟩,⟨(R u92 Z599 92),Z2038,(R (R Z3077 u28 28) u64 64),(R (R Z5549 u23 23) u87 87)⟩,⟨(R u92 Z1024 92),(R u107 (R u100 Z2276 100) 107),Z3465,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z44 1),(R u92 (R u90 Z1347 90) 92),(R u113 Z2614 113),Z3873⟩,⟨Z353,Z1731,Z2850,(R (R Z5099 u14 14) u78 78)⟩,⟨Z753,(R u100 Z2082 100),(R Z3179 u64 64),(R Z6937 u30 30)⟩,⟨(R (R Z1089 u81 81) u87 87),(R u109 Z2327 109),Z3545,(R (R Z1089 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z116 65),Z1478,Z2676,(R (R Z4753 u14 14) u78 78)⟩,⟨Z385,(R u100 Z1878 100),Z2879,(R (R Z5146 u14 14) u78 78)⟩,⟨(R Z827 u78 78),Z2202,Z3255,Z7110⟩,⟨Z1122,(R u109 (R u107 Z2409 107) 109),Z3620,Z1122⟩⟩,⟨⟨(R u1 Z206 1),Z1572,(R u38 Z2750 38),(R (R (R (R Z4907 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R u1 Z414 1),(R (R Z1939 u97 97) u102 102),Z2984,(R (R Z5185 u14 14) u78 78)⟩,⟨Z990,(R u107 Z2239 107),Z3372,(R (R Z7433 u64 64) u128 128)⟩,⟨Z1147,(R u49 Z2495 49),Z3759,Z1147⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1253,(R u113 Z2553 113),Z3830⟩,⟨Z300,(R (R (R Z1646 u16 16) u28 28) u30 30),Z2821,(R (R Z5077 u14 14) u78 78)⟩,⟨(R u92 Z611 92),Z2047,(R u45 Z3108 45),(R (R (R Z6597 u30 30) u64 64) u128 128)⟩,⟨Z1028,(R u45 Z2306 45),Z3491,(R (R (R Z7786 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z65 65),(R u90 Z1358 90),Z2633,Z3877⟩,⟨Z359,Z1784,Z2859,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z773,(R u100 Z2092 100),(R (R Z3184 u30 30) u64 64),(R Z6962 u30 30)⟩,⟨(R (R Z1094 u81 81) u87 87),(R u45 (R u38 Z2331 38) 45),Z3555,(R (R Z1094 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z130 65),Z1514,(R u49 Z2694 49),(R (R Z4761 u14 14) u78 78)⟩,⟨Z389,(R u100 Z1882 100),(R Z2891 u128 128),(R (R Z5154 u14 14) u78 78)⟩,⟨(R (R Z907 u17 17) u26 26),(R u43 Z2221 43),(R Z3262 u128 128),(R (R Z7169 u64 64) u128 128)⟩,⟨Z1128,Z2435,Z3672,Z1128⟩⟩,⟨⟨(R u65 Z233 65),(R u27 Z1578 27),Z2771,(R (R Z4917 u14 14) u78 78)⟩,⟨(R u90 Z501 90),(R u38 Z1962 38),(R u90 Z2991 90),(R (R Z5190 u14 14) u78 78)⟩,⟨Z996,(R u43 Z2245 43),Z3388,(R Z7531 u30 30)⟩,⟨Z1216,(R u113 Z2508 113),Z3763,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 (R u90 Z1334 90) 92),(R u113 Z2558 113),Z3858⟩,⟨(R Z323 u23 23),(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z2836 u87 87),(R (R Z5086 u14 14) u78 78)⟩,⟨(R u45 Z634 45),(R u38 Z2052 38),(R u109 Z3137 109),(R Z6775 u16 16)⟩,⟨(R u92 Z1033 92),(R u45 Z2311 45),Z3500,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u90 Z1450 90) 92),(R Z2652 u36 36),Z3881⟩,⟨Z366,(R u107 (R u100 Z1819 100) 107),(R Z2864 u64 64),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z812,(R Z2099 u102 102),(R Z3206 u128 128),(R (R Z6981 u64 64) u128 128)⟩,⟨Z1099,(R u45 (R u38 Z2337 38) 45),Z3578,Z1099⟩⟩,⟨⟨(R Z165 u36 36),Z1518,(R u113 Z2713 113),(R (R Z4765 u14 14) u78 78)⟩,⟨Z393,(R u100 Z1886 100),Z2946,(R (R Z5175 u14 14) u78 78)⟩,⟨(R Z932 u81 81),(R u43 Z2225 43),Z3322,(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨Z1136,Z2476,Z3708,Z1136⟩⟩,⟨⟨(R u38 Z251 38),(R u27 Z1585 27),Z2782,(R (R Z5058 u14 14) u78 78)⟩,⟨(R u43 (R u27 Z531 27) 43),Z1996,(R u43 Z3011 43),(R (R Z5233 u23 23) u87 87)⟩,⟨Z1005,(R u43 Z2252 43),Z3418,(R Z7569 u30 30)⟩,⟨(R Z1224 u23 23),(R u49 Z2523 49),Z3793,(R Z1224 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u90 Z1340 90),(R u49 Z2588 49),Z3863⟩,⟨(R Z349 u87 87),Z1659,Z2841,(R (R Z5095 u14 14) u78 78)⟩,⟨(R Z746 u16 16),(R u38 Z2064 38),(R u109 Z3147 109),(R (R Z6916 u64 64) u128 128)⟩,⟨(R (R Z1065 u17 17) u23 23),(R u109 Z2316 109),Z3519,(R (R Z1065 u17 17) u23 23)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u90 Z1454 90) 92),(R u100 Z2666 100),Z3886⟩,⟨Z380,(R u100 Z1873 100),Z2870,(R (R Z5141 u14 14) u78 78)⟩,⟨Z823,Z2155,(R Z3232 u64 64),(R (R Z7026 u64 64) u128 128)⟩,⟨Z1107,(R u45 (R u43 Z2383 43) 45),Z3616,Z1107⟩⟩,⟨⟨Z188,(R u90 Z1556 90),(R u113 Z2720 113),(R (R Z4820 u23 23) u87 87)⟩,⟨Z397,(R u45 (R u38 Z1898 38) 45),Z2960,(R (R Z5181 u14 14) u78 78)⟩,⟨(R (R Z985 u81 81) u87 87),(R u107 Z2230 107),Z3352,(R Z7414 u30 30)⟩,⟨Z1143,(R Z2484 u128 128),Z3735,Z1143⟩⟩,⟨⟨Z276,Z1608,(R Z2786 u102 102),(R (R Z5066 u14 14) u78 78)⟩,⟨(R (R Z588 u16 16) u28 28),Z2020,(R u107 Z3042 107),(R (R Z5532 u23 23) u87 87)⟩,⟨Z1019,(R u107 Z2272 107),Z3460,(R (R Z7611 u64 64) u128 128)⟩,⟨Z1241,(R u49 Z2529 49),Z3800,Z1241⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z1250 u87 87),(R u113 Z2550 113),Z3826⟩,⟨(R (R Z297 u78 78) u102 102),(R (R Z1623 u87 87) u91 91),Z2815,(R (R Z5071 u14 14) u78 78)⟩,⟨(R u92 Z608 92),Z2041,(R (R Z3078 u28 28) u64 64),(R (R Z5570 u23 23) u87 87)⟩,⟨Z1025,(R u45 Z2300 45),Z3467,(R (R Z7729 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z45 1),(R u92 (R u90 Z1348 90) 92),(R u113 Z2616 113),Z3874⟩,⟨Z354,(R (R Z1755 u33 33) u36 36),Z2852,(R (R Z5101 u14 14) u78 78)⟩,⟨Z756,Z2083,(R (R Z3180 u30 30) u64 64),Z6942⟩,⟨(R (R Z1090 u81 81) u87 87),(R u109 Z2328 109),Z3546,(R (R Z1090 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z117 65),Z1479,Z2681,(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z386,(R u100 Z1879 100),Z2882,(R (R Z5147 u14 14) u78 78)⟩,⟨(R Z829 u78 78),Z2204,(R Z3258 u128 128),(R (R Z7117 u64 64) u128 128)⟩,⟨Z1124,(R u109 (R u107 Z2419 107) 109),Z3635,Z1124⟩⟩,⟨⟨(R u65 Z221 65),(R u27 Z1573 27),(R u38 Z2754 38),(R (R Z4910 u14 14) u78 78)⟩,⟨(R u65 Z440 65),(R u38 Z1955 38),(R u90 Z2985 90),(R (R Z5187 u14 14) u78 78)⟩,⟨Z992,(R u107 Z2240 107),Z3373,(R (R (R Z7460 u30 30) u64 64) u128 128)⟩,⟨Z1201,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3760,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1254,(R u113 Z2554 113),Z3831⟩,⟨Z304,(R (R (R Z1647 u28 28) u30 30) u64 64),Z2827,(R (R Z5081 u14 14) u78 78)⟩,⟨Z613,Z2048,(R u45 Z3115 45),(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨(R u92 Z1029 92),(R u45 Z2308 45),Z3495,(R (R (R Z7790 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z66 65),(R u27 Z1371 27),Z2646,Z3878⟩,⟨Z360,(R (R Z1807 u33 33) u36 36),(R Z2861 u64 64),(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z776,(R u100 Z2093 100),Z3193,Z6967⟩,⟨Z1095,(R u45 Z2332 45),Z3560,Z1095⟩⟩,⟨⟨Z141,Z1515,(R u49 Z2700 49),(R (R Z4762 u14 14) u78 78)⟩,⟨Z390,(R u100 Z1883 100),(R Z2892 u128 128),(R (R Z5155 u14 14) u78 78)⟩,⟨(R (R Z908 u17 17) u26 26),(R u43 Z2222 43),Z3263,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨Z1131,(R Z2457 u16 16),Z3677,Z1131⟩⟩,⟨⟨(R u65 Z237 65),(R u27 Z1579 27),Z2773,(R (R Z4918 u14 14) u78 78)⟩,⟨(R Z507 u78 78),(R u38 Z1964 38),Z2993,(R (R Z5192 u14 14) u78 78)⟩,⟨Z999,(R u43 Z2246 43),Z3395,(R Z7534 u30 30)⟩,⟨Z1217,(R u113 Z2511 113),Z3764,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 (R u90 Z1335 90) 92),Z2575,Z3859⟩,⟨Z330,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z2837 u87 87),(R (R Z5087 u14 14) u78 78)⟩,⟨(R u109 Z660 109),(R u38 Z2053 38),(R u109 Z3141 109),(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨Z1034,(R u45 Z2312 45),Z3501,(R (R Z7814 u64 64) u128 128)⟩⟩,⟨⟨Z88,(R u92 (R u90 Z1451 90) 92),Z2659,Z3882⟩,⟨Z369,(R u100 Z1867 100),(R Z2866 u64 64),(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z813,(R u45 (R u43 Z2103 43) 45),(R Z3207 u128 128),(R (R Z6991 u64 64) u128 128)⟩,⟨Z1101,(R u109 Z2356 109),Z3613,Z1101⟩⟩,⟨⟨(R u100 Z183 100),(R u90 Z1546 90),(R u113 Z2714 113),(R (R Z4766 u14 14) u78 78)⟩,⟨Z394,(R u100 Z1888 100),Z2947,(R (R Z5176 u14 14) u78 78)⟩,⟨(R (R Z959 u17 17) u23 23),(R u107 Z2226 107),Z3323,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨Z1137,Z2479,Z3713,Z1137⟩⟩,⟨⟨(R u38 Z260 38),Z1588,(R Z2783 u102 102),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R u107 Z545 107),Z2006,(R u43 (R u27 Z3018 27) 43),(R (R Z5313 u23 23) u87 87)⟩,⟨Z1008,(R u107 Z2269 107),Z3432,Z7574⟩,⟨(R Z1225 u23 23),(R u49 Z2525 49),Z3794,(R Z1225 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u92 (R u90 Z1344 90) 92),(R u113 Z2602 113),Z3864⟩,⟨(R Z350 u87 87),(R u92 Z1663 92),Z2844,(R (R Z5096 u14 14) u78 78)⟩,⟨(R Z747 u16 16),(R u38 Z2065 38),(R u109 Z3150 109),(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨(R Z1067 u17 17),(R u109 Z2317 109),Z3521,(R Z1067 u17 17)⟩⟩,⟨⟨(R u1 Z100 1),(R u92 (R u90 Z1455 90) 92),(R u100 Z2671 100),(R (R Z4733 u14 14) u78 78)⟩,⟨Z381,(R u100 Z1875 100),Z2872,(R (R Z5142 u14 14) u78 78)⟩,⟨(R Z824 u78 78),Z2175,(R Z3234 u64 64),(R (R Z7033 u64 64) u128 128)⟩,⟨Z1108,(R u45 (R u43 Z2393 43) 45),Z3617,Z1108⟩⟩,⟨⟨Z194,(R u90 Z1558 90),(R u113 Z2726 113),(R (R Z4824 u23 23) u87 87)⟩,⟨Z398,(R u45 (R u38 Z1899 38) 45),(R Z2971 u26 26),(R (R Z5182 u14 14) u78 78)⟩,⟨(R (R Z986 u81 81) u91 91),(R u107 Z2233 107),Z3353,Z7419⟩,⟨Z1144,(R Z2485 u128 128),Z3739,Z1144⟩⟩,⟨⟨Z285,Z1614,Z2787,(R (R Z5067 u14 14) u78 78)⟩,⟨(R (R Z590 u16 16) u28 28),Z2021,Z3052,(R (R Z5538 u23 23) u87 87)⟩,⟨(R u92 Z1020 92),(R u107 (R u100 Z2273 100) 107),Z3462,(R (R (R Z7659 u30 30) u64 64) u128 128)⟩,⟨Z1242,(R u49 Z2530 49),Z3818,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1251 u87 87),(R u113 Z2551 113),Z3827⟩,⟨(R (R Z298 u78 78) u102 102),(R (R Z1624 u87 87) u91 91),Z2816,(R (R Z5072 u14 14) u78 78)⟩,⟨Z609,Z2043,(R u92 Z3087 92),(R (R Z5583 u23 23) u87 87)⟩,⟨(R u92 Z1026 92),(R u45 Z2301 45),Z3488,(R (R (R Z7775 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z62 65),(R u90 Z1350 90),(R u113 Z2617 113),Z3875⟩,⟨Z356,(R u100 Z1771 100),Z2853,(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z758,Z2084,(R (R Z3181 u30 30) u64 64),(R (R Z6945 u64 64) u128 128)⟩,⟨(R (R Z1091 u81 81) u87 87),Z2329,Z3547,(R (R Z1091 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,(R u49 Z2682 49),(R (R Z4757 u14 14) u78 78)⟩,⟨Z387,(R u100 Z1880 100),(R Z2888 u128 128),(R (R Z5150 u14 14) u78 78)⟩,⟨(R (R Z904 u17 17) u26 26),(R u43 Z2213 43),(R Z3260 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨Z1125,(R u109 (R u107 Z2420 107) 109),Z3641,Z1125⟩⟩,⟨⟨(R u65 Z226 65),Z1575,Z2762,(R (R Z4914 u14 14) u78 78)⟩,⟨(R (R Z480 u14 14) u26 26),(R u38 Z1956 38),Z2989,(R (R Z5188 u14 14) u78 78)⟩,⟨Z993,(R u107 Z2241 107),Z3375,(R (R Z7485 u64 64) u128 128)⟩,⟨Z1212,(R u113 Z2506 113),Z3761,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1279 u17 17) u26 26),(R u113 Z2555 113),Z3848⟩,⟨Z309,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z2830,(R (R Z5083 u14 14) u78 78)⟩,⟨(R u45 Z631 45),Z2049,(R u45 Z3121 45),(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨Z1031,(R u45 Z2309 45),Z3496,(R (R (R Z7793 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z67 65),(R (R u27 Z1383 27) u28 28),(R Z2649 u36 36),Z3879⟩,⟨Z363,(R u107 (R u100 Z1815 100) 107),(R Z2862 u64 64),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z808,(R u100 Z2094 100),Z3202,(R Z6973 u30 30)⟩,⟨Z1096,(R u45 (R u38 Z2334 38) 45),Z3572,Z1096⟩⟩,⟨⟨Z158,Z1516,(R u113 Z2708 113),(R (R Z4763 u14 14) u78 78)⟩,⟨Z391,(R u100 Z1884 100),(R u49 Z2902 49),(R (R Z5156 u14 14) u78 78)⟩,⟨(R u90 Z924 90),(R u43 Z2223 43),Z3317,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z1133,(R (R Z2458 u16 16) u64 64),Z3680,Z1133⟩⟩,⟨⟨(R u65 Z239 65),Z1582,Z2778,(R (R Z4919 u14 14) u78 78)⟩,⟨(R u43 Z519 43),(R u38 Z1965 38),(R u43 Z3005 43),(R (R Z5224 u23 23) u87 87)⟩,⟨Z1001,(R u43 Z2248 43),Z3415,(R Z7535 u30 30)⟩,⟨Z1220,(R u113 Z2515 113),Z3769,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 (R u90 Z1337 90) 92),(R u49 Z2576 49),Z3860⟩,⟨Z341,Z1654,(R Z2838 u87 87),(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R u109 Z664 109),Z2059,(R u109 Z3143 109),Z6893⟩,⟨Z1038,(R u109 Z2314 109),Z3506,Z1038⟩⟩,⟨⟨(R u1 Z89 1),(R u92 (R u90 Z1452 90) 92),(R u100 Z2660 100),Z3884⟩,⟨Z372,(R u100 Z1869 100),Z2867,(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z821,(R u109 (R u107 Z2129 107) 109),(R Z3208 u128 128),(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨Z1102,(R u109 Z2358 109),Z3614,Z1102⟩⟩,⟨⟨(R u100 Z186 100),(R u90 Z1550 90),(R u113 Z2718 113),(R (R Z4767 u14 14) u78 78)⟩,⟨Z395,(R u100 Z1889 100),Z2949,(R (R Z5177 u14 14) u78 78)⟩,⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R u107 Z2228 107),Z3326,(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨Z1140,(R Z2482 u128 128),Z3716,Z1140⟩⟩,⟨⟨(R u38 Z263 38),(R u27 Z1591 27),(R Z2784 u102 102),(R (R Z5062 u14 14) u78 78)⟩,⟨(R u107 Z556 107),Z2017,(R u107 Z3031 107),(R (R Z5421 u23 23) u87 87)⟩,⟨Z1016,(R u107 (R u100 Z2270 100) 107),Z3434,(R (R (R Z7604 u30 30) u64 64) u128 128)⟩,⟨Z1238,(R u49 Z2526 49),Z3795,Z1238⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u92 (R u90 Z1345 90) 92),(R u113 Z2604 113),Z3866⟩,⟨(R Z351 u87 87),Z1665,Z2846,(R (R Z5097 u14 14) u78 78)⟩,⟨(R Z748 u16 16),(R u100 Z2080 100),(R u109 Z3151 109),Z6933⟩,⟨(R (R Z1068 u17 17) u23 23),(R u109 Z2323 109),Z3524,(R (R Z1068 u17 17) u23 23)⟩⟩,⟨⟨(R u1 Z101 1),Z1466,(R u100 Z2673 100),(R (R Z4751 u14 14) u78 78)⟩,⟨Z382,(R u100 Z1876 100),Z2876,(R (R Z5144 u14 14) u78 78)⟩,⟨(R Z825 u78 78),Z2176,(R Z3235 u64 64),(R (R Z7036 u64 64) u128 128)⟩,⟨Z1111,(R u45 (R u43 Z2394 43) 45),Z3618,Z1111⟩⟩,⟨⟨(R u1 Z195 1),(R u90 Z1563 90),Z2734,(R (R Z4905 u14 14) u78 78)⟩,⟨Z399,(R u109 Z1930 109),Z2978,(R (R Z5183 u14 14) u78 78)⟩,⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R u107 Z2234 107),Z3357,(R Z7425 u30 30)⟩,⟨Z1145,(R Z2486 u128 128),Z3756,Z1145⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z1619 u87 87) u91 91),Z2795,(R (R Z5068 u14 14) u78 78)⟩,⟨Z596,Z2022,(R (R Z3074 u28 28) u64 64),(R (R Z5539 u23 23) u87 87)⟩,⟨Z1021,(R u107 Z2274 107),Z3463,(R (R Z7666 u64 64) u128 128)⟩,⟨Z1243,(R u49 Z2531 49),Z3821,Z1243⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13844 ok13844)
