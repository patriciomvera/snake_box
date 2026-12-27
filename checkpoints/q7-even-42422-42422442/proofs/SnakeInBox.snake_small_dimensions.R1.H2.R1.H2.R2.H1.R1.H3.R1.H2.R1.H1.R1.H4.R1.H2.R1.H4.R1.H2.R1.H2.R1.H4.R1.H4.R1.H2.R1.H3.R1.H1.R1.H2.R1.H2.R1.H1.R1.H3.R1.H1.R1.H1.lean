import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s23779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940039198) (lf 57349) (lf 57349)) (node (lf 33538124898341) (lf 1080969471201902638) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 96768432144426) (lf 128106595131529) (lf 128106595131529)) (lf 132507057627309)) (node (node (lf 900803498022609030) (lf 14228414548) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 62126769446953) (lf 8855365002464456196160) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 93469494558756) (lf 62127843418185) (lf 62127843418185)) (lf 2007157)) (node (node (lf 1220629) (lf 83565971046424) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 6567788562548890320904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777877) (lf 9002803834970951778346) (lf 1777877) (lf 1777877)) (lf 3424537)) (node (node (lf 105014031999119) (lf 112160789856286) (lf 105014031999119) (lf 105014031999119)) (node (lf 1144019871287656606) (lf 8560226076996030562318) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693605) (lf 8707800049377184710706) (lf 7315693605) (lf 7315693605)) (lf 3473761))) (node (node (node (lf 1335443) (lf 109962102112302) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1080980466318344238) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 130853695766576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735787)) (node (node (lf 1207006484530020356) (lf 8855121781696298680336) (lf 1207006484530020356) (lf 1207006484530020356)) (node (lf 3959873587) (lf 8855446071655795523656) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595473) (lf 8560118002699601379364) (lf 132505178595473) (lf 132505178595473)) (lf 16577896633)) (node (node (lf 10268893319) (lf 954846689523875864) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 96766150443016) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 8707800044979138199594) (lf 1810587) (lf 1810587)) (lf 3227943)) (node (node (lf 94569074278532) (lf 376872) (lf 94569074278532) (lf 94569074278532)) (node (lf 565315) (lf 134150351650836) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 114361557975096) (lf 7449927719) (lf 7449927719)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 113261912113206) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464516) (lf 107764756545596) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856913489)) (node (node (lf 711647915559436422) (lf 918813493921431568) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4094107669) (lf 9372026969911710318676) (lf 4094107669) (lf 4094107669)) (node (lf 12544308438262711230484) (lf 134151425392676) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2089087)) (node (node (lf 84122774184073) (lf 8855364980474223640600) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 81373390077966) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 9002839867066505691184) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473719)) (node (node (lf 22542605918217) (lf 1080976068271767592) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 6936804515414115024916) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960214593576) (lf 127556100358206) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 878307490117713936))) (node (node (node (lf 22541666230281) (lf 1008916280780783688) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 14227767354) (lf 61026049777679) (lf 61026049777679)) (node (lf 936862535504150670) (lf 134156257230956) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507057856721)) (node (node (lf 10035389090457605750792) (lf 8855355968876922372112) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730989123407855638) (lf 91268592222216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 103365233573926) (lf 1777863) (lf 1777863)) (lf 3350935)) (node (node (lf 10671579283) (lf 918821190502826014) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 8781415869095107444750) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 129754184122416) (lf 1876131) (lf 1876131)) (lf 3424585)) (node (node (lf 57727649128457) (lf 116559775957036) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 97867541135396) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 134155988795496) (lf 16846282987) (lf 16846282987)) (lf 1008913529116033048)))) (node (node (node (node (lf 1106053) (lf 13086605352) (lf 1106053) (lf 1106053)) (node (lf 59927477723179) (lf 927851479636181038) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 107763548586026) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855504637150434525356)) (node (node (lf 352267) (lf 15033720928) (lf 352267) (lf 352267)) (node (lf 91882494582086001678942224) (lf 8855446067257749012544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418129) (lf 8560081973902582349860) (lf 62127843418129) (lf 62127843418129)) (lf 2023543)) (node (node (lf 14295408787) (lf 10200875032) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 91268592222216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777865) (lf 8707664936990316838954) (lf 1777865) (lf 1777865)) (lf 3408159)) (node (node (lf 104464276177038) (lf 116558836432926) (lf 104464276177038) (lf 104464276177038)) (node (lf 1441187619047702584) (lf 129751902421006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 127555295051826) (lf 15638241477) (lf 15638241477)) (lf 3178857))) (node (node (node (lf 73733) (lf 113262784528430) (lf 73733) (lf 73733)) (node (lf 130303739125925) (lf 15033172014) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315529805) (lf 103366038880306) (lf 7315529805) (lf 7315529805)) (lf 140203773485263)) (node (node (lf 43432789811215) (lf 86871082516496) (lf 43432789811215) (lf 43432789811215)) (node (lf 133052920774802) (lf 116561923440716) (lf 133052920774802) (lf 133052920774802)) (node (lf 132505178579089) (lf 8707709969688055742500) (lf 132505178579089) (lf 132505178579089)) (lf 16443449529)) (node (node (lf 10671546503) (lf 7822284261949826400280) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 8560117987306438590472) (lf 105565532897432) (lf 105565532897432)) (node (lf 137453719077018) (lf 129753781469226) (lf 137453719077018) (lf 137453719077018)) (lf 3309867)) (node (node (lf 1368103) (lf 12214255656) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 6936714443421567451156) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 129754720993336) (lf 15638257831) (lf 15638257831)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 1597498) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994343) (lf 131953610063926) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 134153036005436) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 62129722695729)) (node (node (lf 927828394321764486) (lf 9664151568) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7852204053) (lf 139654083887216) (lf 7852204053) (lf 7852204053)) (node (lf 1098999269854716100) (lf 6789194543922755797030) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1720444884563640382)) (node (node (lf 119309428007061) (lf 123155503644696) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356244535) (lf 96766553096206) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556769360) (lf 8560145030894435418160) (lf 193520556769360) (lf 193520556769360)) (lf 3506491)) (node (node (lf 57727649128487) (lf 14227767336) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 101165002326036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145189) (lf 134153170223166) (lf 16175145189) (lf 16175145189)) (lf 10939924496))) (node (node (node (lf 79790579942186610048679940) (lf 1144024269602144328) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695688749) (lf 1144046255204073530) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 6272640672762163413028) (lf 1712209) (lf 1712209)) (lf 1085498367919587536)) (node (node (lf 114910844559497) (lf 113259361976336) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957911) (lf 104462731952136) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630359) (lf 107763280150566) (lf 1630359) (lf 1630359)) (lf 3293449)) (node (node (lf 12617728148) (lf 7084369466302363254814) (lf 12617728148) (lf 12617728148)) (node (lf 34638307647519) (lf 96766553096206) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 7010591508201761865778) (lf 1892515) (lf 1892515)) (lf 3457359)) (node (node (lf 90068884478223274941366282) (lf 100059450884142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485861384) (lf 114360215797796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15772246187) (lf 1144003925751349272)))) (node (node (node (node (lf 1597573) (lf 1597480) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 927853678659469358) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 134151828045866) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1957999)) (node (node (lf 11476885643) (lf 16107724912) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607889) (lf 9372026958916594040896) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192721) (lf 6789203550022498926628) (lf 62128917192721) (lf 62128917192721)) (lf 2023655)) (node (node (lf 14295408773) (lf 918817891967942680) (lf 14295408773) (lf 14295408773)) (node (lf 3825655833) (lf 93467615510536) (lf 3825655833) (lf 3825655833)) (node (lf 1007709) (lf 101166478721066) (lf 1007709) (lf 1007709)) (lf 3522847)) (node (node (lf 352291) (lf 11543085096) (lf 352291) (lf 352291)) (node (lf 106115691421881) (lf 91269397528596) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676901) (lf 134152364916786) (lf 15906676901) (lf 15906676901)) (lf 3178861))) (node (node (node (lf 303109) (lf 1335342) (lf 303109) (lf 303109)) (node (lf 130304812916909) (lf 864791188308705334) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323595) (lf 134152364916786) (lf 130306155323595) (lf 130306155323595)) (lf 1080995317913796814)) (node (node (lf 81605370723237347941498886) (lf 900799095143464976) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7852204083) (lf 8855392031758801862734) (lf 7852204083) (lf 7852204083)) (node (lf 8855378520966094717072) (lf 8707718976887310499876) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 135256306548920)) (node (node (lf 1253401) (lf 7600959361861928157208) (lf 1253401) (lf 1253401)) (node (lf 94902964506261946789871642) (lf 8781505937789120135176) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820749) (lf 7010564485504485965872) (lf 6241820749) (lf 6241820749)) (lf 3211569)) (node (node (lf 127005875298439) (lf 139646432919592) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 8560036929110215540756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 107764756545596) (lf 16577781927) (lf 16577781927)) (lf 3441023))) (node (node (node (lf 13355786375) (lf 1008913531800387648) (lf 13355786375) (lf 13355786375)) (node (lf 61027123601455) (lf 1080969471201902650) (lf 61027123601455) (lf 61027123601455)) (node (lf 12322920480632667160590) (lf 134153170223166) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 13577312605488242360368)) (node (node (lf 3288473615) (lf 105562780467216) (lf 3288473615) (lf 3288473615)) (node (lf 7852040213) (lf 6493893499862860808200) (lf 7852040213) (lf 7852040213)) (node (lf 1098999269653250196) (lf 96768163708966) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310388927)) (node (node (lf 7969822186296669536392) (lf 86865311236126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356211759) (lf 1163278) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101264080) (lf 104465416306736) (lf 15101264080) (lf 15101264080)) (lf 3440961)) (node (node (lf 31339370061861) (lf 17046683688) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 114359142055956) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 130855037943876) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 107212584583192))) (node (node (node (lf 110510650499207) (lf 13691543628) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416622097) (lf 8265042170506912530496) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523155985) (lf 8560036937906308562980) (lf 44535523155985) (lf 44535523155985)) (lf 1085498367650955440)) (node (node (lf 114361021636750) (lf 131951059927056) (lf 114361021636750) (lf 114361021636750)) (node (lf 135802505339063) (lf 6125057697579801018376) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 129753513033766) (lf 6510288981) (lf 6510288981)) (lf 3326221)) (node (node (lf 120958896783508) (lf 10603675678) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691372703) (lf 8781478919489890746382) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 9002839868166017318962) (lf 1990851) (lf 1990851)) (lf 3473749)) (node (node (lf 1053936882281627786) (lf 12214255662) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035271) (lf 1343524) (lf 128107132035271) (lf 128107132035271)) (lf 110016382146554406048989228) (lf 819744752982736926)))) (node (node (node (node (lf 1597575) (lf 107214597963822) (lf 1597575) (lf 1597575)) (node (lf 4094009381) (lf 1008919572671741998) (lf 4094009381) (lf 4094009381)) (node (lf 13758980235) (lf 104465416306736) (lf 13758980235) (lf 13758980235)) (lf 69826438094895)) (node (node (lf 1206988890464927748) (lf 684626311284719632) (lf 1206988890464927748) (lf 1206988890464927748)) (node (lf 1080969475564863632) (lf 8265060189303468556360) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178595529) (lf 9002812838871671652388) (lf 132505178595529) (lf 132505178595529)) (lf 17114783975)) (node (node (lf 3691192343) (lf 100065759117336) (lf 3691192343) (lf 3691192343)) (node (lf 4362543145) (lf 7231916385199915925512) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 8707718980185845383210) (lf 1007643) (lf 1007643)) (lf 3309861)) (node (node (lf 1400995) (lf 109955994992680) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 103364025614356) (lf 106115624304824) (lf 106115624304824)) (node (lf 9003074085041038983332) (lf 7674728341350577111096) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 900827140072210486) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 105565330604086) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960662733) (lf 114361557975096) (lf 130306960662733) (lf 130306960662733)) (lf 1974385)) (node (node (lf 113809185431687) (lf 9664004112) (lf 113809185431687) (lf 113809185431687)) (node (lf 3422855189) (lf 131955220676686) (lf 3422855189) (lf 3422855189)) (node (lf 1744981) (lf 127554355527716) (lf 1744981) (lf 1744981)) (lf 8523833403)) (node (node (lf 10330573028832560988180) (lf 8265060162915189489688) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 127552476479496) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 97868346441776) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 1035927981061849222) (lf 12885426216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 6789203541226405904404) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129453998121) (lf 7674728344649111994430) (lf 62129453998121) (lf 62129453998121)) (lf 878285499884830736))) (node (node (node (lf 11208417415) (lf 1144021520621748288) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 13690830906) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 1704016) (lf 113813078204559) (lf 113813078204559)) (lf 132507192107185)) (node (node (lf 3288473609) (lf 8855337954478412857360) (lf 3288473609) (lf 3288473609)) (node (lf 31339772796967) (lf 8781289765007005958152) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 97867675353126) (lf 974919) (lf 974919)) (lf 140204243271870)) (node (node (lf 3959676955) (lf 94568603549726) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956079) (lf 7010510423617259749390) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 8560226095687728234544) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 57728185999397) (lf 105564659515436) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 134150351650836) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 130855843250256) (lf 16040960235) (lf 16040960235)) (lf 878307490654584856))) (node (node (node (lf 684626317392527492) (lf 13825761358) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35737416605713) (lf 8265060184905422045248) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192783) (lf 6936741473815424745508) (lf 62128917192783) (lf 62128917192783)) (lf 16443662515)) (node (node (lf 12013707411) (lf 7526983234382605828120) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 8560027915313891016712) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 6789194546121779052586) (lf 6510288921) (lf 6510288921)) (lf 3457297)) (node (node (lf 1288063580369010710) (lf 7600959365160463040542) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105565935550622) (lf 104463134605326) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315726437) (lf 104465550524466) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 26941055131685) (lf 475182) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 101166210285606) (lf 128107132035269) (lf 128107132035269)) (lf 132507057873101) (lf 900827138461597726))))) (node (node (node (node (node (lf 90117) (lf 13087522846) (lf 90117) (lf 90117)) (node (lf 3020251173) (lf 12885426222) (lf 3020251173) (lf 3020251173)) (node (lf 128107668971721) (lf 97867943788586) (lf 128107668971721) (lf 128107668971721)) (lf 130307497500845)) (node (node (lf 900803498022609028) (lf 14228676692) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 62125695639569) (lf 113262583201856) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535388905489) (lf 6567833613938326896676) (lf 44535388905489) (lf 44535388905489)) (lf 16443662549)) (node (node (lf 5704458261) (lf 819738698689347608) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 6789149491433807593480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 96768432144426) (lf 14564368537) (lf 14564368537)) (lf 3490073)) (node (node (lf 87421510402190) (lf 8265069173412979130398) (lf 87421510402190) (lf 87421510402190)) (node (lf 139650796011678) (lf 114358739402766) (lf 139650796011678) (lf 139650796011678)) (node (lf 6778560549) (lf 114361155321906) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 1597587) (lf 109964249595950) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 14227767342) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 134152230699056) (lf 1679437) (lf 1679437)) (lf 132507192090831)) (node (node (lf 1207006484530069508) (lf 83572547584016) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 100067571941522) (lf 139651399532616) (lf 100067571941522) (lf 100067571941522)) (node (lf 132505178579145) (lf 8707691955289546227748) (lf 132505178579145) (lf 132505178579145)) (lf 16577798329)) (node (node (lf 12282175639) (lf 10201022488) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 8560090965708674318344) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 114360618450986) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 125355869642914) (lf 139646432821288) (lf 125355869642914) (lf 125355869642914)) (node (lf 1614019) (lf 1212436) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8781695115361749106744) (lf 16040927463) (lf 16040927463)) (lf 3449251))) (node (node (node (lf 882795696851320965) (lf 1144021519950659638) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 34637904994347) (lf 116560447045686) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062970472298815684) (lf 114361826410556) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 62129856913457)) (node (node (lf 7600770206283894702214) (lf 1080943082922688528) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852236857) (lf 139652204838996) (lf 7852236857) (lf 7852236857)) (node (lf 119311307415701) (lf 6567806593440074252326) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884832141422)) (node (node (lf 101715094462613) (lf 113259898847256) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 81373390077966) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 101166881374256) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506487)) (node (node (lf 57727112241189) (lf 13690830888) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 7010591491709087449108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145191) (lf 8781713133058793504830) (lf 16175145191) (lf 16175145191)) (lf 900827137522073616))) (node (node (node (lf 40133852274697) (lf 1080973874818842696) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943850287122137102) (lf 15033172026) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071971074416656526) (lf 1933420) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507057856689)) (node (node (lf 97316511015049) (lf 112159850332176) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407757334) (lf 93467615510536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 8560145025396877279270) (lf 2023641) (lf 2023641)) (lf 3547567)) (node (node (lf 10671579275) (lf 10603577374) (lf 10671579275) (lf 10671579275)) (node (lf 34638576082975) (lf 93468018163726) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 130853695766576) (lf 1925351) (lf 1925351)) (lf 3457357)) (node (node (lf 57728185999369) (lf 123156845821996) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 101166076067876) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 130857722298476) (lf 16040943819) (lf 16040943819)) (lf 1080971123154092056)))) (node (node (node (node (lf 1138821) (lf 107214597963816) (lf 1138821) (lf 1138821)) (node (lf 7315234859) (lf 1008916274136809518) (lf 7315234859) (lf 7315234859)) (node (lf 8560226109437932765320) (lf 127554758180906) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080994218401956012)) (node (node (lf 2885804043) (lf 15033983072) (lf 2885804043) (lf 2885804043)) (node (lf 106114751766673) (lf 123158187999296) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 8707655926492527198244) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631)) (node (node (lf 10268876933) (lf 94568200896536) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 6494019600652427411464) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 8781451913285289263146) (lf 14564270233) (lf 14564270233)) (lf 3440927)) (node (node (lf 855771350710796430) (lf 123155906297886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702576) (lf 130851414065166) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 9003074055346641010738) (lf 15638241445) (lf 15638241445)) (lf 3211625))) (node (node (node (lf 2483101701) (lf 123156241842222) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884139) (lf 1144037459110920238) (lf 130304812884139) (lf 130304812884139)) (node (lf 59929625468997) (lf 104465550524466) (lf 59929625468997) (lf 59929625468997)) (lf 140203773452495)) (node (node (lf 43433863553039) (lf 9371657637358869921808) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094107699) (lf 8855446073854818779212) (lf 4094107699) (lf 4094107699)) (node (lf 132505178546321) (lf 9002857874867945439268) (lf 132505178546321) (lf 132505178546321)) (lf 15638143161)) (node (node (lf 12282224791) (lf 8265006119719660945432) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399027) (lf 101164197019656) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810525) (lf 130853293113386) (lf 1810525) (lf 1810525)) (lf 3326251)) (node (node (lf 30239724216359) (lf 1144014369366392872) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 7010501419716539875348) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 130854232637496) (lf 16577847527) (lf 16577847527)) (lf 3359103))) (node (node (node (lf 9597689991) (lf 900827140743299136) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322785372643846045710) (lf 1540156) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 62129722499121)) (node (node (lf 927828394254614662) (lf 7379562399781945344016) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4093943829) (lf 6051171642093026263048) (lf 4093943829) (lf 4093943829)) (node (lf 990910679573102740) (lf 7010555472807673069606) (lf 990910679573102740) (lf 990910679573102740)) (lf 14093884496544902529086)) (node (node (lf 828746454143238280) (lf 131951596797976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356244527) (lf 97866064740366) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709823844560) (lf 8707718983484380266544) (lf 123709823844560) (lf 123709823844560)) (lf 3350935)) (node (node (lf 31338833174537) (lf 1080987063388209192) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 9002857866071852417044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 114362363281476) (lf 132506789388489) (lf 132506789388489)) (lf 13087408144))) (node (node (node (lf 79791760605864921497911300) (lf 927853686511222860) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416622121) (lf 17046683706) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 6494001601647080685604) (lf 44535523156041) (lf 44535523156041)) (lf 1085498367919587504)) (node (node (lf 96766755192968) (lf 116557896908816) (lf 96766755192968) (lf 96766755192968)) (node (lf 135802102669491) (lf 114358336749576) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023575) (lf 114360350015526) (lf 2023575) (lf 2023575)) (lf 3178765)) (node (node (lf 14765211796) (lf 100066161770526) (lf 14765211796) (lf 14765211796)) (node (lf 69823216672815) (lf 8781451897892126474254) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 7674674294856513683506) (lf 1990891) (lf 1990891)) (lf 3539279)) (node (node (lf 129204227498123) (lf 864791188308672558) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614661) (lf 127554355527716) (lf 114912455614661) (lf 114912455614661)) (lf 1941613) (lf 1144021517937393688)))) (node (node (node (node (lf 1138823) (lf 11544059948) (lf 1138823) (lf 1138823)) (node (lf 4094042157) (lf 1008918473160097838) (lf 4094042157) (lf 4094042157)) (node (lf 5302231115) (lf 1392682) (lf 5302231115) (lf 5302231115)) (lf 69826572574799)) (node (node (lf 13624500363) (lf 1144046259834699888) (lf 13624500363) (lf 13624500363)) (node (lf 105564995944592) (lf 139650862661696) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 6936777502612443775012) (lf 114912858317001) (lf 114912858317001)) (lf 2023607)) (node (node (lf 954846693886673028) (lf 1008889885857529880) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558569) (lf 6567833598545164107784) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 8707709972986590625834) (lf 761883) (lf 761883)) (lf 3178789)) (node (node (lf 417827) (lf 100059182383144) (lf 417827) (lf 417827)) (node (lf 106115691421873) (lf 93468420816916) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547845) (lf 9002857885863061717048) (lf 16443547845) (lf 16443547845)) (lf 3244397))) (node (node (node (lf 565253) (lf 1597486) (lf 565253) (lf 565253)) (node (lf 130304812884133) (lf 1008906378532044854) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 1458226) (lf 130305886871749) (lf 130305886871749)) (lf 1144046262788374734)) (node (node (lf 87420906365067) (lf 918813493921382416) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094058533) (lf 9371900865823608832078) (lf 4094058533) (lf 4094058533)) (node (lf 8855446076609906966672) (lf 104464611000356) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1108019664322756792)) (node (node (lf 31337759285257) (lf 8855337958876459368472) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 104462731952136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305045) (lf 8560090987698906873904) (lf 15101305045) (lf 15101305045)) (lf 3244337)) (node (node (lf 100066766635142) (lf 900825483422728232) (lf 100066766635142) (lf 100066766635142)) (node (lf 117111747322053) (lf 91269397528596) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 8707800054874742849596) (lf 15503777959) (lf 15503777959)) (lf 3473791))) (node (node (node (lf 10134610055) (lf 1080971125838446656) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 12885426234) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967751) (lf 1556542) (lf 131405666967751) (lf 131405666967751)) (lf 13577312604388730732592)) (node (node (lf 5435957263) (lf 9371810759746200797200) (lf 5435957263) (lf 5435957263)) (node (lf 11363464596172407341076) (lf 6567680476157833232392) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 729159) (lf 6789203551122010554406) (lf 729159) (lf 729159)) (lf 140204511772910)) (node (node (lf 972878684850667656) (lf 864777994169024542) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356211743) (lf 6125057700878335901710) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 7674728336952530599984) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 26940786647049) (lf 11543101484) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 127553281785876) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 134153572876356) (lf 7449976939) (lf 7449976939)) (lf 878296495538143256))) (node (node (node (lf 110511187370119) (lf 13691805772) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446959) (lf 8855337980866691924032) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 91270471270436) (lf 53331750412361) (lf 53331750412361)) (lf 1085497268139327664)) (node (node (lf 114361021636744) (lf 139647641436176) (lf 114361021636744) (lf 114361021636744)) (node (lf 101717107859607) (lf 6493992579054663139336) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 130853024677926) (lf 5973385289) (lf 5973385289)) (lf 3293455)) (node (node (lf 14765490324) (lf 1144001175226892318) (lf 14765490324) (lf 14765490324)) (node (lf 140200686117047) (lf 103363622961166) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990819) (lf 101167015591986) (lf 1990819) (lf 1990819)) (lf 3490133)) (node (node (lf 1053936882281627786) (lf 105557411708974) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 93469628776486) (lf 114912455614601) (lf 114912455614601)) (lf 13429734148749316948012) (lf 878301993499017246)))) (node (node (node (node (lf 1204363) (lf 10939220014) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 1080977167783411758) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772278987) (lf 107763951239216) (lf 15772278987) (lf 15772278987)) (lf 110620845065368920025317422)) (node (node (lf 1207006482650972164) (lf 7084234350616960499728) (lf 1207006482650972164) (lf 1207006482650972164)) (node (lf 131954281685136) (lf 8855355999663247949896) (lf 131954281685136) (lf 131954281685136)) (node (lf 114912858284177) (lf 97867541135396) (lf 114912858284177) (lf 114912858284177)) (lf 17114783927)) (node (node (lf 3691241495) (lf 864774695634288664) (lf 3691241495) (lf 3691241495)) (node (lf 4362543129) (lf 8560081958509419560968) (lf 4362543129) (lf 4362543129)) (node (lf 1558312547454107674) (lf 104465013653546) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 3326245)) (node (node (lf 1466531) (lf 112155286683688) (lf 1466531) (lf 1466531)) (node (lf 106115624304816) (lf 114359142055956) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892455) (lf 8560172056890246201400) (lf 1892455) (lf 1892455)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 918841538581725238) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877965025450) (lf 9371810780636921724982) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 990906280989769924) (lf 127555697705016) (lf 990906280989769924) (lf 990906280989769924)) (lf 62129856946281)) (node (node (lf 113810124972175) (lf 94567664025616) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852154917) (lf 139651802185806) (lf 7852154917) (lf 7852154917)) (node (lf 64327135043605) (lf 9003074047650059616292) (lf 64327135043605) (lf 64327135043605)) (lf 17114816755)) (node (node (lf 84628054252196339615170568) (lf 8855355973274968883224) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575931) (lf 129751499767816) (lf 4362575931) (lf 4362575931)) (node (lf 1810645) (lf 6936804530807277813808) (lf 1810645) (lf 1810645)) (lf 3359031)) (node (node (lf 1035927981061849222) (lf 13422362664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 7010564470111323176980) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960349040680) (lf 114361960628286) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 878288798419763216))) (node (node (node (lf 13356032135) (lf 918844288233209928) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743823) (lf 13825065018) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717199) (lf 129757942218856) (lf 131405532717199) (lf 131405532717199)) (lf 132507192074449)) (node (node (lf 5435957257) (lf 109960827043856) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 9002650693891923230728) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 7231952430489609371686) (lf 581655) (lf 581655)) (lf 1148555360443678910)) (node (node (lf 1302683) (lf 819741997224280094) (lf 1302683) (lf 1302683)) (node (lf 69823350956063) (lf 8781397854696597929998) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 114361021104176) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 57727112224777) (lf 109962706092076) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 91270471270436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 134154378182736) (lf 16846266603) (lf 16846266603)) (lf 900827138058944536))) (node (node (node (lf 7379382255801213173892) (lf 13826023502) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446957) (lf 112163071557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412305) (lf 7010528450110397169700) (lf 53331750412305) (lf 53331750412305)) (lf 16577880243)) (node (node (lf 12013723795) (lf 7822131139562495524888) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 90169080578056) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 6936768498711723900970) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 1288063580369010702) (lf 8265042151815214858270) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 139650863194294) (lf 7674728318260832927758) (lf 139650863194294) (lf 139650863194294)) (node (lf 7047258181) (lf 8560172053591711318066) (lf 7047258181) (lf 7047258181)) (lf 3375457)) (node (node (lf 33538393350187) (lf 139646432919598) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455598217) (lf 127554489745446) (lf 114912455598217) (lf 114912455598217)) (lf 132507057873069) (lf 918841536971112478))))) (node (node (node (node (node (lf 90119) (lf 1144021518340046878) (lf 90119) (lf 90119)) (node (lf 59926403964965) (lf 1144019866924613678) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 101166478721066) (lf 128107132035209) (lf 128107132035209)) (lf 1080994218402152652)) (node (node (lf 1138699) (lf 1144030866671910996) (lf 1138699) (lf 1138699)) (node (lf 62126769446929) (lf 116561118134336) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 6789194542823244169252) (lf 62128917192781) (lf 62128917192781)) (lf 16443547861)) (node (node (lf 10268876947) (lf 864774695634141208) (lf 10268876947) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 7010510420318724866056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843417) (lf 6936777505910978658346) (lf 1843417) (lf 1843417)) (lf 3522841)) (node (node (lf 104464276209814) (lf 8855364983772758523934) (lf 104464276209814) (lf 104464276209814)) (node (lf 1581121) (lf 8781695092272004923406) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 8781695112063214223410) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 112163272884270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 1144030862041055278) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 1441840) (lf 59928820162629) (lf 59928820162629)) (lf 140203907735783)) (node (node (lf 1171471) (lf 711647908646338576) (lf 1171471) (lf 1171471)) (node (lf 133053122240674) (lf 8265069198701746569292) (lf 133053122240674) (lf 133053122240674)) (node (lf 114912724066449) (lf 9002839860469435924516) (lf 114912724066449) (lf 114912724066449)) (lf 16443580633)) (node (node (lf 10671546515) (lf 7379562404179991855128) (lf 10671546515) (lf 10671546515)) (node (lf 12416639129) (lf 97865662087176) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 9003056036550084984874) (lf 1663131) (lf 1663131)) (lf 3162411)) (node (node (lf 125355399856260) (lf 100059450884136) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630403) (lf 6567779561946705330196) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 9003056044246666379320) (lf 16577798375) (lf 16577798375)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 131954482479162) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349391) (lf 123157516910646) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806791) (lf 127555966140476) (lf 61028331806791) (lf 61028331806791)) (lf 62129856716849)) (node (node (lf 927820697673220230) (lf 9664053264) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825508373) (lf 131956428636256) (lf 3825508373) (lf 3825508373)) (node (lf 134704738771093) (lf 8560054953404329705510) (lf 134704738771093) (lf 134704738771093)) (lf 1720444884832141374)) (node (node (lf 101715094462601) (lf 116558433779736) (lf 101715094462601) (lf 101715094462601)) (node (lf 12886450348) (lf 90169483231246) (lf 12886450348) (lf 12886450348)) (node (lf 193520556802136) (lf 8707709976285125509168) (lf 193520556802136) (lf 193520556802136)) (lf 3359035)) (node (node (lf 31339370061863) (lf 1008919572671741992) (lf 31339370061863) (lf 31339370061863)) (node (lf 7822338331541218279556) (lf 8707691946493453205524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789404873) (lf 129755123646526) (lf 132506789404873) (lf 132506789404873)) (lf 1008913528579162128))) (node (node (node (lf 40134926016521) (lf 13423108168) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 1144037459110920250) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 1949806) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507057660081)) (node (node (lf 114908697059465) (lf 8265069165716397735952) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091763) (lf 96766150443016) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777815) (lf 104464745218086) (lf 1777815) (lf 1777815)) (lf 3178761)) (node (node (lf 12684845205) (lf 1144001175226794014) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705583) (lf 7010555459613533536270) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990887) (lf 134152230699056) (lf 1990887) (lf 1990887)) (lf 3359055)) (node (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 103365099356196) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 134156257230956) (lf 16040943787) (lf 16040943787)) (lf 10939990040)))) (node (node (node (node (lf 1204357) (lf 112163272884264) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 1080973869248479278) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262138234951729288) (lf 129753781469226) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1067481769849749676)) (node (node (lf 11476787339) (lf 1144037463741677664) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 9371954901322555981888) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750363153) (lf 9002803831672416895012) (lf 53331750363153) (lf 53331750363153)) (lf 2023667)) (node (node (lf 14295441557) (lf 864774695634190360) (lf 14295441557) (lf 14295441557)) (node (lf 4362543159) (lf 7010528434717234380808) (lf 4362543159) (lf 4362543159)) (node (lf 1777817) (lf 97867943788586) (lf 1777817) (lf 1777817)) (lf 3473695)) (node (node (lf 303139) (lf 131951999451166) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 134149948997646) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 129754318340146) (lf 16443613413) (lf 16443613413)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 123158389325870) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 16107044910) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315497029) (lf 107764085456946) (lf 7315497029) (lf 7315497029)) (lf 9372026984762366017742)) (node (node (lf 43433863667727) (lf 79167924535312) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825623077) (lf 123158993305676) (lf 3825623077) (lf 3825623077)) (node (lf 8855446076609906966728) (lf 103365099356196) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 135256306680024)) (node (node (lf 12282159239) (lf 105563317338136) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 103363220307976) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 134151828045866) (lf 6510321749) (lf 6510321749)) (lf 3457327)) (node (node (lf 88859811084653856798556166) (lf 105557411708968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9002749779680795328532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 134152767569976) (lf 16040911047) (lf 16040911047)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 918841539252813888) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 954868679756480570) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920481182758551566) (lf 107764890763326) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 62129454063665)) (node (node (lf 1187857) (lf 7600923328666862616592) (lf 1187857) (lf 1187857)) (node (lf 7852236837) (lf 6124958618387998687240) (lf 7852236837) (lf 7852236837)) (node (lf 1098999269854716052) (lf 8560081975002093977638) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 140204578889919)) (node (node (lf 972861642219094152) (lf 139648178307096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244511) (lf 103363622961166) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101296856) (lf 8781505959779352690736) (lf 15101296856) (lf 15101296856)) (lf 3375425)) (node (node (lf 57728185999399) (lf 15033172008) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 104463537258516) (lf 5302198343) (lf 5302198343)) (node (lf 15638241481) (lf 127556503011396) (lf 15638241481) (lf 15638241481)) (lf 1144021517400522768))) (node (node (node (lf 79791760605869319544422404) (lf 1008918479804039244) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189333009) (lf 7527172407557188288576) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412365) (lf 6789149506826970382372) (lf 53331750412365) (lf 53331750412365)) (lf 8892402629997261095088)) (node (node (lf 114358941237384) (lf 8855446040869469945872) (lf 114358941237384) (lf 114358941237384)) (node (lf 105015777091751) (lf 129751499767816) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254427353238) (lf 9003056034351061729318) (lf 135254427353238) (lf 135254427353238)) (lf 3244301)) (node (node (lf 120958896783508) (lf 9371765731446508404766) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216672799) (lf 97866064740366) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 8560118010396182773810) (lf 1925315) (lf 1925315)) (lf 3375445)) (node (node (lf 94569476931722) (lf 900819985864507438) (lf 94569476931722) (lf 94569476931722)) (node (lf 128106595147973) (lf 129753378816036) (lf 128106595147973) (lf 128106595147973)) (lf 62129722466349) (lf 878296495940796446)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 13690830894) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 97868346441776) (lf 13893214411) (lf 13893214411)) (lf 69826572574767)) (node (node (lf 909820593553129611) (lf 17046986878) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131954281685164) (lf 7600977402648716738632) (lf 131954281685164) (lf 131954281685164)) (node (lf 132505178595533) (lf 7010564478907416199204) (lf 132505178595533) (lf 132505178595533)) (lf 17114783987)) (node (node (lf 1237015) (lf 10200924184) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 6789194527430081380360) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 103365502009386) (lf 1007691) (lf 1007691)) (lf 3195173)) (node (node (lf 1351843) (lf 3892690984) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 97866467393556) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547813) (lf 103366441533496) (lf 16443547813) (lf 16443547813)) (lf 3309933))) (node (node (node (lf 4630814725) (lf 139651063988270) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580123812) (lf 12214288438) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301381) (lf 103366441533496) (lf 121510062301381) (lf 121510062301381)) (lf 1144046262788341966)) (node (node (lf 113809185431691) (lf 927820693310341136) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094058517) (lf 8855446074954330406990) (lf 4094058517) (lf 4094058517)) (node (lf 8855446076609906933904) (lf 107763145932836) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 135255501242552)) (node (node (lf 10330428896601853558792) (lf 109961363914776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 107761266884616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 8707664940288851722288) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 126456052375714) (lf 1008911876090232872) (lf 126456052375714) (lf 126456052375714)) (node (lf 125907840344261) (lf 93468420816916) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 114361826410556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506559))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (node (lf 34637770743847) (lf 1144019866924613690) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858267791) (lf 129755526299716) (lf 114912858267791) (lf 114912858267791)) (lf 132507192107241)) (node (node (lf 26939175854089) (lf 7527172381168909221904) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716799950966112276) (lf 6789041405042750504968) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 974937) (lf 8560090982201348735014) (lf 974937) (lf 974937)) (lf 140204511772862)) (node (node (lf 972878684850651272) (lf 10603528222) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823350956087) (lf 6272631653468280750094) (lf 69823350956087) (lf 69823350956087)) (node (lf 876645) (lf 8560172052492199690288) (lf 876645) (lf 876645)) (lf 3522881)) (node (node (lf 57727649128485) (lf 100067101294636) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 129752305074196) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 127557308317776) (lf 7315742763) (lf 7315742763)) (lf 107212584632344))) (node (node (node (lf 84122371432581) (lf 1144026468625399884) (lf 84122371432581) (lf 84122371432581)) (node (lf 62125695688721) (lf 109964048269376) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434569) (lf 6494019616045590200356) (lf 62127843434569) (lf 62127843434569)) (lf 16577896691)) (node (node (lf 3422724115) (lf 7084261376612771282968) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 7010501413119470108680) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 134151559610406) (lf 5973385241) (lf 5973385241)) (lf 3326223)) (node (node (lf 1302559) (lf 105563719991326) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 8560145012202737745934) (lf 140200686117023) (lf 140200686117023)) (node (lf 8929278100447367282850) (lf 9002857882564526833714) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 128654337392778) (lf 116553870164014) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595147913) (lf 96768163708966) (lf 128106595147913) (lf 128106595147913)) (lf 13429720636300764741676) (lf 864780749256523806)))) (node (node (node (node (lf 1335435) (lf 13086703662) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 13825065006) (lf 7315234853) (lf 7315234853)) (node (lf 13893197963) (lf 114361021104176) (lf 13893197963) (lf 13893197963)) (lf 110621361578709332567638062)) (node (node (lf 9887797121270329458692) (lf 7526956208386795044880) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 1080969475564863632) (lf 8265069196502723313736) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353743) (lf 6936804524210208047140) (lf 132506252353743) (lf 132506252353743)) (lf 16577781943)) (node (node (lf 10268893331) (lf 900803493190123544) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 8781442887394336833544) (lf 3825541145) (lf 3825541145)) (node (lf 1810635) (lf 8560172049193664806954) (lf 1810635) (lf 1810635)) (lf 3162407)) (node (node (lf 3020234789) (lf 123151745138728) (lf 3020234789) (lf 3020234789)) (node (lf 106115624272048) (lf 127553281785876) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449944167) (lf 107764488110136) (lf 7449944167) (lf 7449944167)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 1008913531129298998) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 109963377180726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062963875027697860) (lf 134152767569976) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 62129856946257)) (node (node (lf 113810124955787) (lf 864770297587679248) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852154901) (lf 123159530176596) (lf 7852154901) (lf 7852154901)) (node (lf 12544308438262711230532) (lf 129753378816036) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 17114816747)) (node (node (lf 10330573028832560988168) (lf 112160387203096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738222026797) (lf 130851011411976) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810637) (lf 7010591507102250238000) (lf 1810637) (lf 1810637)) (lf 3408183)) (node (node (lf 26940786663461) (lf 927853678659469352) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907571875973) (lf 9002812830075578630164) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807456308923179341512744) (lf 8707908142365311565886) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 107212047761424))) (node (node (node (lf 7305658333200028598407) (lf 927851487487967304) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 1008922871206674490) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532684431) (lf 134155988795496) (lf 131405532684431) (lf 131405532684431)) (lf 132507192074417)) (node (node (lf 5436219409) (lf 7600977371862391160848) (lf 5436219409) (lf 5436219409)) (node (lf 93694038668630720082395158) (lf 6124985639985762959368) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974871) (lf 8560118003799113007142) (lf 974871) (lf 974871)) (lf 3227907)) (node (node (lf 1269907) (lf 86865311285278) (lf 1269907) (lf 1269907)) (node (lf 34638576148527) (lf 91268994875406) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 9003056039848619868208) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 31339370061833) (lf 112161729380396) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 93469494558756) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 129757942218856) (lf 15906726091) (lf 15906726091)) (lf 918841536568459288))) (node (node (node (lf 900799099506311300) (lf 1008922877850550356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695672337) (lf 9371864829330008408128) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434513) (lf 8707628904894762926116) (lf 62127843434513) (lf 62127843434513)) (lf 16846315699)) (node (node (lf 12013756563) (lf 8264852997332330070040) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 6272640657369000624136) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 7010555475006696325162) (lf 15101272277) (lf 15101272277)) (lf 3375385)) (node (node (lf 1288063580368977934) (lf 8855337962174994251806) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1144019871287656606) (lf 8781532962685419290638) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047258149) (lf 107764085456946) (lf 7047258149) (lf 7047258149)) (lf 3408225)) (node (node (lf 3288703019) (lf 918839882200645678) (lf 3288703019) (lf 3288703019)) (node (lf 128107668906181) (lf 130853024677926) (lf 128107668906181) (lf 128107668906181)) (lf 130307900154029) (lf 1008913529518686238))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939121704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094009387) (lf 918844280247222318) (lf 4094009387) (lf 4094009387)) (node (lf 8560262142083443769540) (lf 103365502009386) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080994218402152620)) (node (node (lf 122891) (lf 1080987068958376032) (lf 122891) (lf 122891)) (node (lf 91880723694654925561987088) (lf 9371900858127027437632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395921) (lf 6936768495413189017636) (lf 53331750395921) (lf 53331750395921)) (lf 134706416615636)) (node (node (lf 117108257235091) (lf 927825091356852248) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 8560036922513145774088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 8560090984400371990570) (lf 15101272217) (lf 15101272217)) (lf 3359007)) (node (node (lf 104464276209806) (lf 113260301500446) (lf 104464276209806) (lf 104464276209806)) (node (lf 11806208975238779568176) (lf 127552879132686) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 9003056040948131495986) (lf 16443580645) (lf 16443580645)) (lf 3539297))) (node (node (node (lf 1089541) (lf 113260637044782) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 1080987063388209198) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 101167015591986) (lf 5436448837) (lf 5436448837)) (lf 140203907735759)) (node (node (lf 25840603766799) (lf 711647909048991760) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089971177395601554) (lf 8855365009061525962828) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085556881) (lf 101166076067876) (lf 123709085556881) (lf 123709085556881)) (lf 16443580601)) (node (node (lf 12282159251) (lf 7527136356769936703512) (lf 12282159251) (lf 12282159251)) (node (lf 12953526425) (lf 7674674271766769500168) (lf 12953526425) (lf 12953526425)) (node (lf 2056347) (lf 127554758180906) (lf 2056347) (lf 2056347)) (lf 3195179)) (node (node (lf 1026915284114751620) (lf 864791188308672552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 6789140490831622602772) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 127555697705016) (lf 15638257863) (lf 15638257863)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 1335354) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060971) (lf 9371954895824997842998) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 129754989428796) (lf 61028331806735) (lf 61028331806735)) (lf 62129722695761)) (node (node (lf 927828394321764490) (lf 100065222246416) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852204069) (lf 139653010145376) (lf 7852204069) (lf 7852204069)) (node (lf 134704470204565) (lf 93469628776486) (lf 134704470204565) (lf 134704470204565)) (lf 1720444884832075838)) (node (node (lf 101715094446217) (lf 8855446045267516456984) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 91268994875406) (lf 1564735) (lf 1564735)) (node (lf 193520556802128) (lf 103365904662576) (lf 193520556802128) (lf 193520556802128)) (lf 3391803)) (node (node (lf 26940786663433) (lf 13825065000) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 9002839851673342902292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 130854635290686) (lf 15638257865) (lf 15638257865)) (lf 1080971122617221136))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189365777) (lf 16107044922) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071970524325265550) (lf 1998964) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132506789224625)) (node (node (lf 114910844559503) (lf 8855364976076177129488) (lf 114910844559503) (lf 114910844559503)) (node (lf 101717107957927) (lf 101164197019656) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 8560172046994641551398) (lf 2023623) (lf 2023623)) (lf 3227913)) (node (node (lf 14832607381) (lf 819741997492781086) (lf 14832607381) (lf 14832607381)) (node (lf 69823216705567) (lf 8781442890692871716878) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 6936804531906789441586) (lf 1892547) (lf 1892547)) (lf 3408207)) (node (node (lf 32438747504683) (lf 139649520484396) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877768) (lf 104464611000356) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 134156391448686) (lf 16846250155) (lf 16846250155)) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 123158389325864) (lf 1335429) (lf 1335429)) (node (lf 3288703013) (lf 13422362670) (lf 3288703013) (lf 3288703013)) (node (lf 8560262142083443769480) (lf 130853293113386) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080994217999302828)) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833297) (lf 131954281152576) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 96768029491236) (lf 62127843385361) (lf 62127843385361)) (lf 2089207)) (node (node (lf 117108257235077) (lf 900803493190025240) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655849) (lf 8781415865796572561416) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 8560118005998136262698) (lf 761931) (lf 761931)) (lf 3490079)) (node (node (lf 319523) (lf 139648580960286) (lf 319523) (lf 319523)) (node (lf 1441187618913452080) (lf 90169885884436) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 130853829984306) (lf 15906676933) (lf 15906676933)) (lf 3342697))) (node (node (node (lf 172037) (lf 131954482479150) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 17046683694) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 127555295051826) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1144046262788374758)) (node (node (lf 81604190059559036492267526) (lf 864770297587630096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3825623061) (lf 139651667968076) (lf 3825623061) (lf 3825623061)) (node (lf 8265082710607389065360) (lf 8560145024297365651492) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 135256306679992)) (node (node (lf 6715326495144419672198) (lf 9371810764144247308312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 8560145008904202862600) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 6789203556619568693296) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 88859811120682653817520134) (lf 475176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 90169885884436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 104466221613116) (lf 16040911015) (lf 16040911015)) (lf 3408255))) (node (node (node (lf 11208302727) (lf 954870336271843392) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994319) (lf 1008911876090232890) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758518798) (lf 130854635290686) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 13577312605488510795824)) (node (node (lf 1140973577) (lf 8855301925681393827856) (lf 1140973577) (lf 1140973577)) (node (lf 7852236821) (lf 6272532570977943535624) (lf 7852236821) (lf 7852236821)) (node (lf 1098997070629994644) (lf 8781442903887011250214) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 140204578824383)) (node (node (lf 972878684850667668) (lf 86864505929758) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823350956091) (lf 130851414065166) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101296848) (lf 9002866888664269963312) (lf 15101296848) (lf 15101296848)) (lf 3408193)) (node (node (lf 57727112241161) (lf 16107044904) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 107762072190996) (lf 13893181639) (lf 13893181639)) (node (lf 16175145161) (lf 129755526299716) (lf 16175145161) (lf 16175145161)) (lf 878288798956634136))) (node (node (node (lf 84122371432583) (lf 1080976073842098252) (lf 84122371432583) (lf 84122371432583)) (node (lf 62125695688745) (lf 7600959383852160712768) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 7010510435711887654948) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919390896)) (node (node (lf 936845489248256136) (lf 123154966773776) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091735) (lf 1114120) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 127554489745446) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 14765490330) (lf 864777994169171998) (lf 14765490330) (lf 14765490330)) (node (lf 69823216607263) (lf 7010591488410552565774) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925283) (lf 8707691962986127622194) (lf 1925283) (lf 1925283)) (lf 3391829)) (node (node (lf 128654404575394) (lf 927841584031383598) (lf 128654404575394) (lf 128654404575394)) (node (lf 110514274869385) (lf 134151425392676) (lf 110514274869385) (lf 110514274869385)) (lf 13429734148749317144620) (lf 107212987285534)))) (node (node (node (node (lf 1335431) (lf 100066497314862) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 954876376337989678) (lf 7315267629) (lf 7315267629)) (node (lf 15772262603) (lf 101166881374256) (lf 15772262603) (lf 15772262603)) (lf 62129856700463)) (node (node (lf 5167751185) (lf 17047249022) (lf 5167751185) (lf 5167751185)) (node (lf 131953275011216) (lf 7822338331533634011208) (lf 131953275011216) (lf 131953275011216)) (node (lf 114912858316945) (lf 8707664933691781955620) (lf 114912858316945) (lf 114912858316945)) (lf 16577880247)) (node (node (lf 2080579607) (lf 7084369463003828371480) (lf 2080579607) (lf 2080579607)) (node (lf 31339772715033) (lf 7010555456314998652936) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 8560145027595900534826) (lf 614427) (lf 614427)) (lf 3227941)) (node (node (lf 1368227) (lf 105557411610664) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 101165002326036) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369543845) (lf 104465953177656) (lf 15369543845) (lf 15369543845)) (lf 3342701))) (node (node (node (lf 10000343173) (lf 878307492667850806) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 1144014369366425654) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 104465953177656) (lf 130306155323589) (lf 130306155323589)) (lf 1144045712696983758)) (node (node (lf 87420906365063) (lf 1080943082922639376) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852236851) (lf 123159127523406) (lf 7852236851) (lf 7852236851)) (node (lf 8855446076609772716176) (lf 114360215797796) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 134155989614776)) (node (node (lf 10330573011789929414664) (lf 7822338305145354944536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550600218) (lf 9003056017858387312648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843421) (lf 9002812845468741419056) (lf 1843421) (lf 1843421)) (lf 3391797)) (node (node (lf 126455045701766) (lf 1080969471201902632) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713432342661) (lf 96766955749396) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 127555966140476) (lf 1908841) (lf 1908841)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 13422362682) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 1605700) (lf 131405666967695) (lf 131405666967695)) (lf 132507192107217)) (node (node (lf 44533509398543) (lf 8265042144118633463824) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 7674485120582419595272) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 8781451911086266007590) (lf 729111) (lf 729111)) (lf 140204511707326)) (node (node (lf 1269787) (lf 1144001175226744862) (lf 1269787) (lf 1269787)) (node (lf 35738356146207) (lf 90169483231246) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 107763951239216) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 31338833158153) (lf 11543199788) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 130851816718356) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 129756331606096) (lf 7449960491) (lf 7449960491)) (lf 878301993096364056))) (node (node (node (lf 110511187435657) (lf 1008919579315667022) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055115281) (lf 7600977398250670227520) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523123217) (lf 6567806592340562624548) (lf 44535523123217) (lf 44535523123217)) (lf 16846332147)) (node (node (lf 10134659219) (lf 7379409281792660979736) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 7231862342004387381256) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 6567833617236861780010) (lf 6510288969) (lf 6510288969)) (lf 3375377)) (node (node (lf 1288046537603203086) (lf 9371810767442782191646) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 140200551833759) (lf 8781505941087655018510) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 103366038880306) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 1417261) (lf 123151745237038) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 97867675353126) (lf 119311039013061) (lf 119311039013061)) (lf 13429734148748914294828) (lf 878307491057238046)))) (node (node (node (node (lf 1597579) (lf 107215269134382) (lf 1597579) (lf 1597579)) (node (lf 7315365933) (lf 1008922871206674478) (lf 7315365933) (lf 7315365933)) (node (lf 15772246155) (lf 129754184122416) (lf 15772246155) (lf 15772246155)) (lf 110621361578709332299202606)) (node (node (lf 1207006484530069514) (lf 8264825971336519286800) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 1466419) (lf 8855365006862502707272) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 7010591500505180471332) (lf 123709085573265) (lf 123709085573265)) (lf 16577896681)) (node (node (lf 10671562903) (lf 918817891968040984) (lf 10671562903) (lf 10671562903)) (node (lf 35737953443865) (lf 9002803816279254106120) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 107763548586026) (lf 2056413) (lf 2056413)) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 131948911902760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115490054320) (lf 129752305074196) (lf 106115490054320) (lf 106115490054320)) (node (lf 7047274535) (lf 8560226100085774745656) (lf 7047274535) (lf 7047274535)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 12215148598) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965025444) (lf 112162400469046) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815690) (lf 1507384) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 62129856946225)) (node (node (lf 113810124955783) (lf 900799095143514128) (lf 113810124955783) (lf 113810124955783)) (node (lf 4094107685) (lf 9371954912317672259668) (lf 4094107685) (lf 4094107685)) (node (lf 12544200349672429617172) (lf 130852890460196) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 139654823035114)) (node (node (lf 10330573028832560971784) (lf 9371864807339775852568) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094124077) (lf 134149546344456) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 8560118009296671146032) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 31338833174565) (lf 954875276826345512) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 97866467393556) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960348811304) (lf 8781695118660283990078) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 878301992559493136))) (node (node (node (lf 1122313) (lf 954873085252239432) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 1080980466318344250) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071971074416656582) (lf 1900648) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132507191877809)) (node (node (lf 44533509398537) (lf 8265060158517142978576) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407855654) (lf 81372987424776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1540295949652901910) (lf 101166210285606) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3252619)) (node (node (lf 1269899) (lf 864777994169073694) (lf 1269899) (lf 1269899)) (node (lf 34638576148511) (lf 8560054940210190172174) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 127555160834096) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 57728186064937) (lf 113261241024556) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 96768029491236) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 130857453863016) (lf 15906726059) (lf 15906726059)) (lf 954870333587488792))) (node (node (node (lf 900803497552822404) (lf 1080980471888609364) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416572945) (lf 8265069192104676802624) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395977) (lf 9002776810074652622884) (lf 53331750395977) (lf 53331750395977)) (lf 1126035163149394098)) (node (node (lf 801725406134829203) (lf 86871619387416) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7010591510958326464662) (lf 6494001586253917896712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 8707655929791062081578) (lf 14564368585) (lf 14564368585)) (lf 3408153)) (node (node (lf 10551816850382935736334) (lf 109961766567966) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139650863194270) (lf 107761669537806) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693637) (lf 8560226096787239862322) (lf 7315693637) (lf 7315693637)) (lf 3440993)) (node (node (lf 59926672416811) (lf 1008911876090232878) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 1359910) (lf 119310502109321) (lf 119310502109321)) (lf 132507057823917) (lf 1080971123556745246))))))
set_option maxRecDepth 524288 in
private def p23779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10f23cec79f0f393d162728f4389d61ac27a0c6910b861ab279fc4ed0d5a173c1ed4f3d84d60d641c64f3b8e761dea171c1ab05c51cb63cf872c9e730d3408b8e9d87123a7475c4efd84e2029c77e838a9e6f0d9c7054f35882a14a2180c3f309d90bfe17f84eb0601382e70581789e6704340918503029d3cc60bc8f2f9d3a0e32796c457018d3b962908ee49c3f01dc70f4f2b9c4205aa794c07500de00923bac15905c20cd439e87478f521d1a39dc7ad0e75137e3d6877509bd3c9e34a86990ae93c9676d838c9d9314647644f2385662f8a3aac7570ea93b363a686fd071204e419c8ecc9e431ecc3b4c79f0ed13c7e031813c9dcf056c773454189ee122c2a04ef58176385a232c4a108c91e0e34986b08e0f1d343a987ad0f0a1c1c3c18ef502f13c7676281171e371e1c0bc87118eae1c4278ccc3518920b1c5f24f178a6a129c2a54f1585c21cfe3d1873e9e2704e4788c77f1e1f1e8c3804f0d8d221a342ba4e9f9d3e05e2785c74d0ea61eb43c287070f0605e428985449d830d547608ece9d373a6c3d54f0982320d7c7824ee982b2150c3bd87ad022e0d8c7744f0786ea37e2775ceeb0e0d3c1627c81590107020c0bc4f0388ae18c23b7c6bd0d7615d233fc6bb0cfd1c3e387876f07153c061d984c89dff14f424b841508753bf63a98ea102f53bee2c286069df31e143c14ef781f20a8a041ce1102710206040800901053a9e2e48ea69deb135c2a24ef384e60e32778c6210c4a15d2777c50d029d3bb618882e09dd71eb43bd4ee98e0e05e2773c3711dcb04ac0c24ee38a8a1dec3d687070f563aaa752c50d1d4938ae0948e2a9dc3058c05981828dff0c6c37f4ead89ea3ab276fcdfb1dbb0e2476dc7830edf1e143a946ff89ea045c08181390dfa1bfc3d687a90e0e1dbc0bc851309813b6628485cf0d693b5e2828eb49dab1dec769c7ad0f553b462e786729d9f1a2c1aa86c49d9b04040b64ecb8ef637ea764c68b06da1b12763c3290d693b1627c85449d871b14760c7ab0f5a1d341c44ebf86ba35e275ec10b020a009275dc12b1bf13ade27a852d1d6d3ae61a6815902f13ade0818eae9d6b14dc2a64eb38a1a0c9c7544eb189e23abe26085c11bf53ab626081390ede1ea437f4eab9c3205e2754c11f029d3a9e34785c30aea1af431086d29d4b048c0a74ea38d0a17842ba4ea18f0a1c3a74fc3891d3b1c1c74dc7ad0e993a6628086b0833f00d40cf4e9789fe1e9629d84ca8e3b14e41d984ca8dcb01ac38e87a50dc93a562f2862e9d271a6c36a41b9832e16cc0dc4e7d832e3a4c17a84ed0b6639f2749c197036a388e3488e22961715ac2b78b0a8e071e143814e918b1a1832747c0910a513a3628484ec9d17177c0f74e898ad6181a718c19b1c613a1e2eb825f011607a2742c5a91cb93a0e02984ec9d03022c12b81e89cff066c17b81b49cfb016c0db4e7b8a7605ba73cc08d03e139de39287129ceb395c38945f58baa17d2739c5a50ae939c61e980249cdf02240504e6d89fe13b2735c5870ba106e602d81b89c4716cc27646b7807e388a357c6af09c61ada734c5d90c0d399e2b5862e9bdb179c2944705832a37b2371c13d0dc61c12732c523087d06960ca858b0349398e2c88e61832a06921e5c3a30795397e2d185d08f2317540c88089085a1e4272ec055036d396e0d981b50026158c0fa4e598b2a068e0ca81a28f231e440f44e3d8066022421687979c7a17c2370c6e10f2d395e3d2871c8e430654020859703491b7e36f87209cab0e9402b845d0b5a0f6a729c6051ca3176c2ee85289c9f059c2944e4d8e3a1e943974e4b8aea00940d88575004a1a7409683068e3f1c7c393c7a70e4d39262ef81f0834f06540d34e478e4a1baa722c3a30082165c1e34e43874601042cb83c89c8306542c581a28e4b1e94392444389ca0c1a21ec4430a3a10f271fc5f51c7b028471dc7950ddf1de43774e3989fe38de29d84cc9c6b1bb43aec7a10eb938ce044820b014106860ca81a08bc7065402085e28f271e4c38bc7a10e2d07ce2f4809303e538c607c8b318cf20aa258ec6eb01412c5e2f281f08f2317c4307c7250f4a1e42305c60b0ab6183a587c1910092095c0d640c98f5a1c1a063c0c700260322586c19b16170574154425d8336388401280f902d509461288b0b162e097458e4b0b848e090c598425196162c3c1288b0c95fb38c457e8b0b04922c32718ce31160a090c57f4e3184aa090458b4e2f811a177c0fa4e2d851e03c2715c0b71c512be60e481bd15f138a60ad818287fb0ff41f684ec9c4f17943184e258bc218b2208c1630049102e20884e10815388e1d184c70b260f2a2f1c597034d17862f185e10a5138860ae815f0049387e28581528b831df42dfc7a90edd154e2e085530b7d38760b180949c3710742334e1989ba1b1270bc3cf082a124c2304e15879e1192709c67d055118d62f281f48c6718d42b186329c231c1c3d686fc9c1f0c94706c50d02a5382e36281558e1e1e143da414b82aa13940a54e09812207ca703c59d0bae186a702c30d06920a841704e038232040c09d4e0185420cec16a4dff8742122c24283ac9bfb0d4c6fb4dfb89e214b42a24df982b606126fbc11b02f137d62488df389f215226f8c52f090e37be27c85409bdb00f40d34deb81f20a9a6f4c18d033d2bde018802915ed) (q (ReplayFast.packedGroup 6 0x41ae8358c87040e31d2835c1fd042631e2106c1f9042208346894201840208146a2506981ee04ba7bcc0091ef1419e01e90658b2a069a4f4c9e906de0d944b349e992b60d9c4f45063a0c20d841b6895ca0c30da41ae836b12e5417e005801b02253c161b38f048107045c041505d807e0f2a82dc4990ce13b56288854488071b2476a854287e3100c1f884eca0b3169c2d284eca0af14b42605055892610ea825c19103f2067a823d0472095412629684910f571eac2a15047a08e0adc824505385662fc2789cf131be1414608c8138a09731248258c30a09f03e408944bf875612fa826c6791bd5412e1598beea0930b345f05047a08e30a22a7c49d0a9d411e15d8be4a08b14f40b747578eae1ce2821c70302711cc61f18c568e4f1c9c3985041879e1264207503f8922151a81ec353023640ee7858388a0730eec0888e96a06f3f644eb503586461a4c76c47ab8f561dea819c5090b9e101a3c1c3230f0510be279842ea0630234012502f88ae12d2816cfc3089d40ae0819029862204e2813cdfb204b3b243bd47ad8a5e121c3d65023874e14a2810c7870df60382809c36f2025407e2968542a03b189c22f501b9dd637ea80cc1550d91405e2d1876e9f7f0d947df501586d2404e053817ca0231dbc369500f82b23ab61b1817a8ee7045c081831102723ab437e851301921dca771c15906ce1ae47714fd581523f54226500d83a6350a7b3c0611ecd402e379871a8c5718ac3148574a013163c1e3416382c602f40c1500787b613b27d2c11b1f493f6e7ed8176a00b164c1e1500388321102800cef90a893ffe090807c9ffb048c0a94ffb879e117a7fcc12102993fde275814e9feb149421f4ff38b260f227f8c0a902f53e561e68f949fdf14b4278847f07563eba7f6c3c90b1e10fa7f5c68f0d693fa608f8ee11c563af27f3c68f0da53f962cb83ca9fc7047c7144fe189d6054a7efc7690f013f7608f81529fb7136c2254fd986be05646fb4fd7817a02fc75e4f8382423e0a7eac51702ed3f4e1e784b282770464188813a9f6f3edc3d94fd1817e38a27e7c4eb03093f360958e289f9700fc0b54fc98a4611027e3c6930d693f1627f8685077213227d2c1591f493f0e3b4870c9f83040c7564fbf8c2a1b1a7dec5150d853eee28c86c49d9303247698ec90ee53ee62ba841b0c46117a7dbc76908993ed601b807a962f023458b445b8bc2116c2104fb3879e1182795c119062204f2701c41908751dc61e6844a8b8304b470144bd8b8212f23b1c53d1e5510be1d584bf085e1d8c3b84fb1889e3c843634faf897e16fc3be85429f5b056c0b54fab824a00927d4c593078d3e9e30b844e8a97141429b854a9f4b1ae41af8e0a9f47145c2254fa18afa37a207fc12501fd3e7e2d781ba9f3b17843184f9b827a3c3c3bf85489f3303247cbc77b0a913e5620984489f2710542304f918c2a0dac3644f8f886214a27c6c5890785001e00386ec9eef1a4c3594f69879e101a7b3c3171eed3ba603f8eb1806e00ec2654ea3825a3a2e02884ec9d030efc26444cf8202133a72dc58d0b1e1ab427384069c07049c0124e018a1a3da257cc6831d45041e281810685c71a2c17147ad89f23ba23d4c52d1d611e4610587908f4f0c3470047a189ea380a3cfc2cf1ecd067e2c1819e8f33066472d478f83323a2a3bcc18f1d011dde0e38af8835b063c0d641e9832207a21d6c3a107590ebe1d083ae87630e841d840078f42001a373c7a10dcd1d6e3d3875a8e2b1e9c38a47638f3e1d8a37cc79f0df1146e3d4851a8e6f1ea439b47458f5a1d123a5c74b0f311d7e3a5878e8de71d2c3af46e98ef21bca36ec7790dd1146e3bb851a800f1b740034f378d72056479b41af831e06ba7c5c01b05513e2633c80fb05d20a9a780c4ff0a723c027c3c15b1f0b047c0c24f518a1a3d427abc50b1ead3a961928ea49def066c77b4e8783223a1a73cc1991cf139760cb8e5c9c5f06647174b3183362cc2713c5af1c4d384e0cd8e128c6b066431a43c387460f0a1e4c3a3079138260cc8e088377065c0dd41ed833207b20dbc197036d06d60cb81b48367065c0d94421874e10821e2c3a307890f1e1d183c687b70e941ed41f5833207d20f7c19903dd07c60cc81f08553066c15442a783360a9a151c19b05450a960cd82a49bd7066c6f54e0f8246383a33fc6950cfd3a160cb8e8483e706640f94f83804a3af408e814c9f0300ec21d4f7f8a12173c3594f7d87a213b27bdc53d02d53de600a81129eef04647bac4f9027a3c446f74f73882a10fa371c6e30f0d3c1608b8f049ee3173c3564f6f86ee3aea7b6c53b022205aa7b5c3cf09d93da60a7814b09d6017c35985b707d13d9e16482d11939041e0a78153020e3ca27b2c3f509d93d8e14186509ec302cc05b80249ebf045c0bc4f5d9e1e04f27adce9b07191e8e3a6838a8ec31e8c3b04f599e2204d2380c7010f461d441c44f57823e01dc0a647ab8f5a1eac3624f558d720d8434586c49dc73b8c7a9c4d709aa382a7a8c693064a1ad2749c3771d253d3e35a85a709d9392634786b0962f066458b4785822e04e23b9c36d1bed078e0f18afa8eaf1e143b946fb8eae1bea3b2c7ad0ec904fe0cc8e48826b04fc26b813485c70dac1714afd80ce2bf27a6c6ad0cfe3a9a7a5c1391e933c3c3a84f478f0e1d541c743b5876a) (ReplayFast.packedGroup 6 0x46361a1828b1cc208d28c3c5012145433629e91868893104c2244f438a7643322a6cf431ddd14d629a854ca3171afc2944e49864e143472451898d7221228c3c3a3074e11028c2c4a50875460e4508bc7055a2eb28bbc62f08cd20d630b861310692c1e29687aa95e312ac8be477795e245dc3bb8c7103a62c1a8c0c15922ff0d9c755516f89ba05e27bac0611ee93fc634d916e90d70d9c7f8485d90d611b423f885c90d721ac239885aa19b140c866517d87460e9403b850b081145ee2509179874e0e9480e517795e22c6c64481c1199940ce1d183a5206545d628087a4a2e7140426551718a1a0e94349916f824613b28b6c3271ddd45ae0548b4aa2d3047c276516786e60a9a49dc2a11275459642683ab109d221643a8869075622128b1d0eb0c0a176c369516189323da2199c4c707910cc619985190661440629b91009e3b144428c8f1c906320c44198574a29b07b40f7800b2299457e4f3861913bd45760558986a2b71adc2035159809e01e28abd0890b7545561c68e9b0d91454e785838ca2a306640f8856d0049453e2978ee2a29b156c0d3514b9e8e37ea8a4c40500fd451e2d481b4a28b05647af51438072069a726c1fd1c990a76331829c8f2315fc3c851418b52013c0dd513f8baa07a289ec61314392ae630c8ab8a27716bc0da513980aa06ca89bc36f14a944d62e985f0a2670d6c1b689ea9c0f111c7035131809e06da897c04f036544b6027912b8b5206da894c0cf013101a6067804500d13e963458fa4a24f0d6c1aa834f12cd44968908718a24706dc00c8574a2431bbc04c511f86fe0c0a884c047221144761af8a54a237013c88cc5af036d096e12d808b03d1445e02381aea22b033406351138096032a888c5d703d1443e2ce85bca21b131c82e510b809e00924a7c99513460d9c4a751098b4206b2883c5fd0ae944160468634937b11ec24389bca03f151c2a4850f09a6112a393c4f1203d0a1e04582450e4e0a1a881c5af1cb94406283854ca1ff143435a4da585820b1465542df994a36940ea8d4085bb0b7c26e82dc962b07540ed8b14a1fb1424286807e82830504834409b80660eb471a809aa1f700ac6f450f98bbe089473c50f78b0243d43c985f0a11716748454e4d81123932845c57d211643d2781c5d90b5e195c78150f5806237a2726c5d7048e0a24393c72703d1092e024859f04960a2472681aca1e7022412081e8977343cc5dc82cb192143ce15a82b3174d3c5e2838f16a1e3186436350ef89d61b4c36a85af05f606ea54fca9f153611cc5534d6f9ade0b141578c969adf328c15c8d6e952b121454a50ed88de11d454c4a9588f2122c54a4a9f88da11fc54f50eb8bb21812874cba317e20b1461f50e7809a050468250e5817a3872871c4010b1200ec1e450e18b0a163435650df89ee11cc2a150dd89ee15227dfc6b91f7d3c6e26984db1e36150a7efc12b06e20622224c4790c261ecc36184d509b2150c7ef84488f671ecc3da87691df211242698542a1b7140c03a810f0299436608690d78a7605aa86ac4f709161eaa869cc87043a3512868c23f03dd433e01d858908020f1a866c10d09952bfe3ce878095e70a441cd4af195e607540e481e115e12bce57981db03862bfa684d0cd219e351a579cd0915e5433e10c8c8ea19b084c1078caca197189c25786729603432c0ed81c31601432e66a81c11645341601b807e985f2f845fb81c3185d31de63b82030432341263bcc77040e324a864c4e709c6126c20350c784322fc2860d0c704164302863cca90406344a862c207043231f243bc8772186218c242885aa187122c23f886e90ef221c430847510ed430610e8c78997732ec10b8c8ca17f0aec5ec50bd991e085c65e50bb865e304a85cc2ad17e134d62f281ee9a13073c6354c37986e0ab45f34cf799ee342469a81f9192d34260ff8205190533de6848cf7042231da5dec5910e092e960ce893b861e3242450c8a1127632641648ba492770b1c1628bbc914335c45dc82d1192114ce2c881a289fb14cc27e854c913b22742438491127522764508485113942de22690b58a1e150a859c6d70db21a643b750b18a5e150a857c52f090a150a05fc0bf017a0092856c0d516a142ae33984570cd542a601e80410995429e2b3856d0c6142962ad8630a14714ec26450a18c4e12843385025a04a151284fc53b02d9427630a8d4ca1370a9433e867b0da91c7627f871ca13317742105097848a094c6074bfd84962ff284ac375073505ce29d811102e53d860ad816e825341f409444119c4239ea094cf6120fa06240c381290821424e79386d8a12314ec7d6416982d214840b9508f8aba0a92846c0bb01e1422e2de90898ebe1c6a843c4790f55421635c87aaa0371394274840c9bef406c6fb40b987ae02e423044c1a10a130415c82b517c942165ca8c2905962f82841ceeb1bdd3abe2968eaea103402c1d6507f895603ca07fc16101fd41f60928df8a0f7056c0b6507992320a84491507788ae12ca83ac41308993eae8168fd8956704a47d54a259566185c5124fcf8a42147c1ba8fcf20e70dd436a507182ba1084294502d9d421d0a0bfd02d02fd1d5e0ae816c89832e641598b8e85ab13043ab82d49a03080c680506f9bb6360c15d8cb6a0db1c5c3764e2f846a38bc11f506ba0d6083c101821919f5))) (q (q (ReplayFast.packedGroup 6 0xe940608460a53f1d9406480a91f4705f40bd84db1f454a7608b817c9db712442e5cedb0a9117162e585c4a5371394184529986c628c22e2c5c50ae94a5e20c8094a52b180421f843d082e47c4390823ca5273ab44e9529189221522947ce210a514a36465847b14dd4a2e2d68630a513110421e841509692336246847311994a1e19f8a52a50b09e413f899089970f042655283815a23a27cdc48d00c63e6a940c6110c9d0176273805ca16b1d6c3c54fd581523f5426d844e9d5b0564756444b8e1a03243b4877b216a112a936c523087e128c293852324da05c293fc5130a8549f634d83730db13f6e20980a91fb549ee3bd8deea4f31c3406487690ef642da80ec415092a4072756c0a71d5949de250901c9503122c540527588f229ba939c3d509d9475629791d4a4e304340a54fe189c63f8234cc6990da92a062398a80a4df2fc40de8bfea4db1104199c03f066549ae10e8c1ea4d31d4c77c90dca4cf122c2a452658b2e0f227d4c0830f0a144c8da44cd89963ea426652638e4208fa930d0010ea5248601e81a0923f248448f4e1795de2fc40e08bfe816b467405a8e16a4bf3b6c6fd525d8336065c1844a3786b628da57fcaff0ca1496e01e91bca4b30d5c77952578c020a3c11f525580aa06ea929c58f0b1a13223b5c76b0e2205da7c9c4971f254946064914506c6280a704c5df1c113e0629e85251f023882927c52502dd33e6105821719f13e9e1e68fa69d07015c741524d895203ca925c117023624627f6cfed087549261398914a48f0d4c08d8f30a487490c922c27305022682921ca2d04d6273a920ca1d0152231291fce3b0be148f62af8024a47712a40785239882a125c21f470f8eaa0e2a0bcc70f02f13e562358f94a46f0ecc7a152359ef23ed2919c33b14c53fe686c8503021a3d0c0af815d078200947948ff89ce30ecc27f8e7100e21022902c3b30e3a067c902523184e60e1a917c707245b09cc1c55205a07248148d8522b868a48a6300843ea44f0d5c1a989f088a7114c2765225895619ca911cc2515de074c5f852219e86469c086803b0295487e34e8f7ca43b3ac40a852198b1e0f0a039c50b021a40e40398f430746486290dc3790da941fe147907ea33b0f3c24d919ca433388486c521786fa48566bc8bcd057232ca909c5e9084137f60648dfca4230b3c61e520f85d213b2738c3a51ce1483637b80e0a417040471b4f2f9e5e27e2904c69b0da528161b18a04922709cc4894a2784e635424e5c9cb144e0a044ce49cb84d609cc4e54f2f84e23cba83ac46f015a41d2821c63523e2057c2944739a0861ce2903c55b0bfe07d411c52058b8239b28f3c55923cd462e2b8856d074e462a8bbc567074a15b41d39176a40744c40a9507f80ee41fa7f2c0411fc948061e2803f02d147fe32b86d292430eac49051fd80c62bba8fdc03d1cc147e62ad855d0d7d47de07c82a8a3eb06cc0da80591c4547ce0db8059060547c604981f49cdb0f4c73651ef832a066411a51ed856632928f5c3430c1535be27184e506092f166b78bc4a3d3177c30251e78ac61812856caef215a30928f2c6770d7d478e054844aa3c3012c03c51df9b260b2c65251dd8aca06da8edc69b0db147666a18dab0c86369a268c58d0b1e13428ebc55d0ad618128eac41308da18643d986c8a16311b485851d38b22069a8e8c291073946f62ca8e609c7338e48de51cf8a7614a28e6c3cf1cd9472e1a18168a3930d8c8a251c78bf615d2865d0cb0cd5471634084bca3873fa47ab4f1382323c4a8e0c0bb1c513f4e2068fd3081546fe2c7905c897b11fc1d584bd0a8546f672284d091b311fc46c51238a06448a8ddc33f03ce0cda8dcc52f1d8946de1b39084a36b3c4476251278a3205ea51bc353069a28da4b6d12712da25ca83ac61720e93cbe05383571e5e05f279cc33b1e7146ce1ad8e9f0a323b0a8d8c109022200928d7cc8b03f233fa8d6c15f02dd46ae1d284eca0e3006c83851a99abe19846b051a79e86140c7d491229f0713947c151a587ae12b27fbc4e31fed468e28f852702d510760af841d012946860cd81970609467e154830492db0d344b6519d881e10242c483caa337348c6c1832d1b692396244848508de23928ccc7af0e8e0cd28cbc6c91e4241d286dcf432246436c7d447f18fe21fcc01251339002200c0124073824201cc0a65123821a38da7d9c49b1f6512fe29884be92db0d241a7896ca1ef065c89150f3843a43da125c1c90495116e28e845a9cb7161472d4efd86ae3bf2876c36f2265418e0fe90f2953f2a5454f4f9188f243b258ac1d9162936963458f9084030b246d241f983f2080280ac11b202927a64f486c120c51e8618887a08667164c19950ef80b243ba0a0c04d0281439620e90e4a32b00e40d04e03811a07b20cfc53d1c0506360c6819ea30308943c74faf89e214b47d746d7866a1d243a38ea10f5e460234cc6990d2a1dbc77886d6a32714a422dc08f08b5463e1d2850d0d1e13b22a6c35f06c62062224c3a31e8615c42af8687089215322f6c81510e617b4448454d8a1a15328c4c2a1114111261d18f43231e07dc76b8af11c920404441888b112e4624224887295e315b42af90cd2322181a224c52d1fde219c8be8af109362244224887aa3230e8c1d3853d095210ea8c7c56d003e07d4008855f102a) (ReplayFast.packedGroup 6 0x352e1a4835112b935266a48d4d0c76352a71ace350141026e1f1809a8feb056c3fb87f51c414c960908e8aa6434c845ef5323841631d2990c20318014c7e4f9895f06be27aa945c4ed0bc24a2a746c123023e0de237fc35b0dfd32a696e8d350da516962d2905907fa321e28083c898f317443498e8c83f331e410681f919f531e66438ca903fe31e28efc65d2611359e086816897830dc4153479f97821e7c8ef4c91859a324264ec2b71931324e64e82b1058e324a64ecc9d0576359a311c6231ff505fe1e68477015205fa98ec65b261147860a391e0a63700ac88b8e751bd14c661169194a3c300dc07191e097fb2ff48fa4fb78b02087487a46c38c3202ac7db86c2a62f048c1815315890a151a36bc6b902b20d9c36b53139d421ed47df51998d720d8415091991ea94c468fa8ce48f67186420987b321e14c3e930838aa0031354800529f89f215143c38755253d4c361a78388a617016c0db53099d4e1aec7f3530784e60d2c1c54e9d86763a72982d2ed0ef54ade3a692b70e0e3b4c7ddc4d51f754c0e1bd8f869d830c547604f539ea645fc3bd45cb863613e42e58388a603417c7bc80c48f470d6c8b787a2a42316143574ba18d1e1b622a8c551173231241648c348aa315445cb82c317411546160921084b7175412d4425884a0f841d645078a0e15420dcc4e505e606e273ec2b9057a2fba197c32f180d2ff61798e7c97eb08b40d14b498c0210f20dcc1b9037601642764b47968e30845fe8b4e968f2d1c129826117e92d1e5a4824d168d0a76118829ca5ff004c005807ca18b004c0058078a183430410f90c4a5fb18f489a505181163a1c05886e90e511c8e391872b000b06b400281e8a073149c0c54f1f862a4142738c6271e4e40421d9c4fb1e3d042625290390e3a0ecc0cf81091ce246c297dc3431ec13ffe0a78fff0295436e28180731ff2436a85dcc53217630ca97cc2e505454bde97b82c5057235ca97bcbc9055a2efa97ac1c103a63342979cba3057230ca96fc8c31fa612da6d8cb2d07c636c2958c3d10819230e2848505096d0a06140827f05062802140c8c3050222f291ec6430c92378a869c00b21a547b61518ef701f60532879c42d21e5434e04692b09cc7398c11d81a09e0f047c7834e2f832a48f47304dd59aa233940e481c7037a370459992e7196519163228d5f0c82356a322c6450c86375270ec6790549364e29e8415092a48a26bac53b02b638ac7b08f7b23620d0c05984191c3a4b742944d719c5e00f47318e610476156c655c08d03e9136e86992de87cf135c26d83e6993332ac64c8d75057e35c2655d1ed19560ab46c951ed855647b2947c14b02a6042c090928ea55706549558e60a047056c811493b833a24ea978c33f0542067464952ef821605a2976c7651da61132799c3211e6541ee7c3907b07223aa2131c1ab04c54bae28686b0a5d345cc34352e780720692972c08701394b8e6428ca1039231b25d3cba7057a3292970c15b030d434e107821921a54b7e96f8217043e434a96fcc8b042632a296ec5e703dd47e633b91f90d0d3da62498f68a59f14bc2438546a2ab2f646d682c519813bce1a88ef29f7b1a6c36d444d889e113426c8fbc9fab1a6c0fa85e70da53c8627481828ed718641ac827122a9145e23d8fd50ef64b3c3b5417d82fa05ec26d84dd0a2e14642288f210d954b6e23d92c523e249e63bd9278a5b30bb40d952d7805215e421683e307594b56029805709da05242808f78978f0a8c15280150aca06ea5e0cbc1178e0b345d352d3850a3d1c81f529f86360e228f9c2ff0aca1a5c8f9527f82b20d340bd4e1986b638622e6c1230d260c948d045c78b9a171c3b74f5382b21ae47a985489c333b4c0648e18a4f305f40bd84d724fd3f563b280c91fa947c638692790ed2134c227476b8a8e1524287876aa23b0d6c23d8f99a53e1dec88e4e818d0a14047404f399f32451251bc31b1e7125b651b896c88b7149422d4e5b8a12396a82bc4f120ad12fe27984be8bd317a48f84f3f9e823cfa58ec033163910460b984108ee713d43b9444388861ad278dc3d508cd21ae1b38159015211ec4358f1b08954b2627b848d01524b22968c6790d0d404e1b79012a2ff056476980c90d7245fa8f1c469087d449e2d78e94a02703248939012a23b02a423d911d0a92144c28784d302f63f0c8f1476b89ae1daa893c0a7224d4b3e28985468ed702a43b5844ca59b0c644c852cb861a0e32757c4f105820b0c757470f8e1e1e1a764cec9255d4b261e6844aa58f438c01d83c90b261aca962c47b253d38660bd817d0a323862961c48d21b94b0618c838ea23b11ec2a3929f0ef543b6876911d147546ce18691b2a57f0c6c1888a38a57b13dc81ec30d20793c4678890dca5771c741ed516f81923b4c36386c90a3245ba95cc5950d0d4ade1ad874d0ea63c2c7698ef9256b3b5470c52b3861a3b02958c23b1cc608d2809ced301920dbc70c9012a55f1dec2a352ad8046004408952ab802215d2954c5c70d6949d62c68686876b12941da431386260e32762c4f9062a40f2540c6fd1e1e03243bf8ec485c70c5c1714a73a4ea2a045395275891649d2952c06125493a8677c8ea11d8b3b142898f5e9c1713e408b836d0d16409478e85131c154a9e2e7840aa54b0c5c09e52a386de43c2950c019003e)) (q (ReplayFast.packedGroup 6 0x48c6fb89d906423b5c4f18d4d0efa16fc66990569a9b3b5c6fd89e299a7040477744f39e66278205acdf713b201cc4ea850d0f0501ce76b89e300e6276c27b8ecd12b237dc4ec881510260c9c05a89e10a5a13cc4ee89d706be334c72489e70d161ae486a91b713ca11a41488d4d01e5334e16b8e1d1bee276419389d70a1a264466989d289e714b427b847f238a13ca05acff9244101ce6fb89d9064e3b5c4f18df713b2142c03b8ffd13aa3cac080881300e6278429684f11f463b344ac88151fc23e0c05a89df1db2279423c87270efa16fc82b86811c9240944f34ffd86423ff2795c0771bee3cac4ec4fa380ee37dc4ec810b1e570c9c0a54ecd9bee276408f881510263b2e7f4916c9c6f1d9c7654df7870a3b5c4f18345102620546fb8fa312b137de4eb881510260d346fb89d50246436c19d89e1259a3b7a6fbc9d702b20d341c28815102637dc4f08b81068a05ca3b5c3851dae278c098831b0ed638dc68b895913ae0d1419d8daf1b2a0ddc1944e3793ae0d2c4e9476b93a6279c18d8e3713aa0d5434581191dae278c27c8ecd117609c47cd876b071a276c4ef87510a12173c8208f0f00be3caa766c9e71dae278c18d8e3713aa382c4ac811902b60d543458131070a3b348e084a10176139427484eb211a1194854c65d1d8d3b364f384f913be457c8ea86c913ba3b4c29e8ecc9c6f274c4f38ed713c60d6471b8d1712b138de3498ed713c604ac4eb89e706b213e499d833b0d724c344f08ec30e9a137476986c722be47048e688bb1f36276a68bc4f91f52040c4f0899109f2045c540813d1f52040403389db0e3a27748dc877b019245144eb4c378a0238da5bacc3718551136309844d015205f25afc37723b5093e5af8245049e345a5afcb7504862d7a832d0a920c94b2634984eca4f347dc826868d25d5480e091916f9c620c125fdcbfb03b22f6a85bc123240540b605492c9258a49e280dc6910b861ad2171c11905c53f1e2808fc6a02f04040b447378e6e1cf2702c73b1c093c8e6138f2318693eae15483029ecf0064011812f235539d61b983069c83140435a4cc999ba07546644cd385ae06ac18782a123ea334a6b5c2a1061e35aa630c68f1742405c36a4c5b8d1e4c2487f4c55a05a0b72606c4fb02b2020a605c2ed2275302601b8112980f13e45f9c11925491dd60a4814309d91d6608d8fab05c1061e0c4818709d6149c83946f9890e3d9a37bc4f900c209b423d80ab01c21bdc37c87650f0242da37ac2a10ee9186e4f3837712b116861058758816318f42d084470162186c3a586f497bb07dc7204b9383ee0682571c1f70bc51d6610e8bdd03ee1d647208c0a8eb308745ee81f71242301c571821d17ba07dc2f18c0917264b5c3ac8e570342003472c81a31822157460682bd18060a9c16b82e717e606be023859f039e06ba606d16f1725301e10e8bdd03ee46520a2c04d028a01e2576ce752211165e602859703ee301c8ca8aed04162b8a603c59703ee16448a18aee8b2f165c602cc1317eb080c5f84b9f89ce1ab254bc42701b6235214ec397053924de49b8bdd0432301a49bc20704062f922cbc1f70b2e30345de81690b2f30142cb8c0126b624dc2c88bf4937f15ac343493783ee39641058b9f1fca315402f8c6126ba12ec2c588eb152e025c80d8509029a26fc0308936980b4d6c9b08c050b2e3f94604805f03ee2e4c0a581331cb2316c6085361a6c230040fb839705254d86606935f83ee2ef40b4535d97ea05a262dc4bb11d6025c49b4a9798c2315462d8b9f09762a5c04b88eaa6b707dc490516f859230122cbc5970b2a07dc28081a70a7642a262dcc5b1c730f8c62a459783ee14ec71c87050b2e461a606d16f181a081c623516f843e082c6034c0198024d640fb853322dd4d6610781fd17b930068b78c0103ee080c2998bdea6af15ac306516fa2de085c1058c00a2df30340fe8c1e862709fc1894fa39fd205a23b3c35b22dd113638887b70e1a1da4054861308991c263b387091f45402e805818ca6ab135409e4fb59f6a05aa9a9cab309d9353603780750a7a12a43b18d4d1fd94d46349850d1ea239ac3584477879a11dc2274fb18c323ec29a7c6b90d8d4c1698287269e9b1a3c7a6534d84e20e2a9a5c50d0d1e4c24356534982b63dea83dc53b021a140c83d5269a4d20e329a3c15b23154d1619486b09e933d2409a534384fe03829a0c36f02f54cfe01c814aa67b41642e84d538756354a99dd25f261b0cec98653398206020a99bc5090d694cd62ac85a30d0e1ab2999c5091ed51ece297846d0f654cc60328aeaa5f714f497d4f839f06054a5c2c53d02b63fa40b54b819ff201cc8d34b7d86ca186435c86ca96f7115c31949578a7a493c220495192a20d8c1b2895692a325441b789b085ff066c0cb82fe800b16842eb825900092c3e72b8725161e155c3bc4ad988ee2b6432f8b7b17012b665c28b7d07c62b625bdcad707c62dea997c02d15ed4cb698486689fa31a4c192850d1ea21ac42c392d084c709b41314859a31e2162700c1211fa113ce1d584f30a62150c7f7877f02021d847004f599eb21512995c1f30bbe3a3c0f84d8b855a362a994c017003a0312993c33b12e1489e2ea80890142391c0f44d4d88323af26a5c11f030509e613c87c692cf023c062495ba44e352c4b3834b12b5) (ReplayFast.packedGroup 6 0x1ce43f3850522e22102282c8031276243c39c910105ae14147b3868f1f4a1faa401c803111524ee401873912763b5c3f0493ba2e2242c1c29302921f200c3fe873922021f3a401c90f100624ec4cc8897231e045475c80c90ef637ec1d18f43110526661a6887b1ea611e4415c82b112124ee39c87e6921f1ce4487890b0fcd243e39c856d0ae2225c3f386bf22e221047aa87b51df2243c2959022921f21ec86f88670a8e11a423d8479105645f4478490b823e463a415c87b08e611a48198866905312ac819473990f61ce42b68571146e20a435c834f10061afc81185370a7a222c43987b310651cc63988c5e90531ce444b473d8d72184c36347398e7228dc40147398e723dbc420473986920c5476b873911160cec76f473991061a3c28091ab022a1cf441481010a020e8c1c28eb5230e1a0495f888b10821e9c27c873890530e8c3d248278a021a4c8d5482586364cea411c0c5031120864509183055e0ae4652481d8ace00640db4809818a38a2403c37507311e4e349873d825646aa224c327089117be2e985810bde1e4c87d461f94560d2c532461d8c3a155c30f454f845a3962283c5ff238d13f63a5872a8163174c05842d38b2a4b42083c5d520c501ce1698ed7020e0dc41ba807313f228a451788c513e23d543da8ef91bea41ec48a407380e628b2169c073145a0dd41698a2e862f046481442d3820e0dc41a382d313f223144f88a230d721a2c278904885a73b5c5144277a37a1ab2039c073220201cc27e810702b614dc75a854f09ca38a4980816a829f053c48080631331053e0308065121d01ce1ba8a2913f228bc0a78073064e3acc1b8927913e20c9c1cf828d1d66143408f8153006e06841508d7719360afc6b9414f922a041c462837113e21a2c0a78c071341053e1a386fd0e7613ca039c9f907260e440838371068623144f88073054209dc48a8eb324f2042c0a789a084ef27c41888c1704ee26820a7c1a11749041e083891506ea28bc0a78347121627e20a7c37113e1041e08f8107064e45b42248fe8820f206c1b888170336047c193850d100e041c6b5815301ca38a2083c11f1c3e0c5c0a78107105620b45058a1908d62e145094107823e387c18b8371020e141c23982d313dd141e1b882d313d90c5e08f91c0829f11a42a5410788d2047c70f8ee1051603c405d8107062e141c0a7882d10463c5c23588248a0f141c415414f8a1a047c7f4814e862f02ec2838a18820f11a407980751c3e0c5c39e88271412041c245847f14362844300880908791cf623480f300ea387c39e847308f2208450681071013499490383c88e7b11a4236847308f2281c5a48a0c8e6f423c7304317904611cc41442d38ed60c5c169819b032a201c40d92f1032a066c1c8893a862f0dd43b5855f003e008c2b8856d0022207440481a703da2f0439b87d5062e1cf41c88393268e33e4578860d02ce2f1239ec81d004615c45e092f08e6f008c2b88bc1003e07b4224839113b50b4e169811f1d950b4e0ad83470ed62764345873d1eda27e448a89a114460cfc150831109e60674081873705a51cf64fc89d90d160d1c3b581a113ba0ce41c88393122a268418884f30542067439e8c850e8e07f419849dd8342056c3b58e7b13ba24544d08a23067e06740818ba893bb056c73d81a105ae1dac82f8ef703da276e1508c7693b30dd451749d7814a38a24eac1ab06ba337c66c8cc719ca0cb41c88ce093a707446684991862a3bca09cc4f907121d343a887531da63c3c77c92b5027125667aa87b10e7e22ee1b088ba92173d543d8873f11771a2c27948159d463ac403c4813837e34fa3b5c81500e7275c039890b09f226444ec876b13ca276c4ac88bb0a921dec769881313aa274c7df8f6f13cd276e039890b132227643b589e513a613e408b83571e160c6c92c499193ae204c4ea899113ce3b9c4ac89db06c6274a4edc81313aa0dcc629499190262754773895900e6242c1b38d17063a2642409c9db1dae278c409895900e6242c1888d1693b7204c4ac835f13ad204e40988159dae278a409c813102a279c1b589d2902b204c1a392e105ae426c4eb8e032175204e40a89d913b6204c4f349db86ea314a45dc491090a11e424588bb13ba277c77a89da902b01cc485876b13ca0c4427c89d31de61d443a98f0f1df23c7c6fd810121222782409c9d300e6242c345836b13ae3d5430dc7b10e7e13ce08c82a11dd901ce5dc895900e627644eb861b13aa3b5c4f184f31bf61dec7698f551e0e279a039c4f31dae278c03988bb1bf61e1c3aa861b13aa275c1a489d304e24b2a30dcbb912b23e1c192850d09e63b5c4f18dfb0ef63b4c5dc8959023e205440983470c36275c35c89d321e238a47548fd713bd2ee64eb84f31dae278c03988bb1bf6334c3bd44f393ae3b5c4f1807311762ee44ac8d4d13ba4b3c3bd87650192121c29789e109e6276c28181591dc63f647ed89e713aa277c1e78ff09a9b2784279923713b5334e064929297730c844f044f380e622ec76b89e325861dec064832112b213cc799903713a913ce29d8503224641943c3875500e60c844ac89d909e622ec086868313224a1418c838f06722ee4586817089e701cc45d8325132227541a98312864314ec0868fac816b09fc96040739bee276403989d509e602d4340807313aa)))) (q (q (ReplayFast.packedGroup 6 0x31416d83230d520a9c4198e6101562b2c56982bb15b50b6e2b38019036e15b400f81f50ae2008c73a82a7106602ac5678ad5159a2b4c16c82590dee202a097c32d019a072c008801902fe01ec041887b02ee11ec34785670abe139416d812f0d6a0e642e8865b01862baa1ccc87b08f61f6c0668011003201ec2b3855f0ba21f4432d9330825f0cb40e580190106008c191812f06ea033400c801f073105fe041868f039614248d5817f05b7008c00c927d0db20dd4097417f81061a3c28491ab065a03341e690a682ef020c347832d019a072c76b850510f600442b88023003221443f0817706ea41cc293817f054e01e441e85670032203c0dd806116122ccc16d8b24879b14241d18011074a3b642e78145081905fe00f8019025603140c541778fc21a3c3fe81590152045c0bb870b1e1e05fc308927d107a3d9c27792a5101d05fe3fe87e1022e056405481770e1a1e743b4817f064611dc4308509206a1ad4443880f0b6e11f47b1417f8fc21ff408b8159107a3d9c1af850902fe21821c8c4f109790dc63f380c380c6219a041ced71116008c2b882a910f614140e5832d112e03341d1856d003e006442b86bf0fce13e41b8852b0a2614b481188830186243c8b98367015245ac080851b01060aac5a6437189f211ec0088023003e00646f7886b0ef644cc39d8ee711762102196c61b06e2072c76b832d0f721f143e684f90d1e0e4418583230f7e0f343dd8f6702b20d7c280933911d50f3600f801907990e4630d8371065a1f3476b81cb0f7221ec00f801907221eec1e6c3750733031497043918f8a13e41c887c708f215243bd80c923921ef21c8c68f09f23b643de87c3239202b41b9c3cd08e6112a196c61b06e2225c008856d003e157c0fa918d0ada007c76b81cb03ea1c2400885670abe00641c8832d064606ec0d38711052220a4579807f06ea1cf2196c56d0abe183434781cb1dae15c4011839f100e0e64148837322ce17b47b3850910ee12b46908db3065a36021c8c56d0e12157c306801f1dae072c0fa80110ae2008c15481a70e220a44414839123a20c8c3c18019002201fc2b381bb0fae206441c8afd10151e0e1508cf70ed51cf63478f670d561ddc40843918d1e00442b880230abe0dd41b983911ece140408986870e73208445082b105762e9a388c56d0abe183434785670c6217b493e86d906ea3d9c2848877095a375a384d191214e3f9c57885270686411230dc50510ad11261d183a70a7a46121b8c1cb1dae141443d86b906e221443ec87c109f211243fb861b106e1a2c1b088510d8221ec00880190fea1c44426852f210e214c414885d0e111c4629e918a8c37214435c812b0f26142442583cd08e637e47148347014a3ec440f454d8ef642c2224c1cb0a0a0dc43ec8ed70a9a21421b8c3710c3611243f78ee7103111264ac84488e1314bc3d5461b88920dc476b882d0a9b0d9c0ac84f91ebe0324388877b0f6e21ec39e882b0a9111261b881cb0fa90dc636081cb1dae21ec2b6856706ca186431b87cb06e21f842a68449014a186c0958793104e14243ef87db08e64c1230dc6190ae2008c2b38019054e1f5c0dd861b0542335a30dc1ab0fa111262b6801f03ea15c4011856700323f7c15387d70376112430d82a11a15186e0f38257048a1f4c1458cce88932ddc5b0844916b60e541208b668a9b159c2b68637003e21ec00c80cb0a990dc636085670ada18dc00f887b00320dc4065861906e215362b6801f03ea303c5a781e7015a425c3f6828b18410dc630c83650a9a0dc4627454d90820d94345861b16f911265b58b7105b22d6a0e5c449064e008c2b881cb05ae0a9c1d180110ada157c7a1854d0686069c3438e490d7e146c8c4454d8ada159c22481cb0a9a0c9c011857105ae0a9c2af82a1255618b664c862d1922324a316cc990586324a2a6c3a31e8615c42af86868a370e9c28bc1651c9d113634386ae8893072c2248ed70a0a21ec1d188510f8211ec22687f7023e216435c868b06c23d0c42784f1160d1136428847b06be3e620e5c505039645c441b41cb864e11242b88023089a145c0e581230d263eaa0e5c5670032202c0dd81ca8a2f007c00c811f1045072e3df8ed7107a21ec0088023003e006406187f10a9a02a423d8b6f16b24b140e581c524191136226832708923b5c43d80110046007c00c83470a2e20f43df847b0a3613ac08f8ed90fe240b441c451b8892113428b87bf1dae20f41a383270a1a21ec0088023003e00648c788430d7218b403e9033094620ec28d87f102b61ce228dc52f082611ec0ac80a90a361c22316c3271c19145e193850d0022159c00c81230d2640d43c1807d036e480c0a8444d8892143476b887b074a145c44387c5107a11f47f88793106a22343fe83470899145e19384490a1a21ec0088023003e006431688351492202c3df847d0506145c3f88f07023e3f740c4884300be029430992ed2419145e7cc851706ce18445d08842906b0c9c2b685710ace157c091869321ee0c1a316c34710f600442b68023003e159c00c893b14921efc23e8f990fe23c1c039862d018a20d40558b4e92770c9c2b880230ace00640918693036e467a224c5050892215a487c0110046007c00c913290070c9c28686931d4a42dc90187828e73007c00c811f1fba060c07280c48a0b) (q (ReplayFast.packedGroup 6 0x7e4106820903f6085463e42099916082463a420d83f2083410d91ae95c30e941d3808309422b8422f4b1789c22e7a570cb1703e6118248fc00b2379247648f891c90d70e945708082842721ac0fe82170426344a5b7d26f18492b862508460959b2b849358bde90bb21745664b6b83da380c0488182899341942644acd959a08749914b6783fa31fa49cc08912723eda4f7d2f713de2eba5b0c21719452d6e8aa8b5996b20b1c1648bae96b32f241688ca6969f0a846bc4b4d969a34f24f1cb4f13c62eea5a7c2ad055e2eaa5a6cd4f056234c25a4c0fd0a5110be209842e95c3099410790bc934b1a3c99b49a393462fec5fc49a3934630ec0df8bea9347070c0e68be28aa3070c57042c19dc614b447542bf892240846fa42b78922194a155c2ab056e268c71889a4856f1544155c2b7055630a416082bf05862f8492d8c3085570ab415882ab055e31245f2925b17310ade61a8c271e460ad415b8b9724b630f2160cc2718520b045ca4b0789e63cec6f84afd817a386a4e0c5651ccd26964d28c3517ca0b145cc49a5934a2f8c1658b96934b0afc1608b8e93473c644d182cd05862f8a4d1cc3d057e2fba4cac995116e121445949958922121c4e04551932a1544598800d2379265601e91f70aba39824a8c68f0da9253e4a8894e932726944c9899506c2268a4d8c51f0a4e05ba4d5d053186526964d2836506ba26aa4d2c9a506d626c203ac07502952bce29186cf08cd2bc657881d703ba3222578cd3f03a6328256dc0ab1f612b6629c900295af0a9470e867b25d52b56148924c95a704a40ad8f6c829b047c0a64ad18ef64b3a567c0731f092b3642e8c8b040633fa565c2ad0562330229ac21d0a691fd64ad87f515960d741b4896e95974a644b4420b959608741058c7a959732c41018d1895372a6c5658d37055a3232565c2c70562320a54dcd41190a0aec697470782b20d343838388953314243478f70952f18ec89a4a2b8afe00cc1d64a1b8afa076c6f445d78bae09640f440b18112070410180b082ef16840bb4a198a0213b2506c50908111c164cf8491115918b62c882330e09080610091f70c59282e6d78d1504aa3382197cdaf065e35da504c6bb0d7a3bc484949ef994e0abc64d49dda4b627724f2c50113c927b61d280830fa220ec313846693cb279434286ac93cf0a8475f49e58b12161c26445cd8b9a20fa4f1c2c519292786006807c93bf3ca40a649dd8e42165497449db807a06924ecc357069625c24dfc35113f126663a2874c928f1ae41a783891d8640043a9493b84561e3a49cce77227d155e2ab906291cf448439448bb848e4442379c6f30de2028a450c57d0386167c2de489f81d208e244ec3dd010121ee0a38c0890ef19642ec86308093034c024486b90d6087c1058cfa90d733fc1038d4490bb083c10b81fd18f921661638d8a9097163472948498ab2156c3174843891a124454d483b8032007c06042f185de0bc427648399c321dea41ac8350912121446b483591aa124454c482f89ce1b4422f482d905a372c2148dce87c30f8454b445988b214a2416c42d084e375a415c38d1d361b1a413c37924120dfa3cfc53d087d08063cf882704022ea41638bca8c5b18b46498c988c5b327431648278f3e080415f82c3175902c62eb825901611c7e349868f070102c6884871f03d101260248261010e02c2411c6971ce5208617b8bc6903f4d649904819a482029c941449d893a152a409c1011fdd1ef6052818884eb1ef4429881f04ea1f023dec7bd105e09c43e347bd84e60a143de480f8cbe41da405c35b256d201e1b19312837313ac0dc47fd84be41423fac95b263d1cf627d8f9a8e2300d439e4069805201a237cc52f0df1061e1ba818688931a6c65444258afe1092054c0a925b504262248108872314bc1c843b18b060ec20ffc1ff0e211fc6297888a8fdf0b94152462380be4cba20dc41b0c451efe1d387be8fdb45dc04147df807246f23ecc22b1c11024e04992128fab14e474047d3a2f2020a3e8d17b01051f360418f3e85ff0bfc72547c58bca410a3e1c4f91e2514c627c8fa8885f14c421747bfa542020a3ddc4f724cd1ee627c8784876300d41d847b78d2216a487f47ab9c821a1a3c1c4a31da105e614281790716135c76d4767850a491c1c685130ea63be481f473d8b0642040c64711848a022c89f4535899641b47db44cb806210a4069809c81fb03f459844b58a72132a258c4b10a6a12d2384c7110e124b8c0e281cd19111c463888cc903a20764666471198da31ac0ef8c708e1306f40e188128db3177c748465b8ab626fa31ed0bf175d186e23688e68a9b227444f8947091224e2282c0f1229203aa277cc6518b218f463144bd8a1a3f720bdc0ad06ae05ea25dcde71ba212ec5eb4477a5da4aba225d0dd0ece1dea1e6c4f71f2a1d942a6439d8a1210321ccc0ad0c320dbc8f8817c8107020c424432d815a4d0216dc53922e5072e193839c82ff01849a14139869e04e20bbccbd040634a2097c4a91691030e1bb8e93025640e2041c50510ae21ec196817708f603340e58ed7074600442b6801f0ace00640bf807b01061f6c3e8806503ea03140db87d5015609b456b8acf159a2b4425a82590cce2b62041c1cb065a020c0bb817f025e1a3c8d580cd0022006403d887b0ae2008c00f855f0186) (ReplayFast.packedGroup 6 0x15942d59334850322dc63e828104da233a45bc8b7133e26da6a6c1f703dd062e5598e2881472acc0c5409f8b820c12001c09f0006028a429c693065109e613c88528deb046c37a4d459ef243f26a0cf7900f101ae014806a9a7b16d480847ab8d5e3f9c34786bb0f5534de03e80810a1a4c92698c4e10d59001639280049a5f160c01a83ad216a22821e3c3dd078d329606680c08407080c6524d21994a41b40c64ca5806239ba307c60f25f924e62aa90628143022465280a08f2b15e449c8cf90f2a000c377809e9a33051c682402b8056449450d48e18e4a22ea17ac2f509d9235646a8843890e210a30dc61b11c1345e31d910e9a27070c45090891f6d342e2c8822f228528ae0198e3507591bce0198217085a1bcc51548d983ee474a46ac8d5090a236267fc51d249d33ee0a3816899f3028c71d92fc99ef15e4216809a99af07dc30548d591c2122c46a4cd3810e44a263ec38518f925a6876896912be0dac4bb4a9787ba12ba4e5c59f152d26d64e589b5151209bc4ff4ccf9fa22f5a54ecdb11b6d179e2f38caa94cb3e4454e84811549291e24088de946728cc5328349148d249644d892500ca241245fc8bf00ce22b2666c5df0bd23a3c0fa4cc9961614a247bc8f911f60eac47b4cbba1c2394a658c36706b6294a654c5e91bd9329672388ba994729641b38980994315747444c478bce1afa5f2cc47043a2f9260bd253182d327e0e38c7296c3083c5b041a1a32a068401e814a8f6f1edc9a84c9d8aba4d5a4d9c36f065a186480c48cb936622bc03388ca9367018c03089b293d70d944f54c51893231448e64c998c3211c40559196992f020c05d82490fd93256804823e992739b48d284ec9917002c6454c9183560b724cfc271133d322e20c8fec98fb09ac140441382f602b4209870c98f7180463e4a9783824c6a49cc579152d081610289388a6b021c29a44cb843a132a407c0e7101d19063208c7a943700ac50d4a2b885a28aa36cc22b0db1109601684249913015496c441b8932106a642c6250c42189c04185749907039c79646f586be1bd22d2c5590b4931fe0fd932c98fb147c93649f789ea4ce2265c0870995187e4fb861e98f7097c7034bc3978628bc1a58a6a98a3139c34b8fb888271da420946958d2a486a09ac31b026930ae07f89de86e713dc1b9469d8d3a49ca3b8c45509d9104e209877093bf047c77089de971f0e941d38b8e98473cd47ce4be798a22f9c15d8c2a982b0c6c3dc4bdf982a308c15d8bde98ef0d6491649d993b2258a3b3c3530ecd31d604184a103f531c628086850b921ab2636c4f70a8931ae25492288ee311ac3b84c4f86ae48ba55ccab914593126030831f0279098e30c8262987b189c7f34c3b9dba4b3a614c6930a0230a41814bc386b22f0a61ac31b09bb3b0c1c484dd09aa3d2a618d2531ca530a65fe8308984f118404144cf8752133a610cf010ba1305e7288606981f0d641a7895c98131a443468506860f2f141834a3386aa0d3c5194bfb86b24d325fcc5cf22c12fbe2e7850922c127de1ac89f697c70d644f84be18d264c5a5ebcbc506092f2e6d28e9b142d2f262d68e24978f04840378152934f0c544d34bc589da388c9854bc3869e27e24fbc34f13ed1ba63588e6b0d6902be37480ae978309cc987482b8c320d644154bbb8c06441a5ccc47517312b0619280830a1a1a3c2e786a71e9a047415142638156098a08ec015023a401a1b9c0ad06e605ea4f6c3a713d918c62b286308f4f1dbc7f3473585421e9c16a873509ae13547024ab18b120ff499e493388e624ca512c5090d5918c62b58630944302ec7c94a1784e60d441c5470184e612143284615862a1c0478f450b90b213b203bc50b00ee4672309ca210c262ac430a8a169443289456046138c32184c5104bb98ad215bc3184baf8d1e43848b14bad8d5e1a343434a098b461ad234cca090d312eae96e8fe693334b4c1c485130a2226625d4d17f0ef64a4426b84d51e6d2e9e1a5934c9333266419a4ba5864a1a4c975466d89520a3c5d280f3028e1804254828f025e3d5c3364ba58c02047c2548ba5025d1c3e387903e974b0a3c70f866d974a03cc07890e3220a19b25d2ce4304712e8e03b85d090070c9c286901b10052e7e1bb8a091d252e660568fa6972f04bc3909256972b015c0654b8f88ce020a4d3c35509f20e245c78ec081bf13e47678315134e04643d887b51e1e3be409e80df0a912e3e28892608e1f0a143874b77850a3d1a1c7c31b071d1e8e30a82730f45269e76783151eb5259e13f831f00c20e2c761875109ba13547ae461792ce2aec30b8a2e92cf185489e485980ae14a422c89668763402c1d84465817638a408f80bb10b212840788e29025613ac27290a908c9240e4d3831b061a240a4d3c9a7062224125b8cbc3193e0ae46b44acb89f23d6242cc0bb09420a4407844658176128423184650a4a3c82108cb711596084442c4b71855a0ac465d486b90d635cc64d82c71b212b2e6418217192d274e63382d1174521ae5658ca7057636b2124c3a710d5086e28e85210129085610a8ce50486331a10ac2410492346a0e2c1c50412450410a8d43037a337a10ac1bf13a507166538c8f03ba071457d914118e508361048ca7191e077457d420984122cac0e88b208413075c80641fb874a0e9c22f808283f3))) (q (q (ReplayFast.packedGroup 6 0x135427c84f314890ece1af8363123224547ec81ab20f231521afc92314c628d45f989f8865722a446488c705420d7c7ec870b0e7e324446243018b9e416a137cecf12990506300926312ad029e1a18323064e3b5c053814125f60a2c4e68909135226bc4ac899504de27420a0c0a71dae0c9c191830b0656472c0a0810112120c044d4432b9dae0c9c191830b139a242445c89a9135e255408c815906be3c247ec89f702021c2c06489c91e1e1dec1d98df113761c744e140a7814e0a2c97d8ed7064e0c8c1a1832b14c625245628a4511de2ab44ac848904de2b1a195c0a705164bec76b832706460d0c1858799065615344638a3f0eb23b422a6c30b06860c8c1938ed7014e4bec1458799065625647678375213615344f38a2c8a9b0dd40c3909b174209bc882910309222754462432b923224f42a690790a5e09bc4a6868b1eaa0d841954799946a248c54f88c885170c9c1a1828b23963d848f7853b255a417c3cc80371ae2062a3ccd1cb05160d0c722475993ae3842195d0850f62135c78a426f86ea061c84d8ba107364414407919a814f3b5c19383230616029c8e58101028209bc1808a45146a292c782896a86030c041958f0916dd0cae4ac898e860325c45318e0b14d509be48c892311fe25341af87588283472c145832706860c8c3478e451ae2050471d830101e1029e76b83270646029c524898d158a299c4a588f106be2a0460340a7864e3b5c191830b06560e543cc826f118e29144b580a713e109be08c826f14521b8c4624799923209bc48a432b9dae0c9c191834306161e644d88ba90a7a1d5c1958a45146a292c4b5880713e10cae6258c3318a60cac4f44ba9975228fc5228a351496453c4b54ba99752262c5318fa5158d2ea608c8ecf0dc6382c45449b19292248c47f88a3175225323ccc34313622542137c26f0f312dbe4ac8ac68dc713e403086e31be91d5e77b875705451cde72087368deb1ae434586f4923f08ec0fa891f21a11d6634582a10eb11e660d5879896d330945ff8b6f038e1f7c57749e9a0c227a44fd4b1987562c623ccccd10f3244ec89c8d031ac6097c5b44c9f9dba3b6c97a8c9e9dbb3b6c57d81bd16113b6e59092f5191d3b465248283118d3b3e5258aaf0df223ca708c52f1c213b368da87b895a3404c5684e11890e3dd25f9c4f9202a38445f940a7814e0a0a41dc83b0fd90d8e1b1835f13e127867188b3102a200544f04aff95fe1512765cc3f056230ca6d6c5670ada18bc0fd4477815611da4efc28f1b592336466928c823b04744ef4e4b8a82122c2dc8afe85b342e46194161987e30cc16c8bfe823b047c0b080ff03060a9405d85650cf60472722cd7101d525063488f7c8507018414182be9267017c15f447788f6186423b4931926211e449949319282122c4984dad8b9e489264ace4519292a7e37c8a588def186437b41fd838636b2050c1fd0141037e1aa80de94cb299454f4835819a20d2669c02919a5345e2bc8d1697c31a347254b67864a2f82467c68d119d2b062e18ac08e6b0cec39a421184ca084255cc6911e9d098e1b58262841f083c5b346178c2e2ae4564496d815a25b2405c4eb1d1a1b521c5c35b0715200e2398a7687070d6c40541cb8522200c1c181ca9d8301844dc4ebf88f629da755c1f7103e1e3c5664367869e0d9a1c5c38b10171d3440580c91da6144c2888eaa9d1738a474592e094bf3b7c52f4bc186ae2f0269ac50117892eae69a8baa9ae714043564c23950a37ec928877a899f14f4611413787d2133c09b4b6b9a6a2dac2758d729d7316846314e9b9d3635826a9c4811aa53ad68028f8d0d5d3ace59a842d16753a6e2168d569d331ae426e4e9582b227da5ccc8a9146e23224b6cb991f86403a068cb8d01a235924b4c96d12d1027e8d0910b013d303e1ad8c0e983300dc8274ae9983203645744cb194a6256451c495f99622a4a1b3c36712bd32c665889749d270d2c4b24e8b82560dea744c11b0d1646ca628c1f70689275e08a89d6937f0d244df43b9877231424afc36512bd3a06809874d17f533e62148cf89cf70224015479588521e5273bc499010139d617982f49ce7040c7d74e6f8c3623b2712ca7914df389423f846d14dd39ae27084e721c1399e238848714fd3996043802a953f2a7c5508aab08d62ad2727c6cf0f892a563478a2481f703ec1514a65952a2992725c5010d061ab2613c3a5074e309a720c00d054538ee68c90e71ef2014450c45a5880200ec2e890e70b4938d62e7807c905f117c41783d520213896538846b14fd34f67938d3c860314241804d319a6216d270dc58d2421350601b8d4098f3162c320c641228d2a361b28a8c8c8316a4895805b18f117de27e86408be717cc2aa85f680bb13ac02e4e0d87ba12da143c0d5050d38260268e8a9a6f00040d641458d461aac0a28f651a6d381e28085091c85381628f8e649bef147c7e445218a423fd26f6c18306fd31e602c8c789b9f14f491c4db78a12020245fd1ad0c6920d62478834829f053c45f88989b67051c87f4db185ca0dea6d7c50d065136b62cf857d1b4b16ec6c5d08921e936068e786869ae74b743694d6b9032258a6b4c57d03b6455c50d4d4f8d260bb435a4a119422230423d8a1298fb167c2dd49b78b463a524cfc013001601fa467c6831d3122de82f86348b57) (ReplayFast.packedGroup 6 0x325c41483a3018204d43f5880522e20d8c7a18357070222146264135818201ec445826918ea18443e88c9706c604d2134c0c100f620cc1ac888b09ee31d430887d1192e1fc423f844b08061f3c34591710fe504d61d187dd0ff63d0c71b8aa881830304445807b0fa2325c0088023003e00641339132818301ec4198249014a1f4464b888d100a0d8c1ab929d10ea03243f8847f24f501ee3e5876700220064060826900f604d48fe886684eb219c134c08307462fba133c4f906b63a8478e87b50d8e18440fd8b8f08d2029441c85488183030409ac7670fcd030676b88910f961d9c09a84f51116124494887810f3a03042f5826704d2193c2268611171e02941b882be81830304866827504d31f2c445813509ea4a443c386fb0a5a124413481f704f20a0c3088aff0af20a6407080a5010e309c25b83dd056e28ac73942b7885a39ca14cc7cb1116124409a84f50a5a0a0c3088aff0b6e0a641d1805f00c63f4c43342838f96222c5c780a50506204213cc7cb111604d427a92910f021e7424883a3056e193c2db861103f62e3c96f80a5126504d644587cb018213e4948877f1e1e12542268135109e0a1413c413581821d9c1d182db0202215c1b88134892b21cc3e584f925221dfc787829901820e8c42b888322ea0c6c08087b90f86243c3c98840889b020c1d183a70a7a415214cc7cb0182215c448850910ce1404284828504f21d9c008801900f6018c247829911862baa14cd0cd0bd6222c2478063050a020c1d383a51bf60afc3c080a50f3a4a04233427981060e9c1d2885f10fa018c2478df5057e1e04052879d08ce309c30884b70c9e17ac86642698ada157c30380c10ed609e414c90cd0bda307a0c3c07306ea0e4c3d640c180e603040c38269089a199c14b444d83f619746d64269830e01cc06082970cce1f4a0c3c0c100e609a42268fcf030e1f4c14b444d84d2056c2af80c10ece0e9c2b685710d7e473c956868702d20e5c35742698032008c039801f0022454406083a30ada15c42af84950d7e09a428d839722ea113224ac0730ed60064011801f002245442d0856d0abe27b43038c6284d301cc3b580110ada157c0d390c104d21832060c0730ada007c06081f106eb01cc3b580110abe069c42e41878106056c8c5818706ea115c5d040c180e6020c2b683a5003e157c00c860d0c0e14f480e8495268e03023b3c55f0ece01cc00881a707463d0c193850d0ada15c400c86871c921efc1458f451c6a3bec3db916c8f7f157c2b883a31e861a1c193850d1e8a054a3dbc7ad0d7e146a3b3d17110821edc0088023003e006489988570f7e44041d18f430a1a020c1d2830d11161f2c441876711222fe480e8c3d10ce21cc40991a28f7f225c1d18f430f6e020c8b887bf093a20ea3dfc88b0022008c00f80192266210481388828f6f0e8c7a19171023e37e441983470f963b5c445885704e22104186838d24be220a3d8c03301411eb62b6801f03e208f213ec21304761daa13dc37d12d22f9a13cc27904fa09ec3e047a18276151a24ac0830fda125461347998ace00640dd88330ada007c0fa87f519fa332c12b8b6484d3020c41d84950f7d099e419827500e61dac13382690f8d08f611e90c10ed51d663ac895d13f60d6c4f947598eb20d5c89b475992e60d644b74757869a3a4a0bec34905420e243a687530e8a3be40be85448e8705cc5c047418efe3c3c08c902a8a630d6c298473f87060d6c1c4472da5e62fc2385c3110f8514c618d85308e073abc1c646f9861a3a722a1c6b906764aca19ac74d0ea61d1477c854302fb144c288833482ab4a8c0aa817c8d8711ec27c92ed1f2d143e23d835908ee14442878adb09b21b0a37bc74d0ea61d9477c901e87ff0fbc1ff84ec839b073463e46cb96720704677426184c231a412f8b5284c3098412c8b548a9b233471244f38ac61a74210443f8432087c5f64417882e10fa264c2c718cd043e281810e897f178c264421d97e20874631410f821e4872241c7d518410ece34981230f6e45bc5d2439b8106126c0fd436387463bfc04143438686235446b8a4711d90d7e3488a088687210c41a8aa109062aaa195c36b19310c0680b84be80e701cc1a182aa85c732a40fa428d854a387433d86b085172eb435a426f874a0e8c203426d8a122502131c6910a124aa20ebccb91b4e075c59c41aba3ae49d209ed2e71fc104ee297852d1551029e0818aca80e704f41458343014e0a3409e909502b64bec773830b064e3b5c1cd834700e604ec45c89af13a226a44e18909139a1a2c583413b827605065318a45158e25644a4413b84de04ec4638919147e018413686f7090e29045728e77183904ee3cc86b90d16050427c82e30e861cfc38187b1180e1b2c5be861111d20c0446d80670f4204ec4758101213d050634581ab114641e413682dd0e821cfc39687b104c61b2c4a186110602020449a814100ca14ec3ab8b128283251449e88a30102480449a8065163104f6053832b1dae0c9c09e80a70282270c48488b9135e25544e687ad134105061468343028104f6053813d0657472c1468343064e2e5c6b88e451c5a00dc2558e3b192a346435091871ef104f618580a706460c9c76b832b051a0d0c09e88ff131625ac37c8141130104f6925835f02b20d8c1d980611ebe1c2c787873f027a)) (q (ReplayFast.packedGroup 6 0x245a1c3c3dd0ba10e061b38a0512ed0dd65398a7114fe11d454443059c460c121b8c9ef0d062c3429d800f182e38745988693024e1ad4618801120b22eea1b4c58d25a10d8e8ec8da7194e34446d58da103aa0d1606e8e4c867f323c6a182ad1a710cd665b82c71bb50cbe61f84c917e10cae28686b285b701cc299807319420b6c93a82ff90d647dc5ad42db80e609a429c82ff09a20b6c30385e30bbe0b7217fc2690a7201cc650862d05fe305c26291f710d50bfe31687d905bb01cc602876a857f004480d8506856f01cc40f876a853309e48c08936850702448224279887e2f92134c26900e64534039876b0b4247ac631427580e64532137cbd5055e3632134d1eb0031084654d821116c1099e316933f23a50926133824904d211c423d8aaa84d339bc133c8e504ce11e423e88de84cf239446e84911549092655a861b090e2a9a107c20f1a02323211bceb90ed5084e7e5843c83f31a3c349837a839700447158ee12361003e0078855108e099c19c81cb0ae615bc2b4801703f21f9427c8a37063605f4400883f02b607c40958bc30d7e225476f86b909ba251c7618881020214bc34491cf10e2286420a92ba83f3099c00783450672084c0e5813103f2200411b824902020434440826910e23fbc432907f0f9230ec18685cc84d33f8c3368d9326510926848824883f30d340fc424984ce0ce40e58573032a15840cd86871102092439c42678ae606542b0819b04ce211c1378801146e09a43f2426f908e099c080833b04de20fc2e6869303e204ac3f2925d112a0c6c1a38e9884df0cec0cd82a11aed09a60868687208d099e0ca819b098109261858ede847733c412c8de28427211c0e585730ade15a42b08213111e20c419d834b04761f9427c831b0b9605f423c8491107e21e43e4812b238108ee2e68fe3014a047c139834b06760c34150838713321d343e4873b0e8a1d948e082dd066221e412c8479089e134c19a4237868e0d241a5834f046e3e1c3f4423783e2205a109c801146e0d343f281f983f21732105cbf118660aec63341fb96ee4a420fcc11b0df107c634d819703360ddc095830883973b5c44441619cfa18f2010c199032a47bc105401d846e07e43b5400f801e01cc3b58199032a207a007c011039615cc2b78021001e00742b08393072e0bfc41f81cb072e065c0cd8160839701cc3b581f103f6072c40d8199032e282a105d06b0ed507c6039876b03e207ee19f884683e301cc3b58199032a066c6568d7720d60ab41ca8d94839701cc3b5833f0332066c1974187a64a054a09ac68b065503063a88f0f0e9a3b4c0648f5f1f761e12041c559214901ee052817e80ef004405b8129004a0b9407f402380220664818401f9eaa1ebc3a3836100e61dac19f82a1003e0cc40ab81e7159d007e19f9198803301cc10e876a802300440c3813500ee01ec1b180c1155221fc42f84f70415004603d836310e60e8c7a1855f00f60d8c060856d0c0a004404188328023004429d81fb117e08f2008c0110046007c00c8e2e8107061c0f880c10426092203bc07700f6020c1d183a7074a126c7d980e3141904d609a888b0972072c0fd861100f601dc1328363018214b411d885b10de392c406423b89e203041058890839701dc03d8363010600441d381ca841707c40fd861100ee099485784850f021e7432888330416219c2dc881083f701dc03d81fb01ce2e3a0e5c5091f66038c8ce407783e2072c060883300ee08ec124c7e301820c6c09a888709f201ec1b1886f0fe20ce42a287870eaa0e241a58844847701dc41981cb00f60d8c0c38873042709cc09a83390fe2084c2a087870eaa0e3c09a87f1042615043c3875509ee0ce463b8bc1142e1fac3e78f6f0fad084e24281350fe2151c13983390f0e1e043aa879d04160e3c3ed420b80f6020c284849b073609bc30885b70e01061e09a888a80ef20cc03d8363026a030404183a300223d0c03b820b110e2184436887d04e6061c6a9420b80f60d8c041801107463d0c03b8571004645c415380c1041621bc431887f21860eac7d78c2d057a0e42105c07b06c6020c00883a31e8601dc4198273030e3074242848b10b5061e41982730416242c0419171030e084c22b8799030e0de2109c20b121645c40c383790abe15c41d18f4304161a1c8c7890b0d1e008c8b882a70db6256c8d181431699082e03d8363010600441d18f4300ee45c441981cb030e03042b685671b5a18bc64b84690702082c09d8213112622141398c1a84270d6410982732139084e3ff8ec91491082e19c81350182221c4468bcb1079072e0e5807b01820d8c2b6855f0c09072e0e5823b0ada007c0fa41f1830e215a0e5c56d003e07c4109876a830f030403d83630ada157c03986090ed6004400f881d106607c40d38187041617b4694825519e104d603d8083093e152a060c083093a072c09a8275018201ec4198249014a1f4464b836304ce21443fb884d06de1fc423f90832539099e03d83630ada157c039829115c218341ba41cb80f61f4444b4135818201ec3e88c97026a1f840e58850826b09d4060808300f620cc3e88c9709420e8c1b187e722e23d0c0e58381106e21348b2847f1b720da43fb40c180f631d430887d1192e20a41d180c110c21fe443482671c6e1f6c7a1885e81830e1403d88330fa2) (ReplayFast.packedGroup 6 0x3c008815b21b214ec0608e2b08ca05ac0e5843f09ca06041cc8093041e003c008853b02b605ac0e581811c5643641cc84ab06d9024e255800f087e14ec049841f05220db61478d0501d50a4625f8c5106da0a4442e4399801e004429d815b02d6072c0c0812b09d613a42728e2b21b2030407880ed0522341419485cf22b63dfa1b6d2530c19083e8e78781012903060ad8e2b001e12a429e8f7b0182127421f84192455030625480c101e6083c21e90e30ce5083e0ad8f7b001e15a425480c101e600dc82f860111b2137a060c29118a20a3a05cc0b9001e0ce4107853d078211340b5836d018218ac22540c18952003c037810101820e643d4898887330e643d4894487333adc5428531158503060078109095203044c3897f08e63162060c109020211140608943126a11cc1cc8914818303045418a7508e60e645014445929a2a4c55d8aa3182a11cc788436d841e14f405c844d02d604041e0800f0672111429c85bf06da042436492bf1d9a1ee42fc85130dfa2a4c6fe8a4a8d9324b448c92bd126917e670580c1147116fe47f8975131e269c4b54539841e003c1488ad52476012c315905f0a721e0c682453980e607bc26fc13f103d113629e84a90a4a057c915829115aa444c91d44458a7a12a400781a1089a1114080816b0a4a48aa222c33906da25d44b58989061a14b439a897086db14e45498a8314722a14345836d023613c482b876d0b7e3b4c26f877d0d92111439345398f52290c7448ac28783083c254800f1dae0ce4563898b0782068454589cd063201bc52286f514c501be226853d0246383c1928ea51c3e01bc64583a287833b5c4a48ed713162b1c10780b907822af43b98a4508961bfc545444b8a7a12a41488ad5206a48ec0258c8b01950f0676b8ac7001e0ce4060862b1515030608b835b06363a7c1c481570182040486b40b981721194107c981155e3b5c5568339041e29ec03981a1127a29646518f1d1d4205643a491bb1429083e1c1835b07120c644e140b98782128420a853d2456128420a800f1b9e1dbc77f8ae3017214f4148870301e6083c22591f90a510f0620a85390f6e128405c800f1b9e3bfc2fc83c115c6099c62887030a520a448f2820e8f97140461847c782b641123e1c10d1d491f0677b8e31174907de0fb8e688ed707dc64e42bf857e1daa3dfc91f0ed512fe0fb84be8f6f31ac3b547b593be1daa039c0730ed51eb60fb8baa8f4f07dc5b545cd8b9a1daa2e3c5c70ed51e760fb932a8f33227c3b5413f83ee04fa283c5070ed504be097876a8f2707dc748478f98f61daa3c2c1f71cb111260fb84488f0307dc96e476f9b261daa3b3d0d30ed51d8e6b8876a8e8b495c3b54743a52a1daa39cc1f717791c0e0fb878e8e0307dc8a6453383ee14ca37cc1f71c051b660fb90668d8f07dc73c46b39c5a1daa0f9c1f703e517f62fe876a846708cc3b5422f845e1daa118c2310ed508b6116876a845708ac3b5422984521daa113c2270ed50886110876a844b08943b5422384461daa0f5c1eb0ed5068e0fb81a2834f07dc0d3429383ee0a4a14ac1f705290a5e0fb829683db07dc0f645fb8bf61daa147c28f0ed51806300876a8c1b07dc306423f847e1daa11cc2390ed5180e301876a8bff17fc3b54235846a1daa34cc12b243d13d627a81030c2919b61d3866c8767048c1928ea51c3e0eca344c2710e064d32343c33b14cd19b6268811c8ca3003c1d1464f8f0e4c3c3aa870288e311c464c84d915b518f65ad8b3113dd08de0398236800b395c002462f8d72298a315cad509520a4491d804b08963dec0d081091a091276007849c80230044569461b80221d0a305c011185502fe00880be823b004408e409f8022027a1dcc011077118260088d3c8c0f004441745ed802242ca2f1c01126a5062e008818a8147004405145df80221e9a2e6c0111811171e0088bba8b8b00445cf45c180223c322d0c0110d3115d600888228a0f00442834573802231822b8c01118b515b60088f828ad300445c2456780222aca2afc0111701151e008934a8a8300447a6451b8022477a26ec0112611134e008931c89a300448e144c980224a3a260c0111ce1127e00885c4893b00446ba44958022436a23fc0110b8d113e0089204889b00447fc444b80223e0221fc0112361104600885c0880700442084129802204a21d3c0111fd10e96008862a8747004475e439f80222be21cdc0111d4d0e560088f26860300443b7425d80220972133c0111c4108460088574804b0044012420185220e5c16d41ef80e614ca0f1c5bf06010686193801100e6078c086810b001e08441338e21208a0e5430581a1047a07bc2ad856b0d0e08021cac291073d099e2868bc68423078c039876b0422004c133829105b607b4490817684cf084400981e300e61dac0f6892104ce2172108c3950422099e03982670ed61e3c40f421183c60e54086810500e61dac490885d03de156c2b582a90d0e08421cac01103c6003c75e816702ca0414039829104d20b6c1ca84190a51078e0088075029601bc0f1829102d209a4007876283c700440a5806f1fee01d4039876b001e06843b1816925d60adc36c8acc83af075c0f181d903b62caa0f1c1e3194d0e56008800f0a46149c7028df701ce00fc01292dd01290e3e6f58b5a861f240c1878319063a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c942b64121845608cc11880731c3608540b28167041a091c435927501a219dc7288e530aca19d41c289c11e6a10e420c833504c614241458121038a47cc5eb812b104d07161bd830f038a264c6cb42638dd23b5c1ba886b067e1a9428683630636252c4988912848f08cc10a8e31065d08561b889ee841b140429d88cf0972386c11582330462003c0b291f7067e21ac7288e53098e0844211826306be2ae4873820d0aaa0ec464087b1197d06e633d91f681a31a3c8b1800f24ea159433b84cf0bbd02863a08dee806b08ac01a80a118260aec1688681001e17f430185c1045626841238243048203440dc86ad042a09145bc850d17162d0c1768f791f3d08567818dc71042363a068c215176633641728ef6814310dc211822b0466320465a8033014232fc0688f0318e609044d040d1846608ac6408b57048a268201ac00f0bfa180c2e08437084608ac11982311dae00d41b492750d5219dc0688c81196a022458e8725117632fc4e0863108ae114c5ab90ef161e31ca068ced7046208cc1158423086e00d433b843101a235f415c8517179d034621884230456063438c86ef0406343415c8517176900d66e98d2d1982063404480350e221c4c38c83dd0e4a1bbc45d809d1bce033481780d08aab2bdc6ab8d1f014237422a4c1d5076107a664f81e9167a2c845888031014107a631181e91a3e34ac6638aed031907a604482030dda1bac38b87251bd215540f441b98c0618042d485d103720fc219ac335196e368471882ad1b05061e1568da082431a7c00783a302421a940c3415d82ba18f221cc4391f1d14968368002866b0cd46d044d78bfe003c96886790a020afa25ac969242d12569118472891714b4766447585da0ca2239c95500de26e2227c86b06521a4c512441f9a3a4434692417b8d360c220b0c161193605ec6c8437196b6386c968850106e10e666e48cb305a22f321c4c9d317e10e164f7886b23ca145a1b9ccb717a20ae46c1417b85a22efa0bcc06f131902a676b837500de02a4562897d08e62612054ced702f202a423a897a82f3122c23c897882af03cc45640b9846203ba054ced7130629fc037c1570ace0ce41cc834d00de3b7c18c852d09e24c3c05c80a9089a49144e741578732159c0378dfb0ef603242968339069a13c49878265146e02e40ac800f122a3bf4627817b02f2228a037c06f06320e6451b80a91392055c3e1891482af0e6418c8a3702b20ce477e8157121105e64a1841f1295055e18c80a9001e048c24a88b880df0e6451b80a90ace05641a6800f06721c1c74f83890a5e045426b874d0ea6032477c854908d2055c4a2813b14463bf403788ea82af0e141cc8c510ace49fc51b80a901721a6c0ac800f0672055c77e817b02f224f44a1844f0ede24d43dd894a82f31254891810d1e86140c7f8881911c612d42c9841507aa0f5c1808267239d055e48a8a15092a48dc46292c3141d02e61cc8175070a0dfc1a68c528153055c19c80a9149202e44f887a3149502e61cc856702ae02a45248a3702b20d3419c8179070a003c4f888c71232313c2968525148502a60ba838507320de42b38159069a055c00780b918a227c45d085a10c22189c2ff8a4106e602a451e87b5118d02e62b3839902ae05d419c89f114963b8c39f86d71d0214bc15880b9118d133621f84cc8acf16fc76b85671291150617285408beb0de42b945678ace17ce19281230d2614345eb83250d2617cc0828ea48be72cc497545bf946e0e622c8ca371291135676b88ee8733055c51a84d50b2216fc2c8853109aa0ce41cc88c913f2299c1ab8efd0a261c3a2dfc44d0765164653583390a621cfc18c89ae8ad33b5c4a4456782ae14e676b8a4489ab248c29884d506ae27e226ac33909f2045c18d903a82af159c29c830d02360d4c16b83391d8a40f476f8e9f071213540ab874d0e760b8483c90d914c1159e186811b06a63a7229cc30d02360d4c74e85319dae298a292c10d092a468c40544df99ea31cc15d8cd8893b0ffc963446586fe1136347850d001e048c1928399092a333a225c62716bd111614780f2883f189c26e90a083d713e479c40938d1e31c40078c850bbe1684049850102b63b5c84881110302107c872826d095d0606088843f0316015c2f14095a1223dbc280868f0a76056c0078e2b0022072c21f84e9030211140f580950a460ca4369835f1f3907ae848800f002238ac21f81cb09d206042228c511ede1404347853b02b63b5c11582230bd2393c0f580f1239e27949a284c715b212b423f81b30c11111629d8afd083a2bcc3e2441f8256159c0c0837b012a32142918fe6878313ac0fc8df887331a6c091850d064a2e9476c89e117ad0db62bc859f039e16f20fbc5c7088102de31988491382288491c83d503ee171a012c025019a108c29e815b02de05ac3168dcf016e089c11686330c2e358c6f18d2b00061bac37887250dc2041c2f98cf3247a31e46ef40b78a7a056c0b780b718a10a462bf85f4816f14f40398ae3016e14cc22040b780e614949ad816a8083159c0c140258082009425486b2808301045718025095210f468580ec808312a40788025804a1c840974025804a003402084a915c610f2020c591034e1802012c0b3016e12a40ca8025008204bc299843c841f3b5c54540c1976e34e415e8d648127) (q (ReplayFast.packedGroup 6 0x75406680930afa08ac01890f50e321bbc04c808918060aec608409b812601442db86ae8127026c01a80510afa18e4049859b1b49024e01a809303d203740db4093813600d409681e90c021adc028857d0b6e18e40398157012616ec2a9859f0d6a43fc6b780b9061e2c0c1f18cda831b0f8c1ef8b2682af15f46c540b98b6e00d430086390462003c2dd85530b360f7428386770d0648d428b80b9094203c422d8670812700d40f4812d013601442db85ff0c72003c049815706121684095894f030f07f46724157864a00d4039816702ca1aa409686010d6e08cc00782ef09da055c93a80b90cee30f422c8dec82af15f431c86830a0e166c4a083d90b763ba43c58715031a2bdc6f440b9a4ea417c33b90990a2d024e039832901720dec0498378817301cc7c38472813700d40f48051046207540e18cd1030e2c5406e81bc80a307a401a82330462014404d80b902ae061c06e81bd15e22ca40e88b1a837b003c01b91310aca43f415f41878d522ff20abc157037a0aec6b68d3317fa074c0c38b22837b357416f81d317fa2cdc0c3c037009e43f205cc051013602e40c382bb1bc1061e028809b1b11055e15682c71b0d02e6028809b03d200d4300822b04621adc05c8187055a35ec6998d0702ae02240c686570e2623846c241879a7e366c687818d01120a043898d9f0e4a195c45d8da282af35fc6bd82811a6504b600785cc81bb003c02c80dd1c462f1433a850681bb005400484c50a1a044a05cc051013607a409680b9036e06cc2b285b305e60372096c4e317f902e602c805b0172037650c92748173013c02a80350c021adc31c822b046217ac2b281b505da02e432b91a91bbe349c8568e4c817300d4300822b046202e406e824f215a055a06ec40b1ab235541f08b1a813708cc11880dd006a003c2d485070bfe17ec1188073013606d489881b71cba15d402d812d030e1a9c10441878cfe13b4714837f0d560c0a04dc233013621ac3558bfc813700d433081e90c021adc353824d030e360a028c1e9006a180411982630136195414481bd00a21adc353824d849a0ab41408d7c849b0a046ce405189be014412689a0837b0a2411981bd03a2137c3538cde851308cc11880dd97be1a9c19f409b813608c46af409b84c607a401a8601045608cc118800f00e6026c66a8cc505760ab401880dd011233b466e86b719ce160c2138281013a1ddc37681470eba0ca41d685cd0d523a8c1ee8d188137098c0f480350bfe180431c822b037a037414082a904820a24399872f0e2e1c9404d42a99a0e0aec20f428181ba109c292818c84c7317c01a82310cc2356c67580350caa19840f48601045608cc0de906f1bb2348c35b80051b961c4c8254093806a003c2e68601045608c403982630aca1894338809324ea34c2131c03502ce059400785ff0c0217ec28383010bbe13045f08517232641c484c8fe30016044a123c0d9013108561ae836b14a908362328b6683d308cc39641ab8eb20e041b3834b00de259201ac233006a1cb401a823303d206ac07e838883d314ec1b48388835700d40b5419f931201bc542412999022ed41688d2c82431fbc83e82a881e73e2433c80fd0fde0612068c233071101466c782bb1bcd00d607980351dee01440b28121045608cc00780730286051c0a480d1019a19b43fa83791a3632cc6bc8b3301120aec0158dc90d4e3702068c233046201cc0cf812900de03441bd89931f0e2ba445240d1801e1a3c5d790e101a219fc35684ed0b4e171a0cfd1f5193d04a645790ad2272327c4dc40f3806a04840398328816f2554856806f115d026e49c90f4806b026c0288121046608c403983251a8200d49118ed7184a26d41408705092209cc45740358136014409083251a8201cc3498233046212547b7812b1bf238a41768c9f18b201445bd8035086e46fa01aced7006a4b7c1f884b6813701440b38165024208cc1188ed700e60c94349809b10f6044c07980eb007e12547b7812b017637e431982ed193e00d40d584ac806b048411582330462108c01a8555191e3484681409b80e608c4119812100a2026c07c800d064a417c7bc816702ca067c05b84971096082a05bc23101d61a4c090822b0466003c76b80cb02520bb464f81ab095a108c01a8437191e340c6688f6f016e358c12c81e8835714242528cba833f3de40728d190a0a12940d5844e813703e407b800d064a417c7bc869302ce059418580f301e2346487e83dd12824ccc1ff84ed178a444c7ce83f506123dbc1a38e5b1ca6108c0cf809b1bb1067e76b83390c2619145628edf151d026e6b18cbf19e6377c6e8864d1a5d02168fb820a80a3003c0b2816700a214049298e510f960844341848317c1014609082330aca47dc02880538d4e082a028c69100a2131c6b94051a3ce108c0b2822b046608c4007820d00a6014494b80e5033d01463488051087d014e0668691097203ac04d8085087e014c1ec8a188137026c6478d5f00562c8204dc09b15f62cd42a48b388137085465a8cb90af6026a10ac1d3076200ac6e6420d8d2204340b38165045608cc118820d042a304c5778bf1184a317c06c8e7a842b3ed4028c051009a2862106d1e708461a44280810d045608cc00783dd25623da410690c5030108360638c1316a22fc462b808b0b0628aa0e2c10b0746) (ReplayFast.packedGroup 6 0xf5e76b833912ce267441589c486b705f453540ab81560d6a19fc53b02561dbc19f90e507ae133224ac319121111964a584651589120e75b8a84839714ec0e58fac88d7231c0be88c888cb0c6c533817d1491116e3c3875517f6258a22ccc51006a056c29e84a31c0a0f04285417d89f205f20f4c32503d1114e30f89ff151a293a228ca5112b22a42227c0470dca06ba115c6431b85086e32e822a8317056c0c5821b02dd1106286811f02a110e671880d0886319bc88280f082af25a41be815680eb042c03a442f8a76157c2818eb124e110ae05f818a884f30ec76f8aa8884724ac03788fc883f03ac8568b47114e01bc45e43e380ae0fc422a83da875f2c2c0fa43ad806615fc2168e3e848f00a4123436d9caa06220a4c53d088101b601e81a51ae61ab40a48112805b15e4324859f008e00b41f1836d0f121e2c3c68e570eb61b7488b83ad075e01b408c842b1f81106e172837c814314b427880a112590d96486891b06ca24ba1ffd2d5200d0c8e6938b391bbe33bc0588cb885e70c8c03782f28613104418443b1868e3ef43fa4235846a333411f405b80b6016496491f4858f0b1c29441c183820ec21fac33b135d0dbe642866a82ab0dbc0aa42a9a5de0aa21f3c10b1d490f8600f88f28773034c5a8424f86824a1a0e0c24f19c60704597424f83b6093a1d8ccaf18de073c57a40a78a5a029a1c2ccb918e6073c57d43818a02448c1bac6ad10a61aba1a1cd0d176a0af46964323803e234a179c01f11550b0600785c1064a04b2103c20718250aee5428a531d2a25d215bca7505230cec52b42458676248a00ec01d05e5079e3b48450803b17942ec801c830314041e08180833b3824133419182460cfc8d3401f86720644464801f02b24664463401f8322231c45488c905420d8419c8f550f5e1d1c198819d03ce25640c888990d82007c981419d83221b04039930300e623244ac854311350646464829100de22a435c8291069e091447584d5104a067426a800f18a2228c01a850d064a383c7f181911d52012c05288c511d2059c1d187b30c32023c47191e3260909168488101021a0914451429191a2067626a88c91dce22a4160832300e63ccc29d8501114612fc45c831d033a329a122c3391869064e193850d021a3d0c9388ff700763b647ff4191825638047528163074502be37886e10521011612281ff01aa0114057872882bb05743818072831f063c0c88193198505760398533056e01cc1a183970ed614cc1ba858d057617742ed8d810a2e05721bac34300e614cc3b5839705fd0d0e039935f06850dc62b7860c86d71aac27682e901f50da6355916906510d0e49b8072846708cc40c88a8831b0f940c68d9882bf41140af81ec849311a41248e1506850d9e704807886c700f40b4435f82d2411401b8266855314f4154435d83e61e0474781ec84f324dc3ce827886b71864361434b862a3c92131cc3d0a46189c63f826308bd0d1661e85230c4e128493b8c7f04c739ac131433f883613fc8e6869d0d2e0ee424f9160866b14bc98a432b9e920e32181c11706b60e34798874d0ea214647698f0f26aa1b1205cc6bd0171084e29e821285eb398c15642f3a1a2007210ac35104290b7e235842e83e307c42e242d998a200d2163c67d188d0afe42e823885771e4c01a42ada0d608d2154c26702dd066e0cd86790421047626883a71d52047c6fc860b05ca047209bc3e7026d0a260a38e3a8503003c56042638c0e17b212ad2191fca08fa0aac0ad0c32055211fc4db047d0946007815b1a96417c0c5424f83862c12119c0cd046635aa126c27d0e7241aa119c81922b904be0978e430e8908c646589248457038c14d421994920c444a54217a2ea4ae2104c4e3253508166318217184905f619d817c83d31a4c19541d582ca04ac0c185e90bce145a0e9c5890b490746621821917d106a60d49310837b1fd45ba415793c62dc20a8d25b0fbe0542093c2550409034616c8c3e817317847f340519af22f341578d96806b00d42fd8051017219e400785ff01a2168435f850706d21404300853b1c3a2cc400d812709e62d2205cc073046600d402880d10bfe003c2d080b902ae1abc17382e90c72074c0c3ccb3030e37020abc2a50cf604b63578daf0d590346028812d05ca1fbc33c8ef701a104b601a805109ae08cc197407f87ba01fa05cc05100e602e40de8db1037a00d400781570a0e02e432a866100a218e41158233046201cc0e881d503d20ca4118822b006a1954039823300a202e400781570a0e06f4330863903a204b40ea41e985d2074a0eacd511b76371c1a28d1a83a3074419482e905ce37540e9cdf90355074633c81d1036a327c0a3838883a30b9c0968dd4837b08cc01a8051001e055c2838679065d055e2e18034825b3e1c0d540b9806a195400784dc80a308cc0288bf081370c0436d40938e121ddc0a3832880a308cc028809b012600d431c81fd09bd026e04d80b9025a0c940d9412d813607a405c81490286016c17a91f48173024c02885b703d200d400785cd017235cc7bc40b9806a01cc04d84750172024c0288639045608c488c81b70b3635a4128812d163e0aec589412d83aa268205cc0b9013607a401b814722b204b402880350c7207f2096c0930466137a06ec71321e902e605c8093046608c45ef40b980a2))) (q (q (ReplayFast.packedGroup 6 0x1a9c185812b0d2603cc628803500ee153c3ef87211bf20bb404f408fa47a358431d86491ac501de0958df905da01dc08584ec80ef04ac6fc82ed1c5200d416b800f02ce14ec32d8cab057e0a6c07180cd017602cc0738077011e18cc1b9802700860c8c1f280c1089e31ca085c12b1c5200d416b815b001e03fc14d80e30446033405d80b30396039c5e4865b23f2010c2948421042610f47f983dd0646030465f8cbd0f2a32da07fc03502b605ac0ea82be8183076c50d87130e36395c3af81af0aa633c431d8cf280872cf45848afb16722cec31d81fc804b04ac349815b00a21ab4085811d18a2010c0c28ed7006a0c2c095834705ca0584113822d0e420d0c06080ff0a7a009421e83f1251103fe76b89b5011206940138721006a109c04c86eb0e4a22ec07f83f11ed620b431984bb155103fe2c5933c8087314408e8ebb05ca03fc095815b03061a4c09584ed0d5a173c2e48f41006a042c00780511caa0f8c02b93490cde1f341e1828f045a02fc040804282870b940b0411d825637e417286930d5a276c105410b8d261ab4095800f230e30dc0858a1903aa41641fe8c51067e0f6c0098180816f047405b813d845a0cba08ec39300a20ca417280b7045a082a085c50107022ac48c340b787260a52036c5011a89014602880b71fa2048c1928f5100da14340078e0f085e3d0c20089e0816f01b470e805080eb147c33b89dc80a301b403a80510d4e0c948de80090b2a068c01a87df24b6153c390830b042e15940dd809f8d02318c62f8c5716d23094577802d17fd01d60368051064e0c94353809f016e18e4350850d02160de41bd91f506423f8c32d8cab00ea1b4c8d1814717e22ffc0fe832280eb1cb40288327064a027c05b863902160dec36783791fc6056c0b380752325042e03686a7064a0c9c28680fb1f0e1fd207dc1a9030d01d60b3815b1fc6027c08f80b7006a01d403680510d420c9c2868459066613b46fb8858811f0e14580808f0572070c5e940b780a201d4193829b0e5a027c01a823900ea01b402886a7064a0c9c0a380fb0eee043432d8cab1fc602da07dc50d23e9027e028832718a1023e58082b91762076c56e40758a1a003c03a860b00da01443508325064e468c90d837b17fa25a425a854f09a901d603680510a1a003c92d8147023a0c9c19287f506f201b4353850d23ea0704239405180ea1a3c87f800f00da161c2b980510342143408e808f06f101d6028850d00da01d48de800f023a06840a5808f80a2003c286811d034208341d9405180da143409e80fb028a042c0b38165020a04348fc80511f0e3f8c08f8fdd078214a41bd808f013d014607d814300da04f4028854f041a052e1bf81bc828b03ec0a1805100da153c09e850d1d5208340ab414381f604f4286806d028611040a887df05e6048c4b4837d15d1050e4f7813d028601b408691f9006a08e40b281670bd214a20a1cc5101f701b4039878513de01cc03680510326196c6a68785027a143408580fb02860a2c70d817682871a7c7048e3481f701cc03681930cb6353428680fb0b2d04f6286805100da3fac00785710d1e3b6431086550a3604f43ef92ff03ea0afa09ec50d1fd6003c036858720360c042b886550a3604f4039880b02a504f603687850f5a0afa028c06d00a201cc13482db0f0a14f414b835d057d03ee7f0814b001e14f493881c523f21064264405181f63f8470790ff027a0344036844113b60df4028413d81f614347f090ff001e01b42c385731d1a054a07dc06d0fbe0342036c06d00e60c9c3578bdd25d61a345d2838f00e61abc5ee886a80db2e942868c51006a01b409e82a515ae03ec151855d0aca15ac3468015001a0b048f68143174605120a1ce35051e0afc21884a10f9904f609e806d02c104f603687c110d61f040368ba5027a04b4347930304f504f635181430a1a416428681430f8201b45d284ed051a042c082816502ce003c09e8fe3260602fc42c84d107fd0a363e0806d174a1434007811d027b0de43fa8be680db31445d2822d027a0af40a3810523f601b42ac868f260625a41be828d05e603ac92a84d59baa11ca09ed2eb027a1aba15ecba50e6e143400784d50d5a4b9c2c5814d0bea0af226acba50e6e1a3c1e082bd92d20df46e48d79057a2f32146c14715d10146286828d1f0e1e1403987f500a10f365418a7b15160f3453a417192a2147c34785a113ca2e840b8801d0cba197c54c8599047a381431a800b078905c634789510d76149c28f8ba1032a16841cd89e50b2a1ab4096850d02e247dc7bc91190411134623f8a94899b254428f868f13ca15cc6b9436d86da13b2262c92d1846294a260c683186d12fe1eb85ca8457352411586490c7e36fa115c22b1b7912e696880fd21ad12de390925b237a085c00491dc88473e2c0fa419f8672067c21184b700de24b225bc975229623ea0cfced70672067c22989752296262a229c10300de122c10744239dae108a168cbeb173a0b4462e42c598722fa41628b9a87af01bc4ec417982f22a3a124c469087a0922195c32b07ae37e49a48347084d0f5e7bc905f10110cae76b8453129212dc107806104fe0cac1eb8103157d0cfe095800f186e044419f8a18884f0ce4213892d150a3b0405344b79dae27321adca4b06b625321ebced70c5e0f5a24fce6714f1) (ReplayFast.packedGroup 6 0xe2204fc0771d75015e03b802500a601cc08e80570242044404f8c528243014c1118073028604840d58d50828f100472f41438a76014c11380730bd2179c65581ab0a2e332490a412180a600d403989b70356371c6e28b790c7e094c500411d8a7603fc03b802500a600d4039800f1dae25443478ba1099a148c29386bb13ca0e940b58043098e29cc0a484ad18b1044629d815b03aa05aa059c0b301ff014c039820e81670b5c03b805300e602cc6588a531526426c059813100a601cc07f8025151e00d411182a11a72363432580a081ff02cc07f805300e62a1207fc53b02620b5c03b8025001e140407f84cd12a21a3c5d086850d06149c0b591050c6a0e94009928b25c241a207fc31102620b5c03b805300e6027c1948d96816701440298073125901de029807300a20444496805300e601dc0888a8500ee0144029807301fe044410784f914720c4411383390a5a040c229897514a60a8416a80c10d022d647d680b3177d04461a3807700a203fc088853912320ce418d8edf148504460298073004a0d1c03b805101fe04440f28ed706720c3408e812114ba0a841988747143e1d3c9184121868e014408e8569067213d208ec30d068e0ce476f834700ee04740288944823b0c3419c817d1dbe2982088ced706722b14524894b04322a3c0be8a5e81ff01dc029822701fe047432d811101e627bc2ae84228223014c11380ff05ca1cb207fc05100ee014c113822302ce010c7bc811105da341464f80ff00a601cc239411180a6089c0688167022104760a18b5a80ef014c039807700ae01dc02980730bd214ec727811d02b62d7c17191cf011a1b347f185011d8d023e0478ddf1bba18fc6af411d80a614ec0398e4f104e179c1bc8fd50e3e01dc00780510a02279435a8d4f06020bbc136899f024101de02980730a76003c02881f913ca047472786d30602149c2f3847f0b520b8c4cf80770243014c1118073083d01de08e800f00a601cc0fc853b1c9e1b4c23f80510a4e279418085e70b4e2bcc2808025006a3b5c061807706d24d14187816b0962131c1248da0823b014c03985e906f60dfc0ad81d5239e13046234111810a024604883ae8167147c0b380b30ad619ec0fa801b05464be436a8ee5023902ce029822700e60a943f7812105d61b540a540858bd20b1c17185290d763e2a012c053044e014401280b320be07d42b5865b010902ce012816702ca17a405991f70cfa14a2059c053044e082c012816702ca17a4007868301660e6c623852881671a0c3428053006a088c03980b2804b014c1138035044601cc012853b186e1304342811113de1a9c059c0b300ad044607e8f8b05c500960288053044e00d41118073028e19ac08885c901e61a9c19486ab02c2009420d814b83560e620a3c6350036014c113814587122cc4396411d80a6089c039837f03560e6459892148223014c01a8223001e042e26e866a8183056c0b3905f05c5014e0f98c5100a635340f687810ab615ac0488d8080a7014c6a681ed0ad63e2a029c053072e09d4435405392761c04566404380a201cc02189db00a63bdc19480d080a7010c4ed805101821a9c0298401230e306410540538182010c35389db07ba00d40298c6317e2082c62b82e7085a385c38840c18d26010c4ed85090181014e349804313b6142402980c188721ac2029c04307da1a4c1b5804313b6014a05cc11310f600fc1ce4043817214240288073001e03ec32d80c102161ad4185804308e6317c57781e1033d042e27385c10b260e7207dc05106e9030601a8051017235043da80370226059c284865b0182269414586b523f20ed4838859321910306028803500e60c2c021817918c6317c324819e8173059c0b2850907ba00d4039800f00ae2f847e280b9152a084426383d1073a101c06080cd01d2309463186f318ad03ce4f792d116b5010e02883291ede010a060c16b009b00dc028807300f202046a0804d1cda1a3c02b40b3801e0dba04acc85074a389a03bc09506f1015e02b837b00ae140434986b500860dfa02bc53b0a022f8403b86930d6a1ab44ee804303562ff40c386390a0201dc34986ad0d6a010c02b82230a762f844ee8035001e37146e086470c7636ec6e38c830166485407e82e901e502ce0078e31022230a4319841d082101de5f08051006a0a9404f8dc51b8201dc3248d51045a0ca45ba407780a23b5c19c8077158a08644a58a4908a2269c0be8a6880ef027c2808077045a03ea04fc09f01662f8c52540b3813e28ec4f58a30813f014410a809f15260d844f9409f9dae28cc186835506b5015e1bf853b17c201444ee80571c3a0ca44b48b7480af14ec5f0837f0a021a4c35a89dd006a0afc0d58bfd00ae08ac0c34077806a2f841c0866b0a76015c4ee82be80af311c3e2404380ee0094353812b0d260144628809f051e010c32d80570b5613b431b815b08ba060a02bc3e118a200d4185812b0cd213b47e684550655010e628802500ee027c111822d051e00d431c86a702561a4c16b815b001e014429d8a190d06205469a80b30cd2010c191810b1f9a1dc402b83db07ba03045f8410b8ac6166c34c86bf1ad2053c42c8261197d027e01a86a702561a4c0ad800f0cd6027c29d80f3943202ce2d6839e813f1a9c01a866b0cb616ac335812b1c5242ac31b4077804a)) (q (ReplayFast.packedGroup 6 0x161c5ff89cb18bd009662890e9006a30fc0278011045a0094026826f00a6012401c8057055e343404480510dd61c9408388bb19b2440c6c74057809208b401a8011176a3a1402b403983ba00d4137801100d20abc5da8039168501a60088d0d16da00e62ea803900de0a1a026c04f187e0094026858b097101361168035001a00445ec8d2d167e35946f28133011201440ee86ed0dd61b9c3928069008b041c45d8b8d19ea440c6f34025845a00d40068011008a2f646968b3f1aca37846f282af011201443248d910dd600943928cf5227e20841218dc8808b01141698fc71c3901160228049801a013456f4045808a00d413785790091014e5db82af1a710126022822d0022014c1578bb500922eda029c045045a00446868d39009317540248052808b01145e94049885a12dc116803500ae1c84024404f98a20044609800d009e2bba02bcbb717aa01dc5d9404f809e1a0402b813d006a318c6128bff00ef17540288e4720c5015e01a8077045a015c0278da905920ac45ea8d8d1dee03e40dc82f71c263aec6e286d5035501de0278681065d015e0448057227e1ca437780511849015e612804f04863b2c4108c52809f00340088c51006a013c1168aef1826318c612808900a21bac392913f03fe041c1218b5117fe3224629405380a2192491f40518112091a027cc51006a1a04006801107122fc4609820b18c63bdc17382e517fe385c0938c52809b003459582af164901266ce82af1af901166d382af1b1100e60458044804b15e42ea81df0482167c391875f0399007e0088236801b013c00f8049009a00940298039009e014435086a9028a00341b34053804a014c068404380860cca029c0390cf200948fb90e880730124039801f009e00e2024c0250022301200fc04f004a004400f881f02ee198c14e82db0525007e0278025002201cc01a8239003e197414d401f809e007c02580490076100403e4049802200d401282390092199c31c801f00963a14132804f00a634a46408d2b198e347c2e990f3037e34448f086a70251014e01a882d087a01cc008800f1dae0ce40298057133627f44608a1314220c64037914b091a25845548a0721ca10fc74b4057806a01dc11d80890baa015a03bcdd104b233a202bc57f00661e5a029cdd71bb2372c67582590f2101260088035004a08e4039804f0535007e0088035004a08e4039804f053618e43338053225a015c00f8d2b1a460124663405780222d8c5ab8b8317162d7404485810852183c2eb401f802200d4012823900e6013c14d86670c72007c0698c58803f022400f8057196e376401888e71d0d015e2ea842900ae32fc2c0923f0995015e12f8e87088e13f430e4053806a00446948de31712375c12f8e87088e034c395801f0e961872027c053006a013c631405380a60094008881f02ee0804331829480a7014c0128bf500a6013c0128011006a08e43cc8cbd1bba038c6eb857d1712015c6f1911b19e2070c58780dc80af17dc7434053809e00940088d29180a00d2027c025002217ac15f817701c603a41478053009e32045b18d230b0214d421484cb0de21b8497e8d2b2236331c0e18d270b12051a027c025002217ac15f80e9009e10a462c404f8baa02240298025002217ac15f8177051e03a407180cd00ae1bac37887250dc201dc01885810be2013c5c18cf90c8e2e2c5c390cf0b46381429084ce809f175401d828f1d0e096c3bc80851b8e33cc89788212262013c17682fd05f643f4182408581d2446c6728ceb016e191c2c9814719dd01de5ab8e870ef232fc88d8c7280af009400885eb02ee033404e803117e1014e01280110bd60afc07480e302ee033441680530066015c972809d01122d8a02bc0110bd605dc0578c1280a7009400885eb02ee347c65a8b7f0baa00c497286eb0e4a3a1c3bc8dd1223633a201cc0511b6e03ea012c05326324b9c01c8025006a1c847308577184a318c62f8c570baa192471e40538022304a012c8d90409004602b806f1dae0214008898b12d625c4186817d00a223fa008c08500ae01dc76b8f87002205045228a6321360d245a7401180ae027c18d8025010a01dc7c3809500a6089c007833909f207ec05480111bf20304092814481530c6c235409f804a015c04280771f0e025402982231232248c1a492491aa1025676b8464810b015c0378077004a3b5c19c8085012a2b144c68a671f0e04ac0c4894b220a0c6c8ed89471591025604f805700ee014c111806f12c60f5c513408580ae01bc0128053006a01cc0078ed7067214ac0428123025623fc4c5898d09f20c6c297852d03f626044c488a9021248e405484be810b14ac02b806f00ee00940298035001e3b5c04f898b12e22634297852d13022624059898f23b61a6c36a85270d7637dc1df8095010a05ea059c5110a26014c01a822303ca0ce41a78d511b8a0cdc31f87470f5e4d3a02bc0ff016601dc029807300a2015c51c80f31742441406184c512e903ce0298073004a014402b8a8f016628e407f8077006a088c079808f220a449c088890506ca3752088c11106161a4c08e86ad0d02120a08ec33909ca08240c4829f12ea114c52686d7150d0446349844281e7014c039805100ae089c11180f300863de44dc8d05244503ce02b8053044e04445ad858701e5044602982270d4e) (ReplayFast.packedGroup 6 0x15e70080bd0746013a028c34b1be501261a681ea8087010c14880448087006453a402f8a5a0d642788dfb04e2193a016c11b09f20c548a9401d803226e2003c019005a003c003868f1dae18e4021830b005e0ca402486ad010200745d08fe716be19ac338834708ea147c35d807505e2034c87092750a0e0f441ea809300a212bc77480cd0eee468c080807300ae007c034824b00dd01ce00c82b707ea24144a98c0d1359007600c80070d1e003c021802f06520124356802d0c4200748708019005a010c0178329000e1a3c00780490d5a188400e80810cae189c31285a1190a066c0f88c0b05de1a0c276809300e608a40fa905f0e5901ce356808500e6014c3ef80ee812703045ca408580ae007c042806f048207244d040818892300200ec01d0f0a03d2024c6a70b9215042b9402f8086001c347800f005e151c3568627050100be021802d0d4e00bc7f3866b0a4e1aec86c9274805f006402480430d4e1134016913b0102024c059868f0d4e36cc08681010c4e17ac01786570c0211143ba86b7254e395485688eb116222d416f88b2810318843128049005a001c34780b321c2066c396404980861a9c003868f024a09da021c00f000e3fac26e8655005a02cc0038feb13b6013a016c0070d1e003c28d86ad005a010c3c284491809010e01680070d1e003c28d86ad051e010c0244073818e08cc5a582b505662d0492d8b4480871a3c35a83250d5a04ac1bb8b5f089607c4061836d0cbe164c021840a809301140408c3d0a3e149c35d8075011647dc4d5402d808a00b403980d8805b0064003868f001e146c01686ad0e42496c3ef8217029a012206cc01907ea26e204fc019093e121c75f4073801e001c347851b0d5a47d40398bf105660b2c0e18c2f209a2e72039cbdb05660b2c5fb904d172100b600c80070d1e003c28d8ec6800f00b40038ed724660112016c0070a1214042708073203a00b2039c073000e14242808035005901ce00385090a0201cc29380af005b011419d802d14c101ce03980070a02011419d8a6080e7001c284850100e601141a0812f0103031c1198b5080e725441a380070a121434280852d005a4a7c76f830b1d6a027c48e88f702b224d449e89150826250a016c019056e0cec0ab8a58804b006454540078032001c9438044800f0094003802d0a7a0422016c019001e009400382630a123b5c2a68072804b006476b85010a12003c1a2812f005a17fc2fd80810cae009403940818032003c2d0850d09c213743d584750c1100b6284828f0a0204bc007810b0032003c1a28ed70a1218441e640078102003c269850909c21a3c76b86af000e03642ff860123fe195c2fd85a1060218242918c89005903662848ed70cd6432c00e8e07029217a406c40078032003c26986af06161434280868f0cca001c096834706ee0592040c6a901e501ce03980190a121434118808115d501ce00c85090a020a3c09980731b960adc0b983ab14f505ce00c8a8482e3006451c416f80320a520b6c019061d05ae00c832882d315841b841679452440448a4165857624b205cc0f70171058600c837882bf147c293809482bb0404027415787220b3c7f740518d1e01442ef4153a6b608720a8cb89019e2cea003c00702e1053e003818a8297001c0b94147800e08d200ec007003905160038d668287001c1af4141800e09e209fc00703a104f60038cfa825f001c0974133800e0952094c0070499049e003815e824b001c1b14121800e0aa208ec0071539044600391ac8213001c3a14107800e078a07fc007053103ee003861a8043001c01040f9800e33fa07ac0070f7d03ce00382aa81bb001c17a40d9800e09f2069c0070f1d034600389568183001c3b340b7800e1d8a059c007047d02be00390448153001c201409f800e310204ec00704790256003816e8117001c0b64085800e345203bc0071a7501ce0038db480df001c670406d800e2cb2034c00716e5015e0038d46803300640ae807300ae001c141813e803300640038363172601ca02bc00726be24da029c007055901461ec84ed00b216d2027c00702d101362cf87170dbe34dc7d040498d761a52022c0071895010e02590c50189000674387290dde021c22380d3013200043fe403987ba0cca01ac0070f8d00be00386d91a1100b632b8f1b095d00965378a6d100629e200fc0071889004645488c91f4a231a006c03700d9001e008800705ba003400f8006801b07bc003cc51001a001c027801118ce304c02180890baa0eb462b400d85b2318a003c00d0022314401a8039045a01340038b3b1a52358467880510482071c02386ed0dd61b7c39285570359001e026804f004a314401c8045045a00d40088721237a085c01780270cf2001c06c802d198e33a4353808919ee33ba016cc51006a00e4116804d009e0094390802f008a46f401382170cf2001c18581c70d4e00b2003c011031e340c5db8e9b1aae334469c80891c660e8402380f5000d00b601a80110092347c0168d26809300a41208048805f00d4006801116222b7c5908b091d6609040179226809b013c6288039096e0112024c089227e489c3948e9b0dde0142022c22d006a00340088d2d167e35946f2808900a21bac39281ff008900e66288035004a013c0068c6718c62bbc5f8872d0b02387425c82d705ce)))) (q (q (ReplayFast.packedGroup 6 0xc7c029830314c60784053869312e2298403d81150256286423d818f14b5014e531811700a6055a08bc1db09f202f418f849103f61b8c08a8117264d045627c827f063e37cc0d1877f0f0e0d1c78786fb189205fc08a87bc80f709fc18f848d25861cf40d18787022a0d1c37d807b0311078651a802d9dae00b405e41df8e421e9492d90a283bb105406641db9246076c8808a6283b7037c2f98922833713dc1c883ab0d020fa42db81e880fb3824276807d033506f60c2800c81bf14fc06f80bc82fb055c0ca8050823714fc06fc02d146902160428044805b037c01089710236298c491802d1c16014a08dc0df004225c406f800f01f6298c1a9811b061a298427891530233099400640df81be05f4190811882fb046406f8f87068e298c5308dfb0f0e1d5418989ae82330114993811b061a3cba06fca63124600b406f8052800f001c0ab4051835a063c0de402d80a205f408c924300590466010897080a3055c2488285137e0142021c169031e010a06fc3550d160c3427c89a701be046476a415782ae1a1c02241d59c021942066c18f08c101f6066807c83a3033454b41cf819a383203cc0cd00f1073606684b2818b03340624187819a22720c2c0cd030903b60668186802303b400841a1834200420cfc19f002106960d2801080e301c400841cb895200420e4c4a70021071e24b801081cf039c00840e981d20042071c0e300210086010801081e703cc00841c3840e0112016c353005901360e1804c80fb0f7403e41c587ba0f220e0c3dd0789010e2078042837b101c02141bb8812010a0dcc3bb008506be2498042835b126402141ab87f2010a0d4c3fb0085069e1db804283431294021419f8936010a0cdc3ef008506661f58042832b173c0214193877a010a0c6c3f7008501c6038804282db0f4c02141698a12010a09bc4fb026d054e007856c81f703ec008414f870a1b2c0ed855080e71864039412585d6483a075cddd1c722cea072c33d008902ee0748186807b068407840218042001c0a9402182a63dbc0ad80950a76013c76b8035007a02ec01081951fca0e9c00680e701c605ac4ed840b00862994575816d031900860a9803d1ede056c04a853b009e00840cc83a702d632ac2b5865b05fd00860a98f6f006a056c04a853b009e027401091d7074e37ac0b58124807b057c0a98e2909d61b4c072800d02b6352c04a853b009e00d4041803d21d622dc04e40e581ca03ac01ec153009e065401e814f0f4e0882075c15b02a603e471484e908ce025429d80350c52013c2728d4b175e027482f81f481cb03e471484e908c20394075415382a602ec0cd4153801a03cc319861718c903960ad80950a76013c01b80e504a104f63988aee81ff06d417682f710d503de863804481e303c40c940f3851e03dc29980f281ef013c0a9828e81e703fc14740218ac215bc0108169051e1812078cc0f0eae067a06ec0f9087502e62808e83087d02de0668296811b1034021406f8946010a00fc01f00da073c0374053800e29aa006c0f301ba04f4027803700a605ac349800d051202dc1b380710172008c04680f72666444a05cc13d009e0084078807107e6101405480b909d902de029804f1ede02dc0cd4125a4ea21aa06ec0eb00a6013c05bc6f9016d014e06e812500a503ae07590ad00210696255804282f3003c13341759dd646e209cc0b323d2014a03bc15b0a760252008ced711de04e400888eb1bf61e1c3aa88b900ee23cc0bc83191e7a231209cc1791732056c0bc831b1dae23bc03b88f3119205d44a381390a5e04047bd88e28023228c03b8321002222a203bc17900ee231c18681a51146001c47888c51dae23bc77987531df237ec19a87bb11d6238c91b8042834b01dc4638179118a069c3c38755132206920d3ced711de13e43e48dfb1be6151447584690a5e238c0d388e903521c7402187bb04c623c20d4ced711de13e40bc8077118e23141a8810102ea18520d3ced711de37cc23c81a5800e23c20d1cf251be501de7b781791dae22a447788c506ae22e413580771146065e08b84f9063e454a03bc8c502f222e41358007064a06140ba831900ed063e1e7804282eb0cec464401191e6228c0bc81751192004419d83250d26048c36b829f031d046608c877b0efe1cec78782e1056a0c5a0bec31502f901560cb800900260154051418d831a367a00cc0190435028600c80a0834300641d8419f80321d620cdc0191d15064e00c895e831f006488f418b8032209a0c3c0190525061600c829a8307006451d4181803229f20bdc01914ed05e600c88d082ef00645264165803224a20acc0191505055e00c8a8e82ab006453d41498032249a0a0c019125904fe00c892a82670064497412f80322412096c0191461042e00c8a92821300641bf40fd8032280a07ac019132d03be00c890c81a700644b740c7803225d2060c01911e902f600c8a52815b148405740938a12321a040c08115c6025429381408117022c07e872c810b00641274081803214f429b851d010202140498cd70cb219942998463008a0d045458a7b150611b409f409382a6013a042c085012604940d3855b0d8e3ae2049c21d010b020429990f91809020610285331d5501d662f8c5907be315a039c1550a3202b40aa832d1366145438684d903cd01a620a8ffb0085) (q (ReplayFast.packedGroup 6 0x4722004c009000100c631c81ce804f00c40ab401d8c72073200cc05102ad005e0c88156802318e48f3400b8cce055a004c009037a002c002860101a1002e004800b016e020403786670cca02ec022821f01d5002e02781270251002600881a10396071c0ab8009005a008407280fd018e25b40ac4009801a0044010800901ce03a400c800f00960044074800501a217f4301815f004200240e381a1039211a400e8877001600f40b08e0f002d0076008800501a2180c2fe8395003203a40af8021001207240d08469003a00f40138121002f005c08e401d805a16bc08e814f0039009e1ec86db0b6a06c40b040238b22262a00bc02d004e00a419d81eb0049002600b8009001a00660088005045e0342004c0210022005c00281cb0342006407480af02be03442c282250c82008c01e805d0011006629e8017015e149c0a34017802e2f7475540178022072c0b74011815a14f406e843300220034079804f02de0062008c00d01e614f401980af01f2148421d85d90b1e069c0498017002207740388bb90285005e00b8178806714f401984151ee610ec2ec858f015e00d40274033806600340798083015e013c29085d9006900ce29e80dc804f4c9c0634019800a1e7c2c78021004e14f408880af006a01a40198011019605a400bc017003100ce0af853d0f3e333401f802100e20974019802c806b00fc01c81c52246130c0078267003200442e0805a804f14f42fe84168037001462c400b872a026a004cdc71666339465980b11a35001676b80038006051400780030a7600140dc8199031a00240b5869300d60494178811106110026390832f000614ec39084c70115000e033807b00060024390804080071c8403d80b3000601d40338005035606640d4818d0ab201fc31c81ad006a197c01391150036054400581b71cfe01ac0da805905f20c1a020c185016500d639080090b26082a013c6390081000e00281ab0e42000c004855d0b26009c01a820a8083197c65c8ddd167217bc6ef4035a3ee0b42013c005000600242c9855900f601d403381a90e42009c72e863917e2318c6898bfe804f056c2ac86390166197c00d8151001606dc07f80548017344c8458cf2801300140d6806f0c7201ec03a8067035606a439083cb0166002400580270cbe0314026801b1f421c6c3af88a1006a15f42de859d1bc500d62bc85bd1a2e166c0db8cf28007019c00180350399000e00281af0006022200dcb57019e2bea001c0050326164c2b0855d02b601ec03381ab03320634390800300822124061808f00360a9c105409195de334c5a8408f8bc61b440514041800a06640d5806700f6064c001856102b62bf4020400388ae06140014089a0ba013a043c02502e602840b8407f837a019a03dc07f000a01ec0d6818500cd01fe002807b035a10dc2c78721027101ee0338437039a19940064075800a06ac0d48721029e00140d5819903520634390806b03ad019e00281a1034a06ac0cc81a9031a013c01f86b700ce01ac7bb804f036606d4009801500b216c40a98c93022501ae73a91f480cf00140d581a90e4201140a780d8809704240788066800b1c84027803f000a0274035811103ea156c025406b886a14ec0e0404b8e42013c01f8005013a00e402583c6800b163c002406799662de46e08e6516650176293815b031501365c380cf1671012e05780910415011e0d68156806f03cc0ab4033831642ea018c195035a010a015c639030900a61228140803317047414005886e0f1a001c08f0cd6055a000c00d003203cc0008aef0006004401490f91826070c044822f01322fc437686eb00561b9c62f85851d0a2ffc70b8005008e01ac63280238b460e1a001cc59003203cc0ab8c630c8e317c0008aef008a013c07c821f08521e7c00186ed0eba109462b803f0d6e16246338e61059a2fc2000c01901e6055c2a5804518b2013c07c800118c61e7c323821f0852317c00181d30dda315c3ae857f006637fc556400181c62d440438d0b17e203dc01882250132304c37686eb00023194166911b18ce2ffc12b804d161e317c0df86a7187d006662c80ed0032055c01186010cc6196411785ff18be31945f8804f0772036c577803723c2017461f81d92115008e0228c59009e0ee406d8aef006e47840258c3f00f2041401182c3013a46f4633401998b2019c2778c630c8e317c1dc80db00322bba033cc59091e1224248854b08fa019c552818f01da08bc1128bf11826013c07c83b901b600c4101845f15de1bb488d801923c21c5c4d18fa118bd019e62c853d006a0ee408880db15de012c652405d878e01d200ec33b0039016e704807e80a7063c0cf81ba805b014c76b802c80a726bc18e81da805b298c0278101005a014c01081db00b6034c245817680b7298c029802112e2076c4d7831f009e04040068265005a065c76683570a5a27d2016c5310a0214ec029802d010a26bc006800f0152016c03d80e700ba11a407981570222052c07c804f03b614fc06f84111be62864649877f02da0f643b08f0f00ce16e4053813680f714ec029802d0222013c007854b0022298c05c869301bd00b600785010a76014c0168eb1001a0254074819d0a961a4c03d8a62814f1a0c26381f680f7046c0964061832a055a029c1db00a601844d74053935e02f413f81db1dae) (ReplayFast.packedGroup 5 0xc7f180a5006a0c8402f8ed7006e007c04f803d009d005e00480031fc6029401a83210016017c00b8037003e121c554802f1429007e00480370f421e1c37d811901c1002e0068009006a000c01b8265003e1234021804d02d604ac3498051029204bc020806502ca2bac69a800b007e053a028c051122901360048035003e00dc2468ed7000614340a6803d0099010e00184bd006e007c13280430282014601a8037091a005c1ac849524d1010e48080ef00ca0c64573401f800605a4013801f1fba00a648a8943002e00d401b850f0281007e0138017006a00dc00f8029025e240428789068053002401b8035004e007c014830b00063f8c1908f87014a04ec1a389c704ca005c01a803708ee1bdc1c680f4805300244de401f80c205a4001801f1fc605347079139029e01840b4872124b62c5c046401f80c205a45fe8029003d00f608f816303a9005e00b80070215005e01a8037007a001c00b92cf0f0e1d540018f87068e0c845618689145d00f60168009006e00d449e8915259e1e1c3aa8029174d00d62b480071dae2b1c001800f1dae3e1c1a38fe3006e00f401a8167148a3a9401683e7020a1ae405f8471156d00f676b80350006003c76b8fe3006e059c09a8057156d005e0048aae800700f402c80090006001c0218037002e26044c7845b259d000e0038043002e0d044c78963001200dc00b804313024b3c3c38755090e09c40178359071a262418580028087005c02e8007002e05140218ac31bf61e1c3aa805113a1010e0048017028a00dc88e83830e7e0e2c5fd830d144637ec3bd877f1c321d8406b80d5142a28744f8819b0085016676b898b007a005c02c805b00bb0cec016405b9dae005c01b8e81145101660038ed7158d005e00b80479dae009200bc01701f9000e76b8f43021a000c39082c4802f00dc063801700964b3c568877b019240540038182802f0024063800f0246011c29d8059000e0c940c0810f00e6005c0bd4059818e00dc967877b01923ab40164047800e00dc0238ad10215011e0048037155237ec003877b20260602021c50d008e010a02ac0090a5e055201ec0091dae00dc003803d027e0304099814915a203ba01eced71292001c01e805918b2011c86e877b00b631640238915006e3164138809700aa309202dc009000e00dc49f88f92026244202cc009006e121c49e4055801600dc00281870279010e091818f00c200e40218693064a286424e4051816a00da026c1d118b100de01b800c809700240aa40419fde040c0a0403f8a02077a01ec8ff128625340398914807305a40be403580122ab2011c023004900ce0a080c702ea))) (q (q (ReplayFast.packedGroup 4 0x3e024800e802b041c00a4031806a003a017c033001d00ae7f78014805310b400a40278a5e0052012c0290029007e0138014803b007c00a400b8016003a00cc00d000200ac0cf40138676003e006802b1dae00840128013004a00540278101001e03ec286801f004205cc39380191f5e1dec1d48765005e0072009c015002600b2017c0f9033e014c06680e30019007600a80c701fa00bc0ac4019802a05747f7400980120052001c015004e000c62c40098032007462c4003801200c4001401d8006002400e402b8056000a01acbc1000500ce98380028023000c0048010805f41d4001402988de000a013c4810005007e24280028033122400140178b72000a005c2730005001e3298003802a00dc00180170016001c063810b15a203f2009c03301f9000e001801700261a0475b800b00ee05ca00bc00b008d004e0058ed7004a004c001803700c6002c02a8131030e2cfc036800305860b3c56540158016012a009c0130d1e05a403086ac8027004c00a80090016000c01b815501fa2b44055816900c21a4c0638159003204ac013803b00f9005600480370006002c0988ed702aa05c424381690e16482c04340138216002e016833b0089000e0058037002e061c001800f003e00e401d807900260054215401f8052005e00480170016) (ReplayFast.packedGroup 2 0x4002800d0012007c0088abd002a1e6c0038017139900467a18023005900360048027001a13dc01880130059003676b80091316009c63687870eaa00b4009802e80133b5c00c8009010a003400c801d18b2039c074800516a2315c04880290dd6318c3928011044a21dc6098e8718c9007600e8025156d)) (q (ReplayFast.packedGroup 1 0x45148005028a0004004804f020200ac5114005922a00060008ed70042000e00180088003021400080050052315a002c009003e006a000c00b1dae) (ReplayFast.packedGroup 0 0x1dae00045148003004200140008009003e258c007802c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23779 : (runProg 6 (evenMask 217) (s23779,get4 s23779 0) p23779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h84 h87 h90 h93 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u6 := (R (R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80) u128 128)
  have good : Claims4 f s23779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4246 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1100,(R Z5547 u87 87),Z1100,Z1100⟩,⟨Z1879,(R (R Z7320 u16 16) u80 80),Z1879,Z1879⟩,Z2776⟩,⟨⟨(R Z192 u84 84),(R (R Z4686 u62 62) u126 126),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1219,Z5770,Z1219,Z1219⟩,⟨Z2061,(R (R Z7422 u64 64) u128 128),Z2061,Z2061⟩,Z2946⟩,⟨⟨Z459,(R (R Z4938 u84 84) u87 87),Z459,Z459⟩,⟨Z1408,Z6795,Z1408,Z1408⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7576,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3434⟩,⟨⟨Z767,(R (R Z5290 u62 62) u126 126),Z767,Z767⟩,⟨(R Z1623 u87 87),Z7158,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2529 49),Z7719,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4386 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1122,(R Z5573 u87 87),Z1122,Z1122⟩,⟨Z1939,(R (R Z7340 u16 16) u80 80),Z1939,Z1939⟩,Z2815⟩,⟨⟨(R (R u6 Z272 6) u14 14),Z4747,(R (R u6 Z272 6) u14 14),(R (R u6 Z272 6) u14 14)⟩,⟨(R u26 Z1255 26),Z5807,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2085,Z7448,Z2085,Z2085⟩,(R u124 Z3082 124)⟩,⟨⟨(R u107 Z547 107),(R Z5006 u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1445,(R (R Z6828 u64 64) u128 128),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z7619,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3501⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7186 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4508 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1149,(R (R Z5691 u62 62) u126 126),Z1149,Z1149⟩,⟨(R Z1994 u70 70),(R (R Z7363 u16 16) u80 80),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2846⟩,⟨⟨(R Z347 u87 87),(R Z4818 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1319 26),Z5859,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2178 u41 41),(R (R Z7488 u64 64) u128 128),(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z3211⟩,⟨⟨Z593,Z5038,Z593,Z593⟩,⟨(R u26 Z1530 26),(R (R Z7037 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7650,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3577⟩,⟨⟨Z992,(R Z5393 u84 84),Z992,Z992⟩,⟨Z1775,Z7248,Z1775,Z1775⟩,⟨(R Z2654 u60 60),(R (R Z7811 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z4012⟩⟩,⟨⟨⟨Z158,Z4604,Z158,Z158⟩,⟨Z1167,(R (R (R Z5741 u62 62) u93 93) u126 126),Z1167,Z1167⟩,⟨(R Z2044 u111 111),(R (R Z7393 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2878⟩,⟨⟨(R Z378 u16 16),Z4879,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1383,(R (R Z6765 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R (R Z7538 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3328⟩,⟨⟨(R u109 Z657 109),(R Z5227 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,Z7104,Z1585,Z1585⟩,⟨(R u113 Z2510 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3654⟩,⟨⟨Z1008,(R (R Z5497 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1850,(R (R Z7296 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2718 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4260 u84 84) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1104,(R Z5552 u87 87),Z1104,Z1104⟩,⟨Z1885,(R (R Z7325 u16 16) u80 80),Z1885,Z1885⟩,Z2783⟩,⟨⟨(R u6 (R u1 Z200 1) 6),(R (R Z4702 u62 62) u126 126),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1224,Z5779,Z1224,Z1224⟩,⟨Z2065,Z7429,Z2065,Z2065⟩,Z2999⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1412,(R (R Z6805 u64 64) u128 128),Z1412,Z1412⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7584,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3462⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5301 u62 62) u126 126),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7169 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4396 u87 87),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1128,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1128,Z1128⟩,⟨(R u6 Z1959 6),(R (R Z7344 u16 16) u80 80),(R u6 Z1959 6),(R u6 Z1959 6)⟩,Z2827⟩,⟨⟨Z309,(R (R Z4782 u62 62) u126 126),Z309,Z309⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5826 u62 62) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2091,Z7457,Z2091,Z2091⟩,(R u124 Z3094 124)⟩,⟨⟨(R u107 Z556 107),Z5015,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1460 u84 84) u90 90),Z6843,(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7629 u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3524⟩,⟨⟨Z936,(R (R (R Z5361 u62 62) u84 84) u126 126),Z936,Z936⟩,⟨Z1731,Z7193,Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4548 u62 62) u93 93) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1153,(R (R Z5703 u62 62) u126 126),Z1153,Z1153⟩,⟨(R Z2017 u47 47),(R (R Z7368 u16 16) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2853⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4857 u62 62) u93 93) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1323 26),(R (R Z5871 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2202 u105 105),Z7502,(R Z2202 u105 105),(R Z2202 u105 105)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z607,(R (R Z5049 u62 62) u126 126),Z607,Z607⟩,⟨Z1573,(R (R Z7056 u16 16) u80 80),Z1573,Z1573⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7662,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3595⟩,⟨⟨Z996,(R (R (R Z5406 u62 62) u84 84) u126 126),Z996,Z996⟩,⟨Z1781,(R (R Z7256 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u124 Z2665 124),(R (R Z7817 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨Z162,Z4620,Z162,Z162⟩,⟨Z1205,(R Z5749 u93 93),Z1205,Z1205⟩,⟨Z2049,Z7398,Z2049,Z2049⟩,(R Z2887 u128 128)⟩,⟨⟨Z398,(R (R Z4887 u62 62) u126 126),Z398,Z398⟩,⟨Z1389,(R (R Z6771 u16 16) u80 80),Z1389,Z1389⟩,⟨(R u107 Z2239 107),(R (R Z7551 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3357⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z5248,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1589,(R (R Z7117 u64 64) u128 128),Z1589,Z1589⟩,⟨(R u113 Z2514 113),Z7689,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3684⟩,⟨⟨Z1065,(R (R Z5521 u87 87) u93 93),Z1065,Z1065⟩,⟨Z1863,(R (R Z7301 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2726 113),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R Z5559 u87 87),Z1108,Z1108⟩,⟨Z1889,(R (R Z7330 u16 16) u80 80),Z1889,Z1889⟩,Z2787⟩,⟨⟨(R u65 Z237 65),(R (R Z4716 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,Z5785,Z1247,Z1247⟩,⟨Z2069,Z7434,Z2069,Z2069⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u78 Z503 78),(R Z4971 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1416 26),(R (R Z6817 u64 64) u128 128),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2300 45),(R (R Z7596 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1652,(R (R Z7174 u16 16) u80 80),Z1652,Z1652⟩,⟨(R u113 Z2555 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z4414 u62 62) u87 87) u126 126),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1136,(R Z5653 u93 93),Z1136,Z1136⟩,⟨Z1972,(R (R Z7351 u16 16) u80 80),Z1972,Z1972⟩,(R Z2836 u87 87)⟩,⟨⟨Z323,(R Z4790 u84 84),Z323,Z323⟩,⟨(R u26 Z1311 26),Z5839,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2098,Z7464,Z2098,Z2098⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z565,Z5022,Z565,Z565⟩,⟨Z1487,Z6860,Z1487,Z1487⟩,⟨(R u45 Z2334 45),Z7635,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3546⟩,⟨⟨Z982,(R (R Z5372 u84 84) u93 93),Z982,Z982⟩,⟨Z1756,Z7210,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1157,(R Z5713 u93 93),Z1157,Z1157⟩,⟨(R Z2022 u47 47),(R (R Z7375 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u6 Z356 6),(R (R Z4866 u62 62) u126 126),(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u26 Z1327 26),Z6736,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2206 u105 105),(R (R Z7511 u64 64) u128 128),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3255⟩,⟨⟨Z615,(R (R Z5197 u84 84) u93 93),Z615,Z615⟩,⟨Z1577,(R (R (R (R Z7067 u16 16) u64 64) u80 80) u128 128),Z1577,Z1577⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z7666 u64 64) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,Z3616⟩,⟨⟨Z1000,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1000,Z1000⟩,⟨(R u107 Z1818 107),(R (R Z7282 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2677 u84 84),(R (R Z7831 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R Z4060 u84 84)⟩⟩,⟨⟨⟨Z174,(R (R Z4642 u62 62) u126 126),Z174,Z174⟩,⟨Z1209,Z5756,Z1209,Z1209⟩,⟨Z2053,Z7406,Z2053,Z2053⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4899 u62 62) u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1393,Z6779,Z1393,Z1393⟩,⟨(R u43 Z2243 43),(R (R Z7563 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3380⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z5266 u62 62) u93 93) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1604,Z7134,Z1604,Z1604⟩,⟨(R u113 Z2518 113),Z7695,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3712⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z5530 u62 62) u87 87) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1869,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z1869,Z1869⟩,Z2757,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4376 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1112 6),(R Z5567 u87 87),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u109 Z1925 109),(R (R Z7335 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2807⟩,⟨⟨(R (R u6 Z268 6) u14 14),(R Z4737 u87 87),(R (R u6 Z268 6) u14 14),(R (R u6 Z268 6) u14 14)⟩,⟨(R Z1251 u87 87),Z5791,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2081,Z7442,Z2081,Z2081⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z522 43),(R (R Z5000 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1424 26),Z6822,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2311 45),Z7608,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5331 u84 84) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1674 u80 80) u128 128),(R (R Z7179 u16 16) u80 80),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨Z2574,Z7748,Z2574,Z2574⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4480,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u70 70),(R (R Z5670 u62 62) u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1983,(R (R Z7356 u16 16) u80 80),Z1983,Z1983⟩,Z2840⟩,⟨⟨Z333,(R (R (R Z4797 u62 62) u84 84) u126 126),Z333,Z333⟩,⟨(R u26 Z1315 26),(R (R Z5848 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2155,(R (R Z7482 u64 64) u128 128),Z2155,Z2155⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z588 u16 16),Z5031,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1519,(R (R Z6877 u64 64) u128 128),Z1519,Z1519⟩,⟨(R u109 Z2360 109),(R (R Z7642 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3569⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5380 u62 62) u84 84) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1771,Z7238,Z1771,Z1771⟩,⟨Z2647,Z7797,Z2647,Z2647⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4588,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1161,Z1161⟩,⟨Z2035,(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),Z2035,Z2035⟩,Z2870⟩,⟨⟨(R u6 Z365 6),Z4872,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨Z1362,Z6745,Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R (R Z7521 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z5220 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1581,Z7087,Z1581,Z1581⟩,⟨(R u113 Z2506 113),Z7673,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩,⟨⟨Z1004,(R (R Z5471 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u107 Z1830 107),(R (R Z7292 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2708 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4084⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4666 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1215,Z5763,Z1215,Z1215⟩,⟨Z2057,Z7414,Z2057,Z2057⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z440 65),Z4929,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z6788,Z1401,Z1401⟩,⟨(R u43 Z2249 43),Z7568,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3395⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5278,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z7151 u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2523 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3756⟩,⟨⟨Z1096,(R (R (R (R Z5540 u62 62) u87 87) u93 93) u126 126),Z1096,Z1096⟩,⟨Z1875,(R (R Z7310 u16 16) u80 80),Z1875,Z1875⟩,Z2763,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4248 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u6 Z1101 6),(R (R (R Z5549 u62 62) u87 87) u126 126),(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1880,(R (R Z7321 u16 16) u80 80),Z1880,Z1880⟩,Z2779⟩,⟨⟨(R Z193 u84 84),(R (R Z4688 u62 62) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1220,(R (R Z5772 u62 62) u126 126),Z1220,Z1220⟩,⟨Z2062,Z7423,Z2062,Z2062⟩,(R u124 Z2975 124)⟩,⟨⟨(R u26 Z475 26),(R Z4940 u84 84),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1409,Z6796,Z1409,Z1409⟩,⟨(R u107 Z2272 107),(R (R Z7577 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3437⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5293,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z7162 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),(R (R Z7722 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4388 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1123,Z1123⟩,⟨Z1943,(R (R Z7341 u16 16) u80 80),Z1943,Z1943⟩,Z2816⟩,⟨⟨(R (R u6 Z273 6) u14 14),(R (R Z4749 u62 62) u126 126),(R (R u6 Z273 6) u14 14),(R (R u6 Z273 6) u14 14)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5816 u62 62) u126 126),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2087,Z7449,Z2087,Z2087⟩,(R u124 Z3087 124)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5010 u62 62) u93 93) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1446 124),Z6834,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2325 109),(R (R Z7622 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5339 u84 84) u87 87),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z7760,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4512,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1150,(R (R Z5696 u62 62) u126 126),Z1150,Z1150⟩,⟨(R Z1995 u70 70),(R (R Z7364 u16 16) u80 80),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2847⟩,⟨⟨Z348,(R Z4822 u87 87),Z348,Z348⟩,⟨(R u26 Z1320 26),(R (R Z5862 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2196,Z7490,Z2196,Z2196⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z594,(R (R Z5040 u62 62) u126 126),Z594,Z594⟩,⟨(R u78 Z1559 78),(R (R Z7052 u64 64) u128 128),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7651 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3578⟩,⟨⟨Z993,(R (R (R Z5395 u62 62) u84 84) u126 126),Z993,Z993⟩,⟨Z1778,Z7249,Z1778,Z1778⟩,⟨(R u124 Z2659 124),Z7812,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z4016⟩⟩,⟨⟨⟨Z159,Z4608,Z159,Z159⟩,⟨Z1173,(R (R (R Z5745 u62 62) u93 93) u126 126),Z1173,Z1173⟩,⟨(R Z2046 u111 111),(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2879⟩,⟨⟨Z385,(R (R Z4881 u62 62) u126 126),Z385,Z385⟩,⟨Z1385,(R (R Z6766 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u107 Z2229 107),Z7541,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3339⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1586,(R (R Z7106 u64 64) u128 128),Z1586,Z1586⟩,⟨(R u113 Z2511 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3675⟩,⟨⟨Z1009,(R (R Z5501 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1853,(R (R Z7297 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4268 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u6 Z1105 6),(R Z5554 u87 87),(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨Z1886,(R (R Z7327 u16 16) u80 80),Z1886,Z1886⟩,(R Z2784 u126 126)⟩,⟨⟨(R u1 Z206 1),(R (R Z4704 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1241,(R (R Z5781 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2066,Z7430,Z2066,Z2066⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 Z496 78),(R (R Z4964 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1413,Z6806,Z1413,Z1413⟩,⟨(R u107 Z2277 107),Z7585,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3463⟩,⟨⟨(R Z776 u111 111),(R (R Z5305 u62 62) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7171 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z7728,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4402 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,(R Z5580 u87 87),Z1130,Z1130⟩,⟨Z1960,(R (R Z7345 u16 16) u80 80),Z1960,Z1960⟩,Z2830⟩,⟨⟨Z310,Z4783,Z310,Z310⟩,⟨(R u26 Z1308 26),Z5828,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2094,Z7459,Z2094,Z2094⟩,(R u124 Z3098 124)⟩,⟨⟨(R u107 Z557 107),Z5016,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1467,(R (R Z6847 u64 64) u128 128),Z1467,Z1467⟩,⟨Z2329,(R (R Z7631 u64 64) u128 128),Z2329,Z2329⟩,Z3525⟩,⟨⟨Z941,(R Z5362 u84 84),Z941,Z941⟩,⟨Z1742,Z7194,Z1742,Z1742⟩,⟨(R u113 Z2612 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4556,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R (R Z5707 u62 62) u126 126),Z1154,Z1154⟩,⟨(R Z2018 u47 47),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2856⟩,⟨⟨(R Z352 u87 87),Z4859,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1324 26),Z6733,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2203 u105 105),Z7504,(R Z2203 u105 105),(R Z2203 u105 105)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z612 u80 80),(R (R Z5052 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1574,(R (R Z7057 u16 16) u80 80),Z1574,Z1574⟩,⟨(R (R Z2483 u80 80) u111 111),Z7663,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3613⟩,⟨⟨Z997,(R Z5408 u84 84),Z997,Z997⟩,⟨Z1782,Z7263,Z1782,Z1782⟩,⟨Z2666,(R (R Z7822 u64 64) u128 128),Z2666,Z2666⟩,(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨Z164,Z4624,Z164,Z164⟩,⟨Z1206,(R (R (R Z5752 u62 62) u93 93) u126 126),Z1206,Z1206⟩,⟨Z2050,Z7399,Z2050,Z2050⟩,(R Z2888 u128 128)⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4892 u62 62) u126 126),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1390,(R (R Z6773 u16 16) u80 80),Z1390,Z1390⟩,⟨(R u107 Z2240 107),(R (R Z7556 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3372⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5256 u62 62) u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1590,Z7125,Z1590,Z1590⟩,⟨(R u113 Z2515 113),Z7691,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩,⟨⟨Z1078,(R Z5522 u87 87),Z1078,Z1078⟩,⟨Z1864,(R (R Z7302 u16 16) u80 80),Z1864,Z1864⟩,Z2734,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4362 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u6 Z1109 6),(R Z5561 u87 87),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u45 Z1892 45),(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2795⟩,⟨⟨(R u65 Z239 65),Z4720,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z5788 u62 62) u126 126),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2076,Z7435,Z2076,Z2076⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z509 u90 90),(R Z4974 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1418,Z6818,Z1418,Z1418⟩,⟨(R u45 Z2301 45),Z7601,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5328 u84 84) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1653,(R (R Z7175 u16 16) u80 80),Z1653,Z1653⟩,⟨(R u113 Z2556 113),Z7739,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1139,(R Z5658 u93 93),Z1139,Z1139⟩,⟨Z1975,(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),Z1975,Z1975⟩,(R Z2837 u87 87)⟩,⟨⟨Z328,(R Z4791 u84 84),Z328,Z328⟩,⟨(R u26 Z1312 26),Z5842,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2099,(R (R Z7467 u64 64) u128 128),Z2099,Z2099⟩,(R u124 Z3102 124)⟩,⟨⟨Z579,Z5025,Z579,Z579⟩,⟨Z1488,(R (R Z6862 u64 64) u128 128),Z1488,Z1488⟩,⟨(R u109 Z2356 109),Z7638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3547⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5373 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1768,(R (R Z7214 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u113 Z2617 113),Z7783,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4576,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R (R (R Z5715 u62 62) u93 93) u126 126),Z1158,Z1158⟩,⟨Z2028,(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),Z2028,Z2028⟩,(R Z2866 u64 64)⟩,⟨⟨(R u6 Z357 6),Z4867,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u26 Z1328 26),Z6737,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u43 Z2212 43),Z7512,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z616 u80 80),(R Z5198 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1578,Z7068,Z1578,Z1578⟩,⟨(R u49 Z2490 49),Z7667,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨Z1001,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1001,Z1001⟩,⟨(R u107 Z1819 107),(R (R Z7286 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4064⟩⟩,⟨⟨⟨Z176,(R (R Z4644 u62 62) u126 126),Z176,Z176⟩,⟨Z1210,Z5757,Z1210,Z1210⟩,⟨Z2054,(R (R Z7410 u64 64) u128 128),Z2054,Z2054⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z4903 u62 62) u126 126),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1394,Z6781,Z1394,Z1394⟩,⟨(R u43 Z2244 43),(R (R Z7565 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3388⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5267 u93 93),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1605,(R (R Z7144 u64 64) u128 128),Z1605,Z1605⟩,⟨(R u113 Z2519 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3713⟩,⟨⟨(R Z1093 u93 93),(R (R Z5532 u87 87) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1870,(R (R Z7307 u16 16) u80 80),Z1870,Z1870⟩,(R Z2758 u62 62),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4378 u87 87) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R Z5568 u87 87),Z1113,Z1113⟩,⟨(R u109 Z1930 109),(R (R Z7336 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2810⟩,⟨⟨(R (R u6 Z269 6) u14 14),Z4741,(R (R u6 Z269 6) u14 14),(R (R u6 Z269 6) u14 14)⟩,⟨(R (R Z1252 u84 84) u87 87),Z5792,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2082,(R (R Z7443 u64 64) u128 128),Z2082,Z2082⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z531 43),(R Z5002 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1425 26),Z6824,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z7611 u64 64) u128 128),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5332 u84 84) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1675 u80 80) u128 128),(R (R Z7182 u16 16) u80 80),(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨Z2575,Z7749,Z2575,Z2575⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4484,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u70 70),Z5671,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1991 u70 70),(R (R Z7357 u16 16) u80 80),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2841⟩,⟨⟨Z335,(R (R Z4811 u62 62) u126 126),Z335,Z335⟩,⟨(R u26 Z1316 26),(R (R Z5852 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2175,Z7484,Z2175,Z2175⟩,(R u109 Z3143 109)⟩,⟨⟨Z589,Z5032,Z589,Z589⟩,⟨(R u26 Z1520 26),(R (R Z6880 u64 64) u128 128),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7643,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3572⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5388 u62 62) u84 84) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,Z7240,Z1772,Z1772⟩,⟨(R Z2650 u60 60),(R (R Z7807 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4592,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,(R (R (R Z5736 u62 62) u93 93) u126 126),Z1162,Z1162⟩,⟨Z2038,(R (R Z7388 u16 16) u80 80),Z2038,Z2038⟩,Z2872⟩,⟨⟨(R u6 Z366 6),(R (R Z4874 u62 62) u126 126),(R u6 Z366 6),(R u6 Z366 6)⟩,⟨Z1371,Z6746,Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z7524,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5223 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1582,Z7092,Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩,⟨⟨Z1005,(R (R Z5479 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1833,(R (R Z7293 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2712 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4088⟩⟩,⟨⟨⟨Z189,(R (R Z4668 u62 62) u126 126),Z189,Z189⟩,⟨Z1216,(R (R Z5766 u62 62) u126 126),Z1216,Z1216⟩,⟨Z2058,Z7415,Z2058,Z2058⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z446 65),Z4931,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z6792 u64 64) u128 128),Z1403,Z1403⟩,⟨(R u43 Z2251 43),Z7569,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3399⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5280,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1620 u87 87) u93 93),Z7152,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),Z7713,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩,⟨⟨Z1097,(R (R Z5541 u87 87) u93 93),Z1097,Z1097⟩,⟨Z1876,(R (R Z7315 u16 16) u80 80),Z1876,Z1876⟩,Z2764,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4252,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1102,(R Z5550 u87 87),Z1102,Z1102⟩,⟨Z1882,(R (R Z7322 u16 16) u80 80),Z1882,Z1882⟩,(R Z2781 u126 126)⟩,⟨⟨Z194,Z4692,Z194,Z194⟩,⟨Z1221,(R (R Z5777 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2063,Z7424,Z2063,Z2063⟩,(R u124 Z2986 124)⟩,⟨⟨(R u78 Z486 78),(R Z4942 u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1410,Z6798,Z1410,Z1410⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7579,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3439⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5294,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1625,Z7164,Z1625,Z1625⟩,⟨(R u113 Z2549 113),Z7724,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4392 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z5576 u87 87),Z1125,Z1125⟩,⟨Z1955,(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),Z1955,Z1955⟩,Z2818⟩,⟨⟨Z300,(R Z4768 u84 84),Z300,Z300⟩,⟨(R (R Z1302 u90 90) u93 93),Z5818,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2088,Z7451,Z2088,Z2088⟩,(R u124 Z3092 124)⟩,⟨⟨(R u107 Z551 107),Z5012,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1449 124),(R (R Z6838 u64 64) u128 128),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2326 109),Z7625,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z5352 u84 84) u93 93),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7191,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z7761,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4540 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1151,(R (R Z5700 u62 62) u126 126),Z1151,Z1151⟩,⟨Z2002,(R (R Z7365 u16 16) u80 80),Z2002,Z2002⟩,Z2850⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4824 u62 62) u87 87) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1321 26),(R (R Z5864 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2197,Z7496,Z2197,Z2197⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z599,(R (R Z5045 u62 62) u126 126),Z599,Z599⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z7053 u16 16) u80 80),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7656,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z994,(R Z5398 u84 84),Z994,Z994⟩,⟨Z1779,Z7253,Z1779,Z1779⟩,⟨Z2660,(R (R Z7814 u64 64) u128 128),Z2660,Z2660⟩,Z4032⟩⟩,⟨⟨⟨Z160,(R (R Z4614 u62 62) u126 126),Z160,Z160⟩,⟨Z1201,(R Z5746 u93 93),Z1201,Z1201⟩,⟨(R Z2047 u111 111),(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2882⟩,⟨⟨Z386,Z4884,Z386,Z386⟩,⟨Z1387,(R (R Z6767 u16 16) u80 80),Z1387,Z1387⟩,⟨(R u107 Z2230 107),(R (R Z7545 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3351⟩,⟨⟨(R u78 Z703 78),(R Z5234 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1587,Z7110,Z1587,Z1587⟩,⟨(R u113 Z2512 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3680⟩,⟨⟨Z1042,(R (R Z5504 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1856,(R (R Z7298 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4114 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4284 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,(R Z5555 u87 87),Z1106,Z1106⟩,⟨Z1887,(R (R Z7328 u16 16) u80 80),Z1887,Z1887⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z232 65),Z4708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,Z5782,Z1242,Z1242⟩,⟨Z2067,Z7432,Z2067,Z2067⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u78 Z498 78),(R Z4969 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1414 26),Z6810,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7587 u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5308 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7172 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4404 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1132,Z1132⟩,⟨(R u6 Z1962 6),(R (R Z7346 u16 16) u80 80),(R u6 Z1962 6),(R u6 Z1962 6)⟩,Z2834⟩,⟨⟨Z320,(R (R Z4785 u84 84) u87 87),Z320,Z320⟩,⟨(R u26 Z1309 26),(R (R Z5830 u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2096,(R (R Z7460 u64 64) u128 128),Z2096,Z2096⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5019 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R (R Z6855 u64 64) u128 128),Z1471,Z1471⟩,⟨(R u45 Z2330 45),(R (R Z7632 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3540⟩,⟨⟨Z959,(R (R Z5363 u84 84) u93 93),Z959,Z959⟩,⟨Z1754,Z7200,Z1754,Z1754⟩,⟨(R u113 Z2613 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4560,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,(R Z5711 u93 93),Z1155,Z1155⟩,⟨(R Z2020 u47 47),(R (R Z7370 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2859⟩,⟨⟨Z353,Z4861,Z353,Z353⟩,⟨(R u26 Z1325 26),Z6734,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2204 u105 105),Z7507,(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z3250⟩,⟨⟨(R Z613 u80 80),(R (R Z5056 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1575,(R (R Z7059 u16 16) u80 80),Z1575,Z1575⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z7664,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,Z3614⟩,⟨⟨Z998,(R (R (R Z5410 u62 62) u84 84) u126 126),Z998,Z998⟩,⟨(R u43 Z1789 43),(R (R Z7271 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2668 124),(R (R Z7826 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4048⟩⟩,⟨⟨⟨Z165,Z4632,Z165,Z165⟩,⟨Z1207,Z5753,Z1207,Z1207⟩,⟨Z2051,Z7401,Z2051,Z2051⟩,Z2889⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4894,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1391,(R (R Z6775 u16 16) u80 80),Z1391,Z1391⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7559,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3375⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5257,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1591,(R (R Z7127 u64 64) u128 128),Z1591,Z1591⟩,⟨(R u113 Z2516 113),Z7692,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3707⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5523 u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1866,(R (R Z7303 u16 16) u80 80),Z1866,Z1866⟩,Z2750,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4364 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1110,Z1110⟩,⟨(R u109 Z1918 109),(R (R Z7332 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2796⟩,⟨⟨(R Z244 u70 70),(R (R Z4730 u62 62) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1249 u84 84) u87 87),Z5789,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2078,Z7436,Z2078,Z2078⟩,(R u107 Z3037 107)⟩,⟨⟨Z512,(R (R (R Z4977 u62 62) u87 87) u126 126),Z512,Z512⟩,⟨Z1419,Z6819,Z1419,Z1419⟩,⟨(R u45 Z2309 45),(R (R Z7604 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5329 u84 84) u87 87) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1656,(R (R Z7177 u16 16) u80 80),Z1656,Z1656⟩,⟨(R u113 Z2557 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4420 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u70 70),(R (R (R Z5661 u62 62) u93 93) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1980,(R (R Z7353 u16 16) u80 80),Z1980,Z1980⟩,(R Z2838 u87 87)⟩,⟨⟨Z330,(R Z4792 u84 84),Z330,Z330⟩,⟨(R u26 Z1313 26),Z5843,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2100,(R (R Z7473 u64 64) u128 128),Z2100,Z2100⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z5027 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1489,(R (R Z6868 u64 64) u128 128),Z1489,Z1489⟩,⟨(R u109 Z2357 109),Z7639,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3563⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5377 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1769,(R (R Z7226 u64 64) u128 128),Z1769,Z1769⟩,⟨Z2626,(R (R Z7786 u64 64) u128 128),Z2626,Z2626⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4582 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1159,(R Z5716 u93 93),Z1159,Z1159⟩,⟨Z2029,(R (R Z7379 u16 16) u80 80),Z2029,Z2029⟩,Z2867⟩,⟨⟨Z359,Z4868,Z359,Z359⟩,⟨(R u26 Z1330 26),Z6738,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2213 43),Z7517,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5206 u62 62) u84 84) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1579,Z7069,Z1579,Z1579⟩,⟨(R u49 Z2491 49),Z7668,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3619⟩,⟨⟨Z1002,(R (R Z5452 u62 62) u126 126),Z1002,Z1002⟩,⟨(R u107 Z1827 107),(R (R Z7289 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4068 u87 87)⟩⟩,⟨⟨⟨Z178,Z4648,Z178,Z178⟩,⟨Z1211,(R (R Z5759 u62 62) u126 126),Z1211,Z1211⟩,⟨Z2055,Z7411,Z2055,Z2055⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z414 1),Z4927,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,Z6785,Z1395,Z1395⟩,⟨(R u43 Z2246 43),(R (R Z7566 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3390⟩,⟨⟨Z724,(R (R Z5275 u62 62) u126 126),Z724,Z724⟩,⟨Z1608,Z7147,Z1608,Z1608⟩,⟨(R u113 Z2521 113),Z7703,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5536 u87 87) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1873,(R (R Z7308 u16 16) u80 80),Z1873,Z1873⟩,(R Z2759 u62 62),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4380 u87 87) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u6 Z1114 6),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u109 Z1931 109),(R (R Z7337 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2811⟩,⟨⟨(R u6 Z270 6),Z4743,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R Z1253 u84 84),Z5797,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2083,Z7444,Z2083,Z2083⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z542 107),(R Z5003 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1427 26),Z6826,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2315 109),Z7613,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩,⟨⟨(R u26 Z894 26),(R (R Z5335 u84 84) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1676 u80 80) u128 128),(R (R Z7183 u16 16) u80 80),(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R u49 Z2576 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1146 u70 70),(R (R Z5678 u62 62) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1992 u70 70),(R (R Z7360 u16 16) u80 80),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2843⟩,⟨⟨Z341,(R Z4816 u87 87),Z341,Z341⟩,⟨(R u26 Z1317 26),(R (R Z5855 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2176 u41 41),(R (R Z7485 u64 64) u128 128),(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z590 u16 16),(R (R Z5034 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1521,(R (R Z6882 u64 64) u128 128),Z1521,Z1521⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7644,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3574⟩,⟨⟨Z990,(R Z5390 u84 84),Z990,Z990⟩,⟨Z1773,Z7246,Z1773,Z1773⟩,⟨Z2651,Z7808,Z2651,Z2651⟩,(R Z3996 u87 87)⟩⟩,⟨⟨⟨Z139,Z4596,Z139,Z139⟩,⟨Z1163,(R Z5738 u93 93),Z1163,Z1163⟩,⟨Z2041,(R (R Z7390 u16 16) u80 80),Z2041,Z2041⟩,Z2873⟩,⟨⟨(R u6 Z369 6),Z4876,(R u6 Z369 6),(R u6 Z369 6)⟩,⟨Z1381,Z6750,Z1381,Z1381⟩,⟨(R u43 Z2224 43),Z7526,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3321⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5224 u87 87) u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1583,(R (R Z7094 u64 64) u128 128),Z1583,Z1583⟩,⟨(R u113 Z2508 113),Z7680,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩,⟨⟨Z1006,(R (R Z5486 u62 62) u126 126),Z1006,Z1006⟩,⟨Z1837,(R (R Z7294 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4092⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4676,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1217,Z5767,Z1217,Z1217⟩,⟨Z2059,Z7419,Z2059,Z2059⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z449 65),Z4932,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z6793,Z1404,Z1404⟩,⟨(R u107 Z2269 107),Z7570,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3432⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5281,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1621 u93 93),Z7155,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2526 49),(R (R Z7717 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩,⟨⟨(R u6 Z1098 6),(R Z5543 u87 87),(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z1877,(R (R Z7317 u16 16) u80 80),Z1877,Z1877⟩,Z2770,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4258 u84 84) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u6 Z1103 6),(R Z5551 u87 87),(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z1884,(R (R Z7323 u16 16) u80 80),Z1884,Z1884⟩,(R Z2782 u126 126)⟩,⟨⟨(R u6 (R u1 Z195 1) 6),Z4696,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1222,Z5778,Z1222,Z1222⟩,⟨Z2064,Z7425,Z2064,Z2064⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z489,(R Z4945 u84 84),Z489,Z489⟩,⟨Z1411,Z6801,Z1411,Z1411⟩,⟨(R u107 Z2275 107),Z7583,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3460⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5296 u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1647 u64 64),(R (R Z7166 u64 64) u128 128),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2550 113),Z7725,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩,⟨⟨⟨Z35,(R Z4394 u87 87),Z35,Z35⟩,⟨Z1126,(R Z5577 u87 87),Z1126,Z1126⟩,⟨(R u6 Z1956 6),(R (R Z7343 u16 16) u80 80),(R u6 Z1956 6),(R u6 Z1956 6)⟩,Z2821⟩,⟨⟨Z308,(R Z4770 u87 87),Z308,Z308⟩,⟨(R Z1304 u90 90),Z5819,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2090,(R (R Z7452 u64 64) u128 128),Z2090,Z2090⟩,(R u124 Z3093 124)⟩,⟨⟨(R u107 Z554 107),Z5013,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 Z1458 124),Z6842,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2327 109),(R (R Z7626 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3519⟩,⟨⟨(R Z934 u90 90),(R Z5353 u84 84),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7192,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4546 u62 62) u93 93) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1152,Z5701,Z1152,Z1152⟩,⟨Z2006,(R (R Z7366 u16 16) u80 80),Z2006,Z2006⟩,Z2852⟩,⟨⟨(R Z350 u87 87),(R (R Z4847 u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1322 26),(R (R Z5868 u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2201,(R (R Z7500 u64 64) u128 128),Z2201,Z2201⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z605,Z5047,Z605,Z605⟩,⟨Z1572,(R (R Z7054 u16 16) u80 80),Z1572,Z1572⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7659 u64 64) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3591⟩,⟨⟨Z995,(R (R (R Z5401 u62 62) u84 84) u126 126),Z995,Z995⟩,⟨Z1780,Z7255,Z1780,Z1780⟩,⟨(R u124 Z2662 124),(R (R Z7816 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4036⟩⟩,⟨⟨⟨Z161,(R (R Z4616 u62 62) u126 126),Z161,Z161⟩,⟨Z1204,(R (R (R Z5748 u62 62) u93 93) u126 126),Z1204,Z1204⟩,⟨(R Z2048 u111 111),(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2885⟩,⟨⟨Z389,Z4885,Z389,Z389⟩,⟨Z1388,(R (R Z6769 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u107 Z2238 107),Z7547,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3353⟩,⟨⟨(R u78 Z716 78),(R Z5247 u93 93),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1588,Z7115,Z1588,Z1588⟩,⟨(R u113 Z2513 113),Z7688,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3682⟩,⟨⟨Z1044,(R (R Z5508 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1862,(R (R Z7299 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2725 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R (R Z4116 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4296 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1107 6),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1888,(R (R Z7329 u16 16) u80 80),Z1888,Z1888⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z4714 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1243,(R (R Z5784 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2068,(R (R Z7433 u64 64) u128 128),Z2068,Z2068⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z500,(R Z4970 u87 87),Z500,Z500⟩,⟨(R u26 Z1415 26),Z6815,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2299 45),Z7592,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5312 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4408 u87 87),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1134,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1134,Z1134⟩,⟨Z1964,(R (R Z7348 u16 16) u80 80),Z1964,Z1964⟩,(R Z2835 u87 87)⟩,⟨⟨Z321,(R Z4789 u84 84),Z321,Z321⟩,⟨(R u26 Z1310 26),(R (R Z5837 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2097,Z7463,Z2097,Z2097⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z559,Z5020,Z559,Z559⟩,⟨Z1477,Z6858,Z1477,Z1477⟩,⟨(R u45 Z2331 45),Z7633,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3545⟩,⟨⟨Z960,(R (R (R (R Z5371 u62 62) u84 84) u93 93) u126 126),Z960,Z960⟩,⟨Z1755,(R (R Z7201 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1156,(R Z5712 u93 93),Z1156,Z1156⟩,⟨(R Z2021 u47 47),(R (R Z7374 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u6 Z354 6),Z4864,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u26 Z1326 26),Z6735,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2205 u105 105),Z7509,(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3252⟩,⟨⟨(R Z614 u80 80),(R (R Z5194 u84 84) u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1576,(R (R Z7065 u16 16) u80 80),Z1576,Z1576⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z7665,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,Z3615⟩,⟨⟨Z999,(R (R (R Z5413 u62 62) u84 84) u126 126),Z999,Z999⟩,⟨(R u107 Z1815 107),(R (R Z7277 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2671 124),(R (R Z7829 u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z4056⟩⟩,⟨⟨⟨Z172,Z4636,Z172,Z172⟩,⟨Z1208,Z5754,Z1208,Z1208⟩,⟨Z2052,Z7403,Z2052,Z2052⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z402 u70 70),(R (R Z4896 u62 62) u126 126),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1392,(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),Z1392,Z1392⟩,⟨Z2242,(R (R Z7560 u64 64) u128 128),Z2242,Z2242⟩,Z3378⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z5258 u93 93),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1592,Z7129,Z1592,Z1592⟩,⟨(R u113 Z2517 113),Z7693,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3708⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5525 u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1867,(R (R Z7305 u16 16) u80 80),Z1867,Z1867⟩,(R Z2756 u62 62),(R Z4200 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4374 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1111 6),(R Z5566 u87 87),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u109 Z1924 109),(R (R Z7333 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2797⟩,⟨⟨(R u6 Z263 6),(R (R Z4732 u62 62) u126 126),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5790,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2079,Z7440,Z2079,Z2079⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z519 43),Z4992,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1421,Z6821,Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z7607,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5330 u84 84) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1662,(R (R Z7178 u16 16) u80 80),Z1662,Z1662⟩,⟨(R u113 Z2558 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4476,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1143,(R Z5662 u93 93),Z1143,Z1143⟩,⟨Z1981,(R (R Z7354 u16 16) u80 80),Z1981,Z1981⟩,(R Z2839 u87 87)⟩,⟨⟨Z331,(R Z4795 u84 84),Z331,Z331⟩,⟨(R u26 Z1314 26),(R (R Z5845 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2101,(R (R Z7478 u64 64) u128 128),Z2101,Z2101⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R Z587 u16 16),Z5030,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1490,Z6876,Z1490,Z1490⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7641,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3564⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5378 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1770,(R (R Z7237 u64 64) u128 128),Z1770,Z1770⟩,⟨Z2628,(R (R Z7790 u64 64) u128 128),Z2628,Z2628⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4584 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,(R (R (R Z5723 u62 62) u93 93) u126 126),Z1160,Z1160⟩,⟨Z2032,(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),Z2032,Z2032⟩,Z2869⟩,⟨⟨Z363,Z4871,Z363,Z363⟩,⟨Z1360,Z6742,Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z7519,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z618,(R Z5207 u84 84),Z618,Z618⟩,⟨Z1580,(R (R Z7081 u64 64) u128 128),Z1580,Z1580⟩,⟨(R u49 Z2495 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3620⟩,⟨⟨Z1003,(R (R (R Z5462 u62 62) u93 93) u126 126),Z1003,Z1003⟩,⟨(R u107 Z1828 107),(R (R Z7291 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4076⟩⟩,⟨⟨⟨Z185,Z4656,Z185,Z185⟩,⟨Z1213,Z5761,Z1213,Z1213⟩,⟨Z2056,Z7412,Z2056,Z2056⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z434 65),Z4928,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,Z6786,Z1397,Z1397⟩,⟨(R u43 Z2247 43),Z7567,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3392⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5276,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1617,Z7149,Z1617,Z1617⟩,⟨Z2522,(R (R Z7704 u64 64) u128 128),Z2522,Z2522⟩,Z3735⟩,⟨⟨Z1095,(R (R Z5537 u87 87) u93 93),Z1095,Z1095⟩,⟨Z1874,(R (R Z7309 u16 16) u80 80),Z1874,Z1874⟩,(R Z2760 u62 62),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4384 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u6 Z1115 6),(R Z5572 u87 87),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u109 Z1936 109),(R (R Z7339 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2812⟩,⟨⟨(R (R u6 Z271 6) u14 14),Z4746,(R (R u6 Z271 6) u14 14),(R (R u6 Z271 6) u14 14)⟩,⟨Z1254,Z5798,Z1254,Z1254⟩,⟨Z2084,Z7445,Z2084,Z2084⟩,(R u124 Z3080 124)⟩,⟨⟨(R u107 Z545 107),(R Z5004 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1430,Z6827,Z1430,Z1430⟩,⟨(R u109 Z2316 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3500⟩,⟨⟨Z906,(R (R Z5336 u84 84) u87 87),Z906,Z906⟩,⟨(R (R Z1677 u80 80) u128 128),(R (R Z7184 u16 16) u80 80),(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨(R u49 Z2579 49),Z7754,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4506 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u70 70),(R (R Z5685 u62 62) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1993 u70 70),(R (R (R (R Z7361 u16 16) u64 64) u80 80) u128 128),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2844⟩,⟨⟨Z344,(R Z4817 u87 87),Z344,Z344⟩,⟨(R u26 Z1318 26),Z5856,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2177 u41 41),(R (R Z7487 u64 64) u128 128),(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R Z591 u16 16),Z5035,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1524 26),(R (R Z6883 u64 64) u128 128),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨Z2435,Z7647,Z2435,Z2435⟩,Z3575⟩,⟨⟨Z991,(R Z5391 u84 84),Z991,Z991⟩,⟨Z1774,(R (R Z7247 u64 64) u128 128),Z1774,Z1774⟩,⟨(R Z2653 u60 60),Z7809,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z4004⟩⟩,⟨⟨⟨Z141,Z4600,Z141,Z141⟩,⟨Z1164,(R Z5739 u93 93),Z1164,Z1164⟩,⟨(R Z2043 u111 111),(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2876⟩,⟨⟨Z372,Z4878,Z372,Z372⟩,⟨Z1382,(R (R Z6763 u64 64) u128 128),Z1382,Z1382⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7530 u64 64) u128 128),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3322⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5225 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1584,Z7102,Z1584,Z1584⟩,⟨(R u113 Z2509 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩,⟨⟨Z1007,(R (R Z5492 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1849,(R (R Z7295 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4100⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4680,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1218,Z5769,Z1218,Z1218⟩,⟨Z2060,Z7421,Z2060,Z2060⟩,(R Z2942 u105 105)⟩,⟨⟨(R Z455 u105 105),(R (R Z4935 u62 62) u126 126),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1407,Z6794,Z1407,Z1407⟩,⟨(R u107 Z2270 107),Z7574,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3433⟩,⟨⟨(R Z750 u47 47),(R (R Z5283 u62 62) u126 126),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z7157 u64 64) u128 128),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2528 49),Z7718,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3760⟩,⟨⟨Z1099,(R Z5546 u87 87),Z1099,Z1099⟩,⟨Z1878,(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),Z1878,Z1878⟩,Z2773,Z4240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23779 ok23779)
