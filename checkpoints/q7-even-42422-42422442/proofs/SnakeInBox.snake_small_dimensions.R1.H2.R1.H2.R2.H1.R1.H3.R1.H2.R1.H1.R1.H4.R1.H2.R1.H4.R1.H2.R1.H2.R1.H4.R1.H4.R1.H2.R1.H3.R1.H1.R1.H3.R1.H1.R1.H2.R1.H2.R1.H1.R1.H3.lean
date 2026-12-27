import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s36173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 57349) (lf 57349)) (node (lf 1279072873654468628) (lf 116561319690324) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527523827993837576) (lf 7527172394363048755240) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605864921497911300) (lf 3490125) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 1134986279256588304) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028331806735) (lf 1135006070466347060) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 11007164452) (lf 16846266603) (lf 16846266603))) (node (node (lf 43431850270727) (lf 3416479) (lf 43431850270727) (lf 43431850270727)) (node (lf 1958031) (lf 92363272028188) (lf 1958031) (lf 1958031)) (node (lf 102762974726248130400632852) (lf 927851479636181056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 8707908129171172032550) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004372998013082) (lf 756691603112132638) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826971) (lf 116012436684880) (lf 1826971) (lf 1826971)) (lf 16980549869))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104918) (lf 711647907975233552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7969930299079227113608) (lf 123156845821996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 91268860657676) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749927) (lf 711652308303462424) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 917568) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 15570567272) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892706443) (lf 13087408144) (lf 13892706443) (lf 13892706443)) (node (lf 837768498751226002) (lf 837768490630152220) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 974871) (lf 116556286296128) (lf 974871) (lf 974871)) (node (lf 134706483601589) (lf 114361960628286) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 1335360) (lf 117110136283269) (lf 117110136283269)) (node (lf 565315) (lf 113260301500446) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 14966980688) (lf 8389369933) (lf 8389369933)) (lf 9408965512754617893054))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 711647914015047696) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 94566053969964) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 81373390077966) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 129205167038635) (lf 10201530392) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418129) (lf 13691191372) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856929871) (lf 6272640672762163413028) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 79724190736521) (lf 107212585173016) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 102262634922012) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 954873079682203720) (lf 6510288981) (lf 6510288981)) (node (lf 8523800679) (lf 134155988795496) (lf 8523800679) (lf 8523800679))) (node (node (lf 711652314142883974) (lf 1335408) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 112713432342661) (lf 86869472182302) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 1044951125180874820) (lf 1826975) (lf 1826975)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 125905692565637) (lf 112159850332176) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323589) (lf 7822257255745224917044) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205353373736) (lf 134149948997646) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 927825093638864920) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 138553498501216) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 8560226089090658467876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114909770817673) (lf 13087146012) (lf 114909770817673) (lf 114909770817673)) (node (lf 8120705049) (lf 1008918473160097820) (lf 8120705049) (lf 8120705049)) (node (lf 761931) (lf 1098994316682887176) (lf 761931) (lf 761931)) (lf 16980599027)) (node (node (lf 972865490711134344) (lf 113260637044800) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15503794375) (lf 11274813480) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 7231862342004387381256) (lf 942187) (lf 942187)) (lf 3375377)))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 900812292504485928) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 720657313635139596) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499207) (lf 3457359) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241189) (lf 7600977371862391160848) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 113262180548666) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 11141382182) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593089371192508422) (lf 3539325) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1417385) (lf 92366493253660) (lf 1417385) (lf 1417385)) (node (lf 8117540287063797563540) (lf 927853678659469376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867061) (lf 107763548586026) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190509573) (lf 13087703092) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356244511) (lf 94568603549726) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 14161313828) (lf 2056395) (lf 2056395)) (lf 2089087))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 88521357598865) (lf 837748699420655632) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560262142083443753096) (lf 139649520484396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 97865930522636) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399558) (lf 3375457) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 94568200896536) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523155985) (lf 112163608428616) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307900154029) (lf 936853186835775550) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892837519) (lf 107212048302096) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376418857106) (lf 13422362652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777863) (lf 8053981248) (lf 1777863) (lf 1777863)) (node (lf 134705544077493) (lf 134153170223166) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 13423370312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1630403) (lf 10604183582) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 15838576723) (lf 15101305037) (lf 15101305037)) (lf 17047716064))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 94567664025616) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 12080119860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642343) (lf 1071944681774759950) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 837753101628162072) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 123159127523406) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573222) (lf 8781397866791225835556) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 88520417992841) (lf 107212987154460) (lf 88520417992841) (lf 88520417992841)) (node (lf 99517749035156) (lf 116553870213148) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288969) (lf 8265069198701746569292) (lf 6510288969) (lf 6510288969)) (node (lf 8121147497) (lf 8707800059272789360708) (lf 8121147497) (lf 8121147497))) (node (node (lf 10330573011789929414664) (lf 1335416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377247941) (lf 900806794946347038) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 1099005866588143720) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 9664593936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323533) (lf 918833285130879028) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542568) (lf 90169885884436) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112709673787525) (lf 3277173) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218125) (lf 10603446300) (lf 15906218125) (lf 15906218125)) (node (lf 1008921229322158224) (lf 17046683760) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1657386792662171728) (lf 8781695104366632828964) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (node (lf 1405189057927249944) (lf 1144026463994478620) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 1007699) (lf 950367282910494732) (lf 1007699) (lf 1007699)) (lf 17114816747)) (node (node (lf 1946378259) (lf 10939727936) (lf 1946378259) (lf 1946378259)) (node (lf 15503777927) (lf 116559507521576) (lf 15503777927) (lf 15503777927)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349)) (lf 3490065)))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399822) (lf 684626310076760080) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035269) (lf 1144006672785473576) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 10738565132) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 3375445) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751766537) (lf 1143993478646005776) (lf 2751766537) (lf 2751766537)) (node (lf 131405532717255) (lf 12483231802) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 11409817642) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 3441023) (lf 113809185431691) (lf 113809185431691)) (node (lf 11544101008) (lf 837764092583575580) (lf 11544101008) (lf 11544101008)) (node (lf 729159) (lf 112158239719488) (lf 729159) (lf 729159)) (node (lf 68727329169461) (lf 130853293113386) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 98966986162228) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1432213955031851066) (lf 98966650126366) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1810525) (lf 14966636582) (lf 1810525) (lf 1810525)) (lf 14093884494345342271550))) (node (node (node (lf 1409392645) (lf 3309867) (lf 1409392645) (lf 1409392645)) (node (lf 88521290481808) (lf 927820693310242832) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893214411) (lf 918828890037256236) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 127552744914956) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 58827831877675) (lf 102264782405656) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192783) (lf 13422690376) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127393965) (lf 1062957274937262148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898509) (lf 878296495538143256) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852171315) (lf 15033171996) (lf 7852171315) (lf 7852171315)) (node (lf 2023635) (lf 7600977402648716738632) (lf 2023635) (lf 2023635)) (node (lf 1103514964915290292) (lf 130855037943876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677910023) (lf 13826023502) (lf 1677910023) (lf 1677910023)) (node (lf 55531042054213) (lf 837756400163045406) (lf 55531042054213) (lf 55531042054213)) (node (lf 16980353229) (lf 15973638254) (lf 16980353229) (lf 16980353229)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3309887) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 9297933711458680799248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939107644646129676) (lf 116560312827956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642281) (lf 7674593210272011567118) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559941) (lf 3342701) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 954846689523925016) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573325) (lf 139651802185806) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718443) (lf 104464611000356) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940559) (lf 1597468) (lf 14026940559) (lf 14026940559)) (node (lf 134152566636692) (lf 139646432968732) (lf 134152566636692) (lf 134152566636692)) (node (lf 5973286937) (lf 1008919573745631310) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 88520954912905) (lf 16913031292) (lf 88520954912905) (lf 88520954912905)) (node (lf 7822338331541218279556) (lf 9298113863140357341214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101304993) (lf 81372987424776) (lf 15101304993) (lf 15101304993)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 1324080283297005574) (lf 837748699823554576) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306960629901) (lf 98964100087860) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 97866467393556) (lf 1925227) (lf 1925227))) (node (node (lf 918813498284261508) (lf 3424633) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564843) (lf 927828389891653660) (lf 1564843) (lf 1564843)) (node (lf 1728707) (lf 900822184887844922) (lf 1728707) (lf 1728707)) (node (lf 8255348851) (lf 104464745218086) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403094675) (lf 107212987826206) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 116555749425180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007643) (lf 14161133582) (lf 1007643) (lf 1007643)) (lf 2072701)) (node (node (lf 10671579275) (lf 1008916280780783688) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874309) (lf 138549740404776) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 104462731952136) (lf 1925351) (lf 1925351)) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 105014166282395) (lf 7526956208386795044880) (lf 105014166282395) (lf 105014166282395)) (node (lf 128106595131529) (lf 109962706092076) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 1098966279404814348) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111941) (lf 3490133) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342766245) (lf 927825091356753944) (lf 11342766245) (lf 11342766245)) (node (lf 8191291231262545068174) (lf 13690830912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 11946688562) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124972175) (lf 107212047613968) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920812058490978322) (lf 94566053412892) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974931) (lf 113257214492736) (lf 974931) (lf 974931)) (node (lf 112434676543674628493180980) (lf 127555295051826) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283283) (lf 12483584058) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551866527) (lf 102265185058846) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321693) (lf 1044951123972915250) (lf 6510321693) (lf 6510321693)) (lf 17114816703))) (node (node (node (lf 4630683653) (lf 3457325) (lf 4630683653) (lf 4630683653)) (node (lf 123156108083344) (lf 1143993478645252112) (lf 123156108083344) (lf 123156108083344)) (node (lf 13893197963) (lf 927836089292013612) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 7674701295563557027852) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 12550774955) (lf 113259898847256) (lf 12550774955) (lf 12550774955)) (node (lf 62127843418185) (lf 113263388508236) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930401964) (lf 1062977066146562152) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10035389073414974177288) (lf 13087473688) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3557072917) (lf 17046683676) (lf 3557072917) (lf 3557072917)) (node (lf 1630359) (lf 8265069196502723313736) (lf 1630359) (lf 1630359)) (node (lf 8121147507) (lf 130855843250256) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671562903) (lf 14228676692) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 927828389891932190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 1044951124778221630) (lf 778271) (lf 778271)) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063557) (lf 810727102059282448) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082829) (lf 138550545711156) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487820840) (lf 114358739402766) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42333143932933) (lf 3408241) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351139264859242508) (lf 1134990677303099416) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 123709085573265) (lf 138552693194836) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718415) (lf 129753378816036) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 116561319460892) (lf 10805715085) (lf 10805715085)) (node (lf 8120606761) (lf 1008916274136809500) (lf 8120606761) (lf 8120606761)) (node (lf 14564368537) (lf 950350789967396872) (lf 14564368537) (lf 14564368537)) (lf 8523833403)) (node (node (lf 720660063086346376) (lf 102262634922019) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 94569274638376) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1044923083607834632) (lf 843877) (lf 843877)) (lf 3211535))) (node (node (node (lf 40134926016521) (lf 3244363) (lf 40134926016521) (lf 40134926016521)) (node (lf 1324114368157466630) (lf 927820693310537744) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898132620) (lf 918833288083767348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960523) (lf 129752305074196) (lf 7449960523) (lf 7449960523))) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1368207) (lf 86869471903772) (lf 1368207) (lf 1368207)) (node (lf 64327672045637) (lf 927843785873408058) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 129753513033766) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 1144037459110920220) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 14161182740) (lf 2056413) (lf 2056413)) (lf 1711436585663037532)) (node (node (lf 837756402512576650) (lf 112163273179212) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729796874249) (lf 927833887450071080) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (lf 3424537))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 90117) (lf 90117)) (node (lf 1279072873654468620) (lf 1144030866671910996) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877768) (lf 7600959370658021179432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 8781695088973470040072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869319544422404) (lf 3359055) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 7527172381168909221904) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 12482773050) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 936838893184614436) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789811215) (lf 3441021) (lf 43432789811215) (lf 43432789811215)) (node (lf 11476983951) (lf 900812289282998300) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726246480931749908) (lf 1008916274136809536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528306159701) (lf 8781695105466144456742) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15944596496389) (lf 94566053412899) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126002723126591642) (lf 7379454321087469649950) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 122609506451536) (lf 1728715) (lf 1728715)) (lf 16980549853))) (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104910) (lf 756683904920027152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560226109437932765320) (lf 11543642156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 7674593209172499939340) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 3391835) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 711652312061558808) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523156041) (lf 983104) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824868412175078228012) (lf 15839002732) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671480967) (lf 89619861864464) (lf 10671480967) (lf 10671480967)) (node (lf 1089973376486105250) (lf 98960341893148) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 103367511432038938879508502) (lf 1135023662652096576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 127556100358206) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810731505810817156) (lf 548928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 581699) (lf 116558836432926) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 15570108499) (lf 6241755165) (lf 6241755165)) (lf 17114833121))) (node (node (node (lf 13221568645) (lf 3178809) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 92368640737296) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 1135001672419770412) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 10738581518) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3178857) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 138548666662936) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 138552156323916) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574823) (lf 91270471270436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520417992845) (lf 107212585238552) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702322573477) (lf 109955995140124) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 1008916275210747976) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 130857722298476) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253401) (lf 917571) (lf 1253401) (lf 1253401)) (node (lf 125908377215173) (lf 1134993975837982750) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 1062965523690389572) (lf 1843297) (lf 1843297)) (lf 3457287))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 125906229436549) (lf 113259361976336) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724033677) (lf 8264979113515059462196) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 8560226076996030562318) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017453136196747268) (lf 3539313) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125925) (lf 83570937692184) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322191048) (lf 139653010145376) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695761) (lf 8707800041680603316260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940553) (lf 10939727900) (lf 14026940553) (lf 14026940553)) (node (lf 8120508441) (lf 112157702848540) (lf 8120508441) (lf 8120508441)) (node (lf 1007709) (lf 116009215295500) (lf 1007709) (lf 1007709)) (lf 16980599019)) (node (node (lf 972865490711117960) (lf 113254932701248) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13490512007) (lf 109962437656616) (lf 13490512007) (lf 13490512007)) (node (lf 876611) (lf 8560027915313891016712) (lf 876611) (lf 876611)) (lf 3408145)))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1138821) (lf 1138821)) (node (lf 34636696838159) (lf 13087211632) (lf 34636696838159) (lf 34636696838159)) (node (lf 110514274869385) (lf 9371846801737359360040) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 6051198665889813790732) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325703) (lf 3490127) (lf 92919001325703) (lf 92919001325703)) (node (lf 2751782921) (lf 918813496337596432) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644899552838074382) (lf 116560715481146) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 882796797167697958) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593097067773902854) (lf 3359103) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1417361) (lf 92367030124572) (lf 1417361) (lf 1417361)) (node (lf 9003002018649834406036) (lf 954875276826345536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306045013) (lf 114360618450986) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46732801187861) (lf 837768497676632116) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956091) (lf 7527046288075924013086) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 11006631972) (lf 1663131) (lf 1663131)) (lf 14093884496544902529118))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 79169132396560) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 7527109346167288709164) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 104463000387596) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399556) (lf 3408225) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749897) (lf 98966247473176) (lf 15637749897) (lf 15637749897)) (node (lf 53331750412361) (lf 113263120072776) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 1098982773421408318) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7600770206283894702214) (lf 1135014318145765392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 13690830876) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 138546787516480) (lf 2023641) (lf 2023641)) (node (lf 1135041812513980628) (lf 114362363281476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087250813060) (lf 13691543628) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1663171) (lf 138549069316126) (lf 1663171) (lf 1663171)) (node (lf 16980386013) (lf 15839420524) (lf 16980386013) (lf 16980386013)) (lf 2080992))) (node (node (node (lf 11074183301) (lf 3506491) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 6862963493724590800912) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 109963242962996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642341) (lf 90169483231246) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944059559947) (lf 3178861) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 900803493190172696) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 13825343566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503521126143666995278) (lf 93469494558756) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114908697059465) (lf 92369915805724) (lf 114908697059465) (lf 114908697059465)) (node (lf 134152566751396) (lf 123151745286172) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120967257) (lf 927853680941187148) (lf 8120967257) (lf 8120967257)) (node (lf 8121131113) (lf 8781695128555888640080) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520954929301) (lf 983107) (lf 88520954929301) (lf 88520954929301)) (node (lf 117111747289221) (lf 918821193455861790) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 76974940848136) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 9664659472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960629957) (lf 927840484519837748) (lf 130306960629957) (lf 130306960629957)) (node (lf 1049465172316979368) (lf 7231862348601457147924) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 86865713807388) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 16912449656) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657386792662138960) (lf 8781713118765142343716) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1008919572671741980) (lf 1531963) (lf 1531963)) (node (lf 679963) (lf 950373879980359692) (lf 679963) (lf 679963)) (lf 17114816699)) (node (node (lf 3959660571) (lf 139651063988288) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 123156577386536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 8781397851398063046664) (lf 1990885) (lf 1990885)) (lf 3522833)))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777367054) (lf 83572547584016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455598217) (lf 98967589650476) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 882793497290637324) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (node (lf 7046766629) (lf 10200776728) (lf 7046766629) (lf 7046766629)) (node (lf 113813078204559) (lf 138550948364346) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930667) (lf 1044928582776586282) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 918828887084204060) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 1135019264605519936) (lf 974937) (lf 974937)) (node (lf 64328208916533) (lf 134151828045866) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 83418980840616371656237060) (lf 107214464221236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1432213954964701214) (lf 6862999530218191224862) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 6510321749) (lf 14161362986) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718))) (node (node (node (lf 2483134469) (lf 3326251) (lf 2483134469) (lf 2483134469)) (node (lf 123156108132504) (lf 1008885487810871312) (lf 123156108132504) (lf 123156108132504)) (node (lf 15772262603) (lf 9298077842039919706156) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 129751768203276) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033287691) (lf 3514795) (lf 5033287691) (lf 5033287691)) (node (lf 10994520700901422022666) (lf 10201071640) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 53331750412305) (lf 13422755912) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135037413930598604) (lf 1044949473497514064) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361898505) (lf 878300893584719896) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 917532) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 8265060189303468556360) (lf 1728663) (lf 1728663)) (node (lf 9298262528114529304756) (lf 134153572876356) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080563219) (lf 14227767331) (lf 2080563219) (lf 2080563219)) (node (lf 55531042086981) (lf 9371783745845017919518) (lf 55531042086981) (lf 55531042086981)) (node (lf 794719) (lf 16376291444) (lf 794719) (lf 794719)) (lf 3195139))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 9371720687753653223440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114897932) (lf 123157382692916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 93468018163726) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351104630041640972) (lf 1008889885857677336) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912858316945) (lf 123159530176596) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452495) (lf 107763145932836) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417976457) (lf 112161125400604) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362510377) (lf 918844280247222300) (lf 4362510377) (lf 4362510377)) (node (lf 8120901657) (lf 1144027563506401358) (lf 8120901657) (lf 8120901657)) (lf 8523849851)) (node (node (lf 119307817394325) (lf 17046986878) (lf 119307817394325) (lf 119307817394325)) (node (lf 8412634141899923931268) (lf 86869472575518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272225) (lf 738678308946083848) (lf 15101272225) (lf 15101272225)) (lf 3244301))) (node (node (node (lf 40133315338247) (lf 3424585) (lf 40133315338247) (lf 40133315338247)) (node (lf 1324114368224616482) (lf 7600896307069098344464) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8707854109071898132676) (lf 1135006070465888308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 107762072190996) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400975) (lf 954849988058529820) (lf 1400975) (lf 1400975)) (node (lf 1990867) (lf 918836583665762362) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 107763280150566) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 86869471944734) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 116556286296092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608356753915930) (lf 14966439950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1711436586065756268)) (node (node (lf 12550660251) (lf 109964249923656) (lf 12550660251) (lf 12550660251)) (node (lf 44535120437257) (lf 139649252048936) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (lf 3277077)))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 88521357582479) (lf 7600743184681767469072) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107132035209) (lf 112161729380396) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 90169349013516) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001391241) (lf 3539285) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 954846689523630104) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297806) (lf 13825065024) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 12751994942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892722831) (lf 9663963152) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 1135001672419213340) (lf 102816485367955) (lf 102816485367955)) (node (lf 679959) (lf 113257751363648) (lf 679959) (lf 679959)) (node (lf 112434676557187076642734132) (lf 129754318340146) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 99516071190661) (lf 12482797626) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325151) (lf 10603724830) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 14161526846) (lf 6241820749) (lf 6241820749)) (lf 17114783983))) (node (node (node (lf 4630814725) (lf 3506477) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 6346391609265000529936) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 9298086849239174463532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 8560226075896518934540) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 116558433779736) (lf 11611234443) (lf 11611234443)) (node (lf 44535388905489) (lf 116561923440716) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135037413527748780) (lf 1071984265401319528) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1225023080250851340) (lf 900827138058944536) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7852171301) (lf 102258876825628) (lf 7852171301) (lf 7852171301)) (node (lf 2023575) (lf 927851481917931592) (lf 2023575) (lf 2023575)) (node (lf 8523817079) (lf 134154378182736) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 954849988058808350) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 1062965523287736382) (lf 1843423) (lf 1843423)) (lf 3293443))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 102264245534736) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886871749) (lf 139650057355316) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807456308923179341512744) (lf 127552879132686) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 7600959361861928157208) (lf 11611234469) (lf 11611234469)) (node (lf 123709085556937) (lf 139652204838996) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983758) (lf 130852890460196) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114909770817677) (lf 123156241842204) (lf 114909770817677) (lf 114909770817677)) (node (lf 8120606745) (lf 109958679560220) (lf 8120606745) (lf 8120606745)) (node (lf 15101272265) (lf 14161084424) (lf 15101272265) (lf 15101272265)) (lf 8255332411)) (node (node (lf 7969714099905612644488) (lf 109955995140131) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5302198343) (lf 98967321215016) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 1062937482117349384) (lf 876645) (lf 876645)) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 3375437) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766215) (lf 1008885487811166224) (lf 11342766215) (lf 11342766215)) (node (lf 8707854107422429315212) (lf 927840486801653812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 134150351650836) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 1958055) (lf 1134993975837704220) (lf 1958055) (lf 1958055)) (node (lf 64327135043605) (lf 102262635364410) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 130853024677926) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 8053981212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810587) (lf 14966489108) (lf 1810587) (lf 1810587)) (lf 16980599029)) (node (node (lf 15944730714125) (lf 1135019269370642508) (lf 15944730714125) (lf 15944730714125)) (node (lf 99135754527527676485877828) (lf 1008898681950699560) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315)) (lf 3375389))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 123158389456992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485861384) (lf 7822320299542938452008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 720654015100207116) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3408207) (lf 84122371432583) (lf 84122371432583)) (node (lf 2751782949) (lf 7600959357463881646096) (lf 2751782949) (lf 2751782949)) (node (lf 100948774286038799349235726) (lf 109963645616186) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 1044925284241702948) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 3473789) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040419471) (lf 927833887449874460) (lf 16040419471) (lf 16040419471)) (node (lf 134704470204565) (lf 109958679560256) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415253) (lf 97867943788586) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004497941) (lf 1144008874291871788) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227823600260169882) (lf 756691606333358110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 127557510103144) (lf 2056403) (lf 2056403)) (lf 16980484317))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 774698303697944592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262138234951729288) (lf 11543707692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 93467883945996) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3490139) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342749833) (lf 92369177608216) (lf 11342749833) (lf 11342749833)) (node (lf 53331750412365) (lf 16912449600) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 15973220462) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113810124955783) (lf 107212047908880) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089970077883973778) (lf 12482723868) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777875) (lf 123152819290176) (lf 1777875) (lf 1777875)) (node (lf 139104664461493) (lf 129755123646526) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954846693886673028) (lf 1597504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 614467) (lf 123155906297886) (lf 614467) (lf 614467)) (node (lf 8389369885) (lf 15570985064) (lf 8389369885) (lf 8389369885)) (lf 2081020))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 756683906530738192) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 1135001672419835948) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 936836692953399310) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 15772115115) (lf 139648178307096) (lf 15772115115) (lf 15772115115)) (node (lf 53331750363153) (lf 139651667968076) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856897103) (lf 7674593222366639472676) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9731956877) (lf 1135014318682636312) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 112155286831132) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 1144024264971518024) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 134156257230956) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910025) (lf 1597552) (lf 1677910025) (lf 1677910025)) (node (lf 117111478853765) (lf 1144001175226941470) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1098994320709419076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 116557896908816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306960662733) (lf 837768494790950964) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108474212521) (lf 10738630676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787531) (lf 3178869) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611185293) (lf 1143997876692516888) (lf 11611185293) (lf 11611185293)) (node (lf 941365585509941392) (lf 983152) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510992464) (lf 8781587017975575740452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027071633) (lf 13087211548) (lf 14027071633) (lf 14027071633)) (node (lf 1405158271601672216) (lf 112158239719452) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 761883) (lf 14161117196) (lf 761883) (lf 761883)) (lf 16980598971)) (node (node (lf 1269787) (lf 123156241842240) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 112161460944936) (lf 15503843527) (lf 15503843527)) (node (lf 106994141370981130044981282) (lf 8781388844198808289288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440913)))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1204357) (lf 1204357)) (node (lf 10551960965571011592206) (lf 139648916504688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147913) (lf 918826690477129768) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 81373255860236) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3244369) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046766631) (lf 918813496874467344) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300615) (lf 123157785346106) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 1044926383753330726) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365067) (lf 3383707) (lf 87420906365067) (lf 87420906365067)) (node (lf 1384593) (lf 1144006672784883740) (lf 1384593) (lf 1384593)) (node (lf 9002984002601856041108) (lf 1008918473160097856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528305913909) (lf 127554758180906) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83417800140907063963435012) (lf 98960341893155) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823350956063) (lf 774706004842872862) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 14966620196) (lf 2056347) (lf 2056347)) (lf 14093884496544902398014))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954577) (lf 900799095143366672) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302231115) (lf 837764096744439852) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 107761535320076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 1044928033423917192) (lf 810731500105793560) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434569) (lf 116561655005256) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590573) (lf 936856485370658884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 1144021517400522768) (lf 1187857) (lf 1187857)) (node (lf 3557187621) (lf 13825064988) (lf 3557187621) (lf 3557187621)) (node (lf 1777815) (lf 138546787582016) (lf 1777815) (lf 1777815)) (node (lf 1135041812513980596) (lf 127556503011396) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 13691805772) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 139648580960286) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 15838576735) (lf 14832804045) (lf 14832804045)) (lf 2064608))) (node (node (node (lf 13221666949) (lf 3522875) (lf 13221666949) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 774698308261478416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827885064449117683724) (lf 112162266251316) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454227529) (lf 7674584203072756809742) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 24740152582155) (lf 3195245) (lf 24740152582155) (lf 24740152582155)) (node (lf 59926403964965) (lf 918817891968090136) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553901283135817486237712) (lf 13825409102) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503584176538450182222) (lf 7674611236765148987428) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10805715087) (lf 1335324) (lf 10805715087) (lf 10805715087)) (node (lf 134152566751380) (lf 7516717084) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510288921) (lf 1008918474234003532) (lf 6510288921) (lf 6510288921)) (node (lf 8121032793) (lf 9003056057440805912656) (lf 8121032793) (lf 8121032793))) (node (node (lf 84122774184073) (lf 1597560) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311429) (lf 927828392710619166) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315920) (lf 7231754255613330292744) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326217))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 138548129792016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793800333) (lf 954862082686713908) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541313192) (lf 91269397528596) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112711552835717) (lf 3375481) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 900806791724777500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 696403) (lf 17046683768) (lf 696403) (lf 696403)) (node (lf 1657386792527921232) (lf 93469628776486) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3422724115) (lf 918823944785068062) (lf 3422724115) (lf 3422724115)) (node (lf 34638576115755) (lf 113257751363612) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 1062926485121818636) (lf 1007691) (lf 1007691)) (lf 16846315707)) (node (node (lf 3959676955) (lf 918844288233209928) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 11275206696) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 93467615510536) (lf 1876163) (lf 1876163)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 88521357615255) (lf 684626312492679184) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107668906181) (lf 102266124582956) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 936836692819181580) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 3424597) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 83567178907672) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 139650460008506) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722662957) (lf 1062942981286101034) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (node (lf 63225878437907) (lf 927836086473162780) (lf 63225878437907) (lf 63225878437907)) (node (lf 729111) (lf 1144026463994478656) (lf 729111) (lf 729111)) (node (lf 112434676557187077582389300) (lf 107764085456946) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516071190675) (lf 107214464286772) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819325087) (lf 810734798640676894) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 14966669354) (lf 6510321741) (lf 6510321741)) (lf 17114816759))) (node (node (node (lf 4630618117) (lf 3391789) (lf 4630618117) (lf 4630618117)) (node (lf 123156108132496) (lf 79172353622032) (lf 123156108132496) (lf 123156108132496)) (node (lf 13758980235) (lf 9371864818334892130348) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 130851279847436) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 109961363914776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434513) (lf 138551887888456) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135037413930598572) (lf 1062963872007028816) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361882121) (lf 10939990040) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 983068) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 918844282663174216) (lf 1826967) (lf 1826967)) (node (lf 1135041811574325428) (lf 127557308317776) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 2080563207) (lf 14228414548) (lf 2080563207) (lf 2080563207)) (node (lf 97926090784102505085681668) (lf 900806791725056030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778319) (lf 16375513183) (lf 778319) (lf 778319)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 98965710602256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912724082885) (lf 12080513076) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 97866064740366) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42333143965709) (lf 3342703) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351139264859291684) (lf 83570400428056) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 123709085573321) (lf 14227996756) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 114360215797796) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731940489) (lf 113260637044764) (lf 9731940489) (lf 9731940489)) (node (lf 4362510361) (lf 927851479636181020) (lf 4362510361) (lf 4362510361)) (node (lf 15101272277) (lf 1144027563506466894) (lf 15101272277) (lf 15101272277)) (lf 8389615723)) (node (node (lf 119307280490633) (lf 17047249022) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670170696942895236) (lf 1134993975838441502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101206689) (lf 747685508200841224) (lf 15101206689) (lf 15101206689)) (lf 3293453))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 900799095143661584) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8117504253868195217548) (lf 1144013269854847028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 114359142055956) (lf 7315742795) (lf 7315742795))) (node (node (lf 918828891648401546) (lf 3473785) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1958059) (lf 1008893184392282140) (lf 1958059) (lf 1958059)) (node (lf 1728659) (lf 102262634971194) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 114360350015526) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 86869472206878) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 1135023662652096540) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810643) (lf 116009215361044) (lf 1810643) (lf 1810643)) (lf 1711436586065756252)) (node (node (lf 12550627475) (lf 109964249989192) (lf 12550627475) (lf 12550627475)) (node (lf 48933166948361) (lf 900812289283194920) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 114358336749576) (lf 1892547) (lf 1892547)) (lf 3326229)))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 105014166282391) (lf 684626315713904656) (lf 105014166282391) (lf 105014166282391)) (node (lf 128107668906121) (lf 113261241024556) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 7231862344203410636812) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 83570937004056) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125265038) (lf 14227767360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 13154648132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480971) (lf 10939924496) (lf 10671480971) (lf 10671480971)) (node (lf 133603213615283) (lf 1144008871808172060) (lf 133603213615283) (lf 133603213615283)) (node (lf 974919) (lf 1135020364117164096) (lf 974919) (lf 974919)) (node (lf 139104664576213) (lf 134152364916786) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235077) (lf 13087752250) (lf 117108257235077) (lf 117108257235077)) (node (lf 139650796044446) (lf 109961766567966) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389369941) (lf 14161576004) (lf 8389369941) (lf 8389369941)) (lf 17114783935))) (node (node (node (lf 9463472261) (lf 3162419) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 86871082516496) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 9371873825534146887724) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 8707800028486463782924) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403045515) (lf 3260771) (lf 10403045515) (lf 10403045515)) (node (lf 15772000427) (lf 123155503644696) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 123158993305676) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1099005863165591656) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080250851336) (lf 954870333587488792) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7852171285) (lf 927843783054671900) (lf 7852171285) (lf 7852171285)) (node (lf 9076798002143725928598) (lf 9371873840927309676616) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147495) (lf 129757942218856) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 1008893184392560670) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 1071972722542493758) (lf 1827023) (lf 1827023)) (lf 3326211))) (node (node (node (lf 79187223900077411688054791) (lf 3522881) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 99517413499013) (lf 9664200720) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 837768491032854580) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751456828358694338600) (lf 129751902421006) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 7822320290746845429784) (lf 11611234445) (lf 11611234445)) (node (lf 114912724066449) (lf 15033303136) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 134151425392676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940557) (lf 123158389325852) (lf 14026940557) (lf 14026940557)) (node (lf 4362412057) (lf 109959216431132) (lf 4362412057) (lf 4362412057)) (node (lf 15101272217) (lf 14966390792) (lf 15101272217) (lf 15101272217)) (lf 8255266875)) (node (node (lf 972865490711134356) (lf 112161125400640) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 98531217785703672605851654) (lf 810740296198815784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647)) (lf 3293455))) (node (node (node (lf 79790579942186610048679940) (lf 3391821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503532199) (lf 79172353916944) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898083468) (lf 927840487338524724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7181262891) (lf 8560226080294565445652) (lf 7181262891) (lf 7181262891))) (node (node (lf 17043571204107) (lf 3375485) (lf 17043571204107) (lf 17043571204107)) (node (lf 1564815) (lf 1144001175226662940) (lf 1564815) (lf 1564815)) (node (lf 102762974726248130400632900) (lf 1135009369001230394) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 134151559610406) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 92369916002344) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004372998078634) (lf 138546787516444) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827027) (lf 950367283447365652) (lf 1827027) (lf 1827027)) (lf 16980599021)) (node (node (lf 1279038238836817932) (lf 1008919579315667022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135164195684672269221896) (lf 92366493450280) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283)) (lf 3391773))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 123158389522528) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 114912455614661) (lf 900812291967615016) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 78074720927756) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454791) (lf 3440975) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 900799097828081680) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 112162668904506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 1062939682751217700) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961376916589078724614) (lf 3506557) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176328683662) (lf 1008898681950502940) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9003002018649834406084) (lf 109959216431168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867093) (lf 104465013653546) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 12080930868) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 756691606870229022) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 11006533668) (lf 1728667) (lf 1728667)) (lf 1139548161054703836))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 8191210140077751713934) (lf 9663905808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769480) (lf 138550008840236) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 7674611223571009454092) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637749925) (lf 756688304577249304) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434573) (lf 17046683712) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639725) (lf 16375873652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706439) (lf 900827137522073616) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 524316) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827033) (lf 123153356161088) (lf 1827033) (lf 1827033)) (node (lf 139104664330421) (lf 130854635290686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087250813074) (lf 13423108168) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1614019) (lf 10604118046) (lf 1614019) (lf 1614019)) (node (lf 15101305045) (lf 15571083368) (lf 15101305045) (lf 15101305045)) (lf 17047716064))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 7600815242275805528080) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 102266661453876) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1044923084010487822) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 837753097870065688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843385361) (lf 116562057658446) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574799) (lf 8560036937906308562980) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059469) (lf 1144021517937393688) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 113254932676636) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 1135017065582624840) (lf 5973385241) (lf 5973385241)) (node (lf 139654554599654) (lf 8560226106682844512324) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1677893641) (lf 983075) (lf 1677893641) (lf 1677893641)) (node (lf 125907571875973) (lf 900806794409476126) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517712) (lf 1062965524495695952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 123154966773776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 121510062301325) (lf 900818886352961588) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542600) (lf 1062937482922655764) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835723) (lf 3195253) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218149) (lf 756691601501437980) (lf 15906218149) (lf 15906218149)) (node (lf 1008921229322190992) (lf 16912449648) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657386792662171752) (lf 8707908128071660404772) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7674566190327676371080) (lf 139651063988252) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1405189058732654632) (lf 1135019264605519900) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 680011) (lf 14966423564) (lf 680011) (lf 680011)) (lf 17114816755)) (node (node (lf 2080612379) (lf 10939662400) (lf 2080612379) (lf 2080612379)) (node (lf 13893165191) (lf 113260972589096) (lf 13893165191) (lf 13893165191)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399830) (lf 139651063988336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119311039013061) (lf 918826691014000680) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 7231790286609372577804) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 3342673) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241161) (lf 927820695592353808) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 12483166266) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 1062940782262845478) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 11611218065) (lf 11543085084) (lf 11611218065) (lf 11611218065)) (node (lf 9003002017000365523092) (lf 112157702848576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329300565) (lf 129753781469226) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 83418980840614172431630340) (lf 98960543318068) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823216705567) (lf 9297933719155262193694) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 14161330214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544365527102))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 123705863905425) (lf 918813493921284112) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291179273090748661770) (lf 918828889500385324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944167) (lf 114358605185036) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3473761) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 810731503863889944) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 123158724870216) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307497500845) (lf 1044942876427747396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9346855575561) (lf 107212584484888) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187605) (lf 14227767324) (lf 3557187605) (lf 3557187605)) (node (lf 1728711) (lf 139646433427520) (lf 1728711) (lf 1728711)) (node (lf 1135041812513849524) (lf 129755526299716) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2080579607) (lf 13825761358) (lf 2080579607) (lf 2080579607)) (node (lf 46734412161093) (lf 837756396404949022) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 15839518828) (lf 16980353237) (lf 16980353237)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3244351) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 774698308798349328) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100344827939109294114947084) (lf 113261777895476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 91268994875406) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957888523) (lf 3244397) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964941) (lf 927825091357048856) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858317001) (lf 138552290541646) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 97867541135396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114909770817679) (lf 548892) (lf 114909770817679) (lf 114909770817679)) (node (lf 1098977826827436180) (lf 8053587996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901705) (lf 954876378217087054) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466164312)) (node (node (lf 88520954929289) (lf 16912769148) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172896167502018) (lf 954849990474891294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305041) (lf 78074452492296) (lf 15101305041) (lf 15101305041)) (lf 3178765))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 139647641436176) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 98963563216948) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108407095464) (lf 93468420816916) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 774698310208405636) (lf 3408249) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400999) (lf 918821190502694940) (lf 1400999) (lf 1400999)) (node (lf 1745107) (lf 139654889193596) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 97867675353126) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 1135020364117164060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 614427) (lf 1062965519932293132) (lf 614427) (lf 614427)) (lf 16846250171)) (node (node (lf 10671579283) (lf 954873085252239432) (lf 10671579283) (lf 10671579283)) (node (lf 40136939708425) (lf 11275272232) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 97865662087176) (lf 1876131) (lf 1876131)) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 88521357615247) (lf 7379382255796850196496) (lf 88521357615247) (lf 88521357615247)) (node (lf 119310502109321) (lf 11543248940) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 1062937482385784844) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 3473749) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046766601) (lf 918817891967795224) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125297862) (lf 13422362688) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 1098971778305130538) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671497359) (lf 3539327) (lf 10671497359) (lf 10671497359)) (node (lf 11289920815357093109794) (lf 94565516541980) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 680007) (lf 1008919572671742016) (lf 680007) (lf 680007)) (node (lf 112434528969722038816768052) (lf 114361155321906) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117108257235091) (lf 12482723875) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325179) (lf 810734802398773278) (lf 17114325179) (lf 17114325179)) (node (lf 8389402717) (lf 14161428530) (lf 8389402717) (lf 8389402717)) (lf 17114816751))) (node (node (node (lf 2483200005) (lf 3440941) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837821472912) (lf 79172890492944) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15772278987) (lf 927836088755142700) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 134149814779916) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 112160387203096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750395977) (lf 139651399532616) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 1098992669026058320) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1224988445433233416) (lf 10201096216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 16912449564) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 7822347338732888768584) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 129756331606096) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 14227767363) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 918821190502973470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 950373883335802942) (lf 1040479) (lf 1040479)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 6862999522521609830416) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323595) (lf 12080578612) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751488355205487820872) (lf 107761669537806) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42334217707533) (lf 3375473) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351139264859291660) (lf 83570937298968) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 114912858284177) (lf 14228062292) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040911055) (lf 127554355527716) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697043081) (lf 116559171977244) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120705077) (lf 954873077803057180) (lf 8120705077) (lf 8120705077)) (node (lf 14564368585) (lf 1135023662652325972) (lf 14564368585) (lf 14564368585)) (lf 8389615675)) (node (node (lf 119307817394313) (lf 1008913531397734458) (lf 119307817394313) (lf 119307817394313)) (node (lf 8412670172895966150788) (lf 1144001175227400222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 10738532360) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 3490121) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144904496058220550) (lf 918813493921579024) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707800064226900869260) (lf 918833287546896436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 127553281785876) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891447050372) (lf 3506553) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564839) (lf 86868935032860) (lf 1564839) (lf 1564839)) (node (lf 1744981) (lf 918836586618650682) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 127554489745446) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 1144021518340046878) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 123152819290140) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 950350790772703252) (lf 1810635) (lf 1810635)) (lf 1711436586065690716)) (node (node (lf 12550627467) (lf 1144024269602144328) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 918826688061112360) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (lf 3408153)))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 8191075032088930599054) (lf 684626316250775568) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443769540) (lf 116559775957036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 7674584201973245181964) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 3424599) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766217) (lf 86871619387416) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092016033906830) (lf 15033172032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630988) (lf 13959954512) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113810124955787) (lf 9664225296) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213598867) (lf 12080021532) (lf 133603213598867) (lf 133603213598867)) (node (lf 581655) (lf 116555749425216) (lf 581655) (lf 581655)) (node (lf 139104664576181) (lf 107764890763326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136316053) (lf 524323) (lf 117110136316053) (lf 117110136316053)) (node (lf 21475369022) (lf 112160789856286) (lf 21475369022) (lf 21475369022)) (node (lf 6241820701) (lf 14161674320) (lf 6241820701) (lf 6241820701)) (lf 17114718399))) (node (node (node (lf 10000343173) (lf 3195187) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 711647910256951312) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 954857686519414828) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 8781587004781436207116) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 102815948431499) (lf 10201464856) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750395921) (lf 13691125836) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574827) (lf 1099008062188847212) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1225023080250834952) (lf 1008913529116033048) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 954865381221548060) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 8265096218100487585864) (lf 1777753) (lf 1777753)) (node (lf 8523800691) (lf 130857453863016) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546503) (lf 917539) (lf 10671546503) (lf 10671546503)) (node (lf 125907840344261) (lf 86868935311390) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 950373883738456132) (lf 2089183) (lf 2089183)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 109960827043856) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871693) (lf 7600896326860307644468) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487591464) (lf 130851414065166) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218155) (lf 900803495874592792) (lf 15906218155) (lf 15906218155)) (node (lf 123709085556881) (lf 15033368672) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 7674728330355460833316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805715081) (lf 10939662364) (lf 10805715081) (lf 10805715081)) (node (lf 8120705065) (lf 927853678659469340) (lf 8120705065) (lf 8120705065)) (node (lf 14564270233) (lf 1044951121154342920) (lf 14564270233) (lf 14564270233)) (lf 17114833147)) (node (node (lf 972861642219094152) (lf 113254932676643) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893181639) (lf 102265856147496) (lf 13893181639) (lf 13893181639)) (node (lf 942183) (lf 90169080578056) (lf 942183) (lf 942183)) (lf 3326223))) (node (node (node (lf 79791760533807327459983364) (lf 3457357) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515783) (lf 79172890787856) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 98964100481076) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 747687708834709540) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 3391869) (lf 17043571204103) (lf 17043571204103)) (node (lf 1958079) (lf 11274616860) (lf 1958079) (lf 1958079)) (node (lf 102762089264516544363790356) (lf 918844280247222336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 8560226090190170095654) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074131) (lf 11544059948) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998078618) (lf 92369580261406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056415) (lf 1728672) (lf 2056415) (lf 2056415)) (lf 139105067245805)) (node (node (lf 10478164980977407000588) (lf 1008922877850550356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754491495030974873608) (lf 92367030321192) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p36173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13cc2c7509b8c7619aa84cc0771be9425e7a98024a12b14742015093830a080245ec8450bca234c45e509180ee0722816c61f04cd405e10090172059423e80b890aa0b3046c7bd50478b32411a458c1170471201e42a885b121a22cc40388b120b2083a801c4ef2005423682381af116a083c408c85f1021422e753833b1d0142262d484df0bad1fe647987f8a03f407c48550878b820e547af50858b82420e1ca9014a0a3414440347698ed21d9c301508189e61d9c37f507f8c3219aa83ec5bf0ed60e643d0507b89de16b4285507986723b5283bc4ef0a1541d61de8506a0e7134c2188474a0e3186435a506f89de141a836c8b3116141ae33f900ca0d305cc190506783d608023fbd0210fed41960f381af2036083a831c1af208141861c3839e815706fc1f1853c815302a400480aaa0bf201c486905d90aa0e7a82dc6bd0dd5416628a85c8a0af1b4436a8602a0ab061c815c4ed2055414e3ab8774a09f16dc8275051921a22a2816c5b72059413e2e488a9121a40b6403890b205940be2d2902e821b07c4086821ea09b22a4825c90d1215412609781fea06b062c81a502f871a40ba823c54d0b9141161ef8426a087240447f50418b720e240f6820ea07f240c44a8500a07b22ac7ad503b880a224e4499039920221c281bc7751f0a3d6a44ac8f3112940d62cf903389da15042808f931eb540762db8753203a1e3447f8901121d40c644989010fed40be2db8753203a23fc4808809121e40b610785210f1940ae280889511e61ffc10050298eea17247c2cf8511fd409e081813ca04b15c43ba480f9166203a811cf870401408648087fc91ef22c445988f6a03f243442a501d8ea61dd280dc2012033201c80bc90d0ff540560dc8f5e8d7716ec35d501383e20882128c03b04a140462d683bd0a11207e040881f11f21f12321c6430c8214f2036c2450c8601b2807c6270a0a1cd2806c6190d6d402e0a280ee84e718cc13940f98186163a07ac0f5001603e27f5c2490df63fac14050098c3218ec15086689fff0924804482d8c4e1cb22ecc67b200d09d602d823b105a09d42ec85dd049e3ffc803482d8476207c41088f911f6204c416824f0bb6401a033c0670a7940260b983451f5d401e05882b4a00b18cc36450038b4e142a139c23b050a09ca800c63908413ffe41f881290d3229c4344ffd9f9a204a7fdc0f71ff3117c238858e9fef0f842134ff5808a068a7f9c6770d453fc616e82c69fdf0f8c0124fed874213ec1dc4feb802a0ca27f4c38917213d461248f509fcf155c29e4fe58c3219a27f1c1731fc3013428281a89fbf186c334406d80da0a02344c04d0d113f7633f86b49fb707dc0fa80248fa323ec3e84fd9905e1edc54747af8f5e001a7ebc1f506fd3f5611e83168f671ecc0034fd38c4a1ad2467c8eb119d239e47388fb11890f5e1d3846f07ad3f461d0861309f60eea7e7c5570a153ea6235845b0b1d20f647c883c91d3162423c48d1874e0f5a38cc3a107761c64465c8671057234c47446a18cee08fc05784470d411ec61218fa88d431a8446587b110560ad23dfc7bf11a13f3647c881e9f97090c027862b04d53f2631a86689047232c35047b78f6e208a460c5e50f7e23027e3c6b31f8b1a04341858e9f871be43964fc190423efe47d882c8f9f20fc3e74fbd874e013c31583d29f771e7c3d54fb9874e013c31583d49f6f08f4139483f91f220aa23ec8fb107d11de23e857708ed3ed62af84268fab229c3ea4fb38fa63ec647588649f5f1be41934fad8486013c3158268902f23ac40b4fab8d1a03141634fa98c521be4193800d04d922ee3db88bb0bc91aee2d385550bad1ae635c85e90d752a3e11f805b04e92a263f08a87921a201a542c6f906861cc2541ca8515122a0c25c84a3151d2a167d48a83150e129c5424fa99f5234d42548d3a9f53130425a8d30978f0d7c1b08aa495170d8c5594a89898e12ec2578d4a95072a2454584ad150510a602b8428970f03142c74b838df2186c395466f8cde2e0c5e48651178d21d646f8874970b16ec2ad84e10bad19be3378b870c9e2e12337c6530caa2f4a336c66f0bce19b27d3c5bb09de155429e4fa58b76134421884989f4716f47b94ec1847a08ec11f8ec09f4302e416e80ee882b1054204853c9f3f1a1c36d4f9d8ede1db43014f9b9ed2089c7ccc1f1004910a63188276884710a429484228d130e9c282862707ad1a1e34486870b1d3e5e2af81de9f2b157c0f04f939156198648088928cbf19842ec865e9f2307c40634f8f8b3e13fc7c6c1ff1f17225447987fe9f1316640ff85c71f0f1ff47c2c90111553e0e216844a9f0310e424f4f7f84860914156488b8b7e14f43ca858e8f831f044454f7d833e077a7bdc5bd07be10c426784989ef31d947bbc2b907013dd62dd84d51ee70f7c24e4f7187be16ec26a84989edf1d943c34f6d860a0e021bec78d101e22cc48a41e383d60dba0ecc1e30a5a07621bdc37d0b1a0dea7b5c62f0cf61b2a7b4c1bd03de089a7b3c61b0ccd3d9635286ab0c053d8e26080d502753d8635386ad0c053d7e0f982209ebb1b8436f8f3c9eb716cc2a085930b913d665608ca31eaf0d5462b4f558b2a12fc2254f53816e02ec2c74f5182e60c926f0c23b04a137366f08033005a37326f0ce1d005237827a7c04501e13bae30786171dd5) (ReplayFast.packedGroup 6 0x217e2ac8f7c842316e41084271847a09c22e6c5b30b990c661208318862f090418b4279847a09e215ac23f05690ace11f82b2856f08fc15b43b787420eda1dcc3a107710ed61d083b487770e841dd424f8476093a12ac23b04a912162da84848a0313b428044fd89da13f2281c4ed0a05172e2d985ca8f1b16dc3c6420d8b720832109c5b904251e3e2db878e8f1716dc3c547938b6e1e4a245c5b5091512262da8488890716d424144878b6a121a129c23b04a5093611d824c909b217c4264573916615ca3f4c8b30fd1200e459880290ef22cc43b47b591d61ed23f8c8eb0fe11f2647587c890db23ec43647b391f61eca431c8fb10c51fbe47d87ee902b23ec40a48a391f6233202ec8df00b921fe46f887e9073237c41c47e791be1f9a291c8f30a4521f647988f08f7b24043de4853920221f241ac90110691f0e48687c2908f243442343dd90a60f72450c85311a9227e42988c8911f214c447486b90a621aa3eec8a70fb91f2e45387ca908b234c42247f391a61fca2f2c8f90bc91ebe47c87ae8faf23e43eb45e5916e179243cc8bf0bc921b645c85e48ae722942b947c3914215ca3dec8a30ae5148e44f8522885f21e421743dd90da0f7202ec7c300b9001e3de80068f731ee400347b58f6a001a86dc73b0eb207b486d51758c6209de11e82768b8b16cc2e2420f8b72083a8b9c54d0b8f16cc2e3417582ea0c9283ac5570b5a41d28b8c1b904411e462db8790a11316ec84451238abe448a809c5c1202541a612490689fd719047f54fd180723f422ecc23f0bb12a163148a849f5f09247d747b186861ec27c0c5bd1f0109b6121826c84d7090c13543cf874e0f3a1eac3a707a91bfe27986fe82f313d40bc42678486099a134c24304d1099612182648503091414045d78b76175a287c4ef0a1d142627785088a1b13bc286443b875610ea1e8c3a707a10f4e1d383d2893316f424c43eb87520faa163c247058d126e2de849a892f16f424b449d8b7a127224fc5bd093d1e862df87a0864f0924193432984920ca2192c24906490c8612483208647092419142258b82089210fc5c1043d08862e082208447170411151578ab6455a840c74321013eae1238faa9ed317047b4511b8976446a8b7c11b1f4945b602180a2844f1704113516b841a15bc2425169885a11228b3c43108f1459601e80a2a2c71e0423b51618c361cac8afc5f30cd145762de83df0a79456e0ee81e1032e0212086c5c1021945661d6869108ed40fe388903ea2af16ec2d484db0bad233e2d2914c90cb233c43251558b4a419a8a9c0c908e945063889140a2a3241c440c8b3110140fe27685a5207d453e44c8906a07340e443e514d83ce08028a5c61f0cd545263a985a50ee940fe3ba818b207d451e44983faa08f16cc82350b98aa6169485c514589b6450e21184210c3618e433451418b4a43f289fc1b91ebd17262d985c8a27b1d5c814513b8456077289cc431226f16a42688472a02b16ec115901491ff240447f8774a26b23bc3a751338b7206bc10751318b3e061c833502d848640b2897c17b20ed44b60bd81dca2571d8c3b08602a253134c23951278af616343c3487391e621ca27fc4ed030e419c7c584fea24b22d4833880590be2012891c1b9045202740ed490b921a16dc485878ca243066c7cb504f8b321d640f5838f209e447e28a851306f9447606a8e14a21b01e488651178b82445a88dc65500f20ebc202509f8ab2427a88cc5c10af6445e1cd82209ee717047b9511581d200927b9c1291ee5141e27684fe8787141c83a83c30d6d444e2c1853ca223408442b510f8ca2235c375510da1ce04f443988f30fc9442e2cf90e0a2130f6c201510791061f82868c5a321a144161178b84a057167c815510384860d2a880c3af07f543fe0c58200a1eb0d2c87a834ca1fb062c81547bb800e229c3dd508d8b32079c2dc908ca13f1c9c84f50cb8da21b54865450b89de16bc28550fb83ee43e621a858ea1ef292406a8c1a8ffb22ac48087fd040543d60258268a1e714e40ed50f1a0421f8a6f5c11b1ee1226645988988fd7217c3f54de59c0637941448dea9107243444150ef807a03ba841c5bb0456420a876c5710ac60802875c4ed0a8a062c386859f0a0141d62779074a1d30354254813aa02313bc80850e78caa153c03c83db095e100a46ec8df11b9439660b8c2506be2f627e7c4ef0b5e1c9c7e750e382f60794100509f89de16bc84f50e1830e080286fc4ef213d43768218856a1b70e3c1bec5b706f942e62768187217143660d081990049435e3849028a1ab193c201509383d6424a869c5af0f0d434606a81fea19f10c42c750cd8b1611ea865c7230e3a180a864c19b0049431e0c5859f0e1a40aa862c8031166241a861c75721831c243ba5095a12a1d3a1bec37d041d42fe3368ea0a17b15640ee50bb89da42e63838500a16f10c427550b58b4a154c3839054a03f407c1cf50b382f60802858c55920f5408e2d99023214142be48087fd040142b604e8f94a1571984477408581220214012501d8e764072814c5b30a96165c81448499202212244ec90d113a148a854c7430e8a180a285c5590a15217642f885ca14f244c444c8df11113d567aa90a58ade080a851c0d51c2d42862a585990b913d7e2e083991ebd427e0cf850a8b8b152426185c4a13b)) (q (ReplayFast.packedGroup 6 0x45424c52ed8c4e1092975ce991cca0ccc74052e983de06f411052e78e2222e28c9c59323254b9693583b6a2ef07bc8bb52e38d6211ea003c0d1000d4b8632d80810f96231a96fc03d01e14b762168486a5b707cc7bc50a5a14a113a863c545218d4b6615c837aa5af1d941bf52d58d8e1e42969c1f50649462e0df918a9f1312e421683db1f114b46675871118ad4b3e2a2854f15b94b3608b8224a597138404f855b084d4b260f39132a58b1a5c96252c781aa168c10152c58eae1dda961c5f90d6d15ce2b98906a5831a743bb41c182de070295fc04b257b18a413652bb809a234295cc6390c6e14f295bc5930a01463e2cd844f231e1402956d2ad1d4d40f681e85c6a56b1894175826ca5670ebc28352b1835e2ea2957c0b105654ab674c83351d010b061608602a557315c3838c58a55307ac2d28202a54f13242e5514d8b324532946c599251a22da944d289083d4a960f58202a07b242c454484b9006212a0d5d0212079069e0d5800d034d4a8e25f80d511914a860948f7aa53f167c9468f5aa53b1c1c3ba5049a0862022818c1af03ce151c0c3859f20621404448889b150e2014824820ca5371f0c3fd51918a864642003c0d501960edc4358006a533011c0775297817e009245dc08f004910be45d842ea52b10c4094849ea52717944304fd38d0a3f4a948d1551f0e411a947c1870b3e411c946c8ab204245328ecd1d909114a2e3fc81c8a513010c46852878756163a942c07902794a0e2c985c6a50314ec113527f808e09b293ec08f0132009293dc6630cca180a43cc87910d20eda93cc665077e107a93bc76b06fd481e0819207090d49d62b7844ea4e7040c10652719f620eda937c697162549b631d8009050149ae435881ca4d31b4c3678602a4cf188c1e9478b8c9e153c39d85b7085a0f6c3638483110e222492489130ad21e2a932c1e7041d3e0e2cd8f83231e13f2480c901089d498e27e90aba1561d3a930c3af1c25470e4438911238549264398523080606b4924525f83e2047410f525d8e22062c73d525b8ff62a1c441920fa41e083292cc3e7024e3e928dbc20d075a46dc4044f678c363d9c92bc5f30e59495603891a0909b0dbc4268908a4a74534928cf870b9141b683685c8a49f02d4077524d8ed61e82925c537084d492603881e0a48f135c922c3df092d490e2d6907b0a121c041d690a0a48315b4227523f90fa21cc850523d885a1f0a91dc52b0a76076a91cc53b03b948de2c58478a46b189c1ea523382060842918c3db20c948be08a8024a327464c280522d87aa188c23c522b844e48a608e8123004923ee1ed88faa44f47ac3c348238bca208a33ac6750f85425603c86552129489613d806ea4471a4437652218136076290fc5c10a6e14bc3d082190b1d4876294853903bd486e07d905b093d4686439887d23414866218849ea42f18ac468521586922e0c1a852138a760782908c1b903c1483e28f8484a41b1294832520b878e0142904c6d9092d481e2b7820ca40b0f7c273520388420eb428352018cfe1ada8ffd02103fd47f629b849ea3f70eb422551f99112244c3c8503b875e166c81d8506a3ef1b643d551f580920f4a8f9c483214e1e2a8f8c0b501e547be1ed810323de46ba818d0310a0147be4398402a3db1544380850f075a1d2c20251eb8b1211ea8f4c5d50471479e02180a4a3cb032423d51e381f6089a8f0c44f23bf21fc40051dd80be02928e9c73b23a523ee08188faa3b700540d151d9911220328ebd12b0b1d475623480f2a3a71b1c3c551d1808600f423b51cf88e601241ea51cda09621ba8e5c1e503fd472602280eea38f10cc30151c59eca10cc23951c3890647062b6878aa37f0b0c1c051bd9ea603ca8ddc73b0f1546e61bc858ea36f198427e51b583e6089a8d9c61b1ece46c62f9872aa35f202c44388faa35b13ec3a751ab8eb244be39d878c8d0f1c0489744958d0e125421d51a987be12628d3c75f0f55469621a8474a347010c1e851a18e0e467e3279094a33b0e6c113519b8c421ad28ccc4330b1d458e08d849aa17341d41de91629f1b16940c38f8d2171465e0d781e704193e4e7c984fca32b16642e481e711522a1c1065019a0320832826d04d0b91464e33088ab0b9146461d785070892463e43f8896a31b22ac2e351478b360ebc8a385068dcb120c37287c18f82238281cc3fb2072112286ac3db21a9462e0de8024a3131d4c3c651878b16127a8c2c9030ee9460e393850ea303189c1e947358862125a397c7350bd61cba8bfc42d090945f62b78484a2f703ec10651798c1637828bbc1bd02f145ce1c38226a2d71eec43c515b8c3a0f4a88dc5a520a540c681881c8a14342843a7510d8f5e1fb287ec04f0c5609b2850c51d07f541962168482a0ab16648b95037a0de41dc0d083d2a06711242b68776a00f01341e94ff1886212627cdc69108f13e3e22b858e9f131b1c2414f7d82f641ea545c03f00861422486c0650a792406441887a91f716d48b548f98ab2456a1e1c4ef078523ce257910c91e3167c87e48eb8b2e40da46fc5b920c923562cf9054900f16cc40347198c261c62469c5c11f3523362768f8e919316cc7c448bf8a86446a45cc59320651a8616786a084a3185c12848b78b664282055c5c1015522ce1238ff0914f08f480348a586be2a2a214c28f0851) (q (ReplayFast.packedGroup 6 0x6ec037522587c64892879c52921e54f8604e93eb27c14ce61c49338a86b109c21094338c3a2342a18c55f03b92566276859b0f79255e4ab8959004950be4a8894d004950b63e086eaa857067c910503b8972193c81d542986a20d2437c8328a84f04847c0542592d225ac01254238b72296c5318a6914da4b143ab81ed085a15caa10c38914b5507e0dd808d03b5507605081d8a8370e549775419823646a626b91a8a82f1cec3ac86c723e550563a18324a827156c26a85d6a8231a5c34e8b8ca81f0894111852d0af6175aa06c38b1671502e2d08707075e414c8a784fca8131364a0294078a52175aa02c11b0db21272a01c4d90bae14a429684990b16087a959c59b25654ce61c58bac94974ce452554018b424b1281dc5432075451e2a1914691d71c4447553d38d0a4f4a9d4c2452751352e6988d4a9a6712c469953698c363f227eac3311fa90f7619e936887470e8c1ee502f83ce40ba46ac62711a94ffe31a8fe4a657010499552cf8aa64b3a128c23b04a14f3e2aa93cea57f0d1c95f53fd8eb20e2c8975081863a420281fc545207d4a7e0c5929ea7f7417c10852f9893a126c1f392f8a7f3171426193f7915e4f2e46e86ec9fcf13bc7f3451b950e16e43ab904103da146c3e144958b1e030424a5141a7960d4281fd1410ae240fa9fac1f30b821d942d8858ea7e707cc10f53f1845206e40f0810d01094fbe2169360a7db3d1419d8ed8a7d717d42f68668a26f0e9c1d59136a7d315542d3906e9d930eac1d484d902361262701c3a7075217d42f6855b09c2107c210809f0cd137967018de5051e0a5476453d989ba4f629f3c3a70bfe17b42ac850920de067c39653e5a29e1dca9f1c1cd0a793c0e15282689dd3250c327893a9c07380c78182871dd14f861d383a90abe10929a3d3471e154f7e1c7878d27bb148410753db8eca163a919c38f24654f661d383a9013a157c21047fd8b261ff494153d7854e43d29eac2a72779415682a8f8721254f4e16f86b6916702e445953d1822210e424c53cf8b4e142246ac50507a91de62a388d48ee71dcc2b18778a79b0d4431093cb86921be439543d78092188c1eb533f8b7a16ec99f53c986820dfa9e3c249048e0e0a9e2c68f0c0510a611e8428a78735746c682871b214f067fe82529c1f011c70753bf82b208d29dec61f2777011c13453b9a72220ba3f8c7f1105d4ede30f82a9008209a29cfc2a3273d4ed61788382a767206c3e5807ca76302043e5881aa75f17c435b53ad8c763f929d5c41b014d4ea62fa827f00494e9e31d8280a74b07ac85a53a39736329c9d0c38f19051a8630786a0a73f18ec0318280a73b19dc15a4f6b89023daa9cdc03f014d4e66097805500f94e5e7fe9382a72b0e341c58b98a72716fc2dd87a6a7231edc7db538f80ae4df218bc36d062d4e362dd85c102be08d29c5c05704ed4e262df85bb0f554e1e33d82b4a70b04b4078538380b64df29c0c05b04e14dfe7e68270a6fb18cc13b537b8d52180a9bcc0b502554dde02d9174a6eb079c2cc81fea507150494153738ffa172a9b8c5bb0b8208d29b7c65b26db227c414536b80be04aa9b4c3391db94d9e1a5850506914d9643587cca6c715741179088a6c30f6c2558484a6371be41924141807a050498d4d4ba6c234d42558d4a9a6312f46984d33894e12b46994d318962130c6985361894a12dc69d51d78b62475a9afc4190c3a010c1ea535d82e202f4012535b8a921732828c5110a3e171c828820ea6b3153c327923e9fab1bcc7ea4ec78086187420c83d29bd31a1431282e30d6d378e6f48ec70516378a6f4c285052237a29abc8dd115d4d562d785b111a14d4e1f68666803b003c00e80eea6a32d6c3288b02a69f2c243278b02a69b376474682871d094d2e0e882aca6933b3c78282cb1c514d1e76a82cb1c5d4d161a8817306514cd69a293351c4a0b3470d5335859e4cd29a2ce331db20b2c7875343859e3cda9a0c14502ba1262615c00b00360692588c999133a42a2525ca4b16220354615533f88d2139a707c62504d127f601b803b0066383a4f8c9f113fa27cc25e89ec93fb130c25b89f893e328144f884ad13f943de87b8b0e9e473c8c1b68f0ca67b1fac45a533b81aa04fa99ccb25266f036c0698a60a66b0b447654a4181a62902999cf5323914cc60f588f0a31b40848c6532f81160092996c20321e204ea995c2a504c94ca600d81a8a64f3d4c7cc80ee84cf18941335325808a06a22b2c00f002242a2103c5a301b608120fec1fd0aca081a991c6370e8d4c862ca85c6a63f165425e85c6a63b012498dc0b501e13d564558853204216647aa53198096013c284531791ba1ba298ac5970b8d4c4e124824706f6262a988c80d1112202c2dc810307b6148c2b38484a3ff202406a85a323fd4c3e1ed8103235d120e2b68482a61b455c625530b922622247c453058aaa169c98186f91ea24c12984c6210e594c1e2aa85a7260341bc9809076a60b1cb43138508a60741dc8378173260301340d152ff8af215ec1c052fd8c9e3a8297dcf6925f6089c469858b07ce126297dc539037e126497cc43900494bde24e849b0a72162c11350118aae404297ad26b04a54bce2f886669f330114024850881274ba41128223037e3e62043c093010e009295ac04725694bc62c48472a5df07cc111411587ce) (ReplayFast.packedGroup 6 0x300247ac35718b20d5c47a8eab2aa6311c3ab8c5328ee40a2aa9d52706c22aac62985590a96165c50d88a911562a1c810954d163d54ae0bd928c9d5723d41ab952b2a4e3134aa9872f28ee3aac3cf9407188e07b41b08c4f15564d8caa78a54aaa71aec26f84d1188e07b452a954f189d55463ab90dd0ee9501e2d484d1280e1cd2aa7c10327f555360f3820f0402552e0d6912ca1f33f6c87c48f591ea0e5c74d554989a2175aa75c4e10d754c362ae85d691eb1eb43b583570b7e54ac47a8701189a51dc8ab85a909de1aec2aa93e920f6312c25084d1075a11540bd8c550a9e193c627858f07b607941fd8b1f10e2169485750c187924fa247ac38706ae54ac860854f189a16a462a864f06c22aac2ae93630bae295425084d1189e0f6c08187c10d7a493429d873703c21d3c03894eb11e943061ab952b261a3132570c43315bf0b143474adb8ada15848604a1b8b2e17223e0c6eb0f82122250bca17096a131c56d4a17942e12b450d4a1d95be2b842578a1caa8f0d5c629554586ae311aaa1c389192520b6284882d20ed54aea95953f86ae2c7aa71c853208640cca718772aa570d5ca9c952b0f5a079c2d086bb0aaa1284a9f870120064fa40bd83ad04022004402887f121240cc34b8c54a0671684819553f8d76079c2d0953f18aa295434b80d50ee655068628202aa7f138462a8c4b2a7b1a5c32795030ee554ee2e187a6a4b7040c216925b040554e61ab8c58aa6f170c3d65521897254828f0c0d523c24b1aa9ac187155554aea97952b0e0e54c63978ea6aa5754aca98553385724bfaa98cc590a8a2cdc0f388f0aa5f0d5c628552d86ae0d84555552b8e1a4aaaa94c361158545fe252917eaa4f0e2462352c58d2e193c96255258fd6238aa91c6510c9e2fd2a90c59b075e193c44b551f8d7a0e5c3d0551d8a8a166c27e551b8ed60e5c92682f507013f9e0dd8fe6aa331a342c755178a3e083aa8ac35f17d5544e170922eaa230b248de52ed8abe028412b921d22820d4490a92ecaa1f188c1e748978a9e225a960c5a125815436392871f0c05542e38086911edd4a261ef84d50ab64a2420f862729e21e1a931c54524c50e3e39d81ed071e1d64897890f1222212443e874f06620dba3e9c7b70fa5428634d8e16912f13f444b866110ea23bc850468d8ed651941c0843b8d1a10ea7b8c1ed0712414c47e8a870a3610ac7b88210a8af0e24a2b54fd8dda53f446c52c5aa064b12a84c3db2071541e35e924caa0b23643764451a9c61142a81c4b9279554062aa9002a9ff156c1ef84d508413fbe1d48feea9fb410c3b954fb897604faa7cc35b189153de3b283811ef20b1435b5435a86a012421054f58fc204eaa79c5551f3252b2944c4d507be156c9449044a9e3188c30c841ea9df191c03890448f8f1f443e354ed8c9e1bb2a75c7e7027953a63239044a8fb0f7ca3e54e78982035ca72c69b089d2a26544813a8f7b145c3de4f7181f63dc2a71c3ad0e024fa2a70c4d90d75537e35c8ea2a1b7317486d8c74a9bb186433354db8852015c40f54d987123232a6bc7250e3e415aa6ac72320ed534e26b8fa2a9a317bc300872ca4af179c92b484d909a414a321c6430501527e2f3949ea99f17d42ff8747288153362f785f70ccd532e2f685f50ccd532695c8666a98f10e42c754c58bde17dc33454c3854a524a90bc04f242d53062f485f10cd152fe025826aa97b18849e954bb8d361bb21b9c41b0cd9090611f824106e552160259484a973095c1a85345a68a0d2aa5bc173064d52d62f785fd0d6d52ce37a872d0bce1d1aa58c6fb0e8d52be8ad8f6727d152b62aa900323024f3aa55c41315160f4a7f3c3e31fcd4b0e2f592c288a71a14163444d889a158422954a9a09644ba9e5d3cb1209456e208915aa94f05cc1bf54a58a8a42eaa51c619293e3f92a50c6230d061acaa4fc5f10d6552761f1808f0849526e2f485f90e5952660818484a9135224984549780be028aa4ac5e90bf21caaa49c62905ca4eeaa48ce67038e376aa47c62700922342a46d4892901149e293858ea8d71be4a35548b8c42188c28754898bd617e43594d3f8a8a153c69f548787c6109a990c4a526415216312826ca45f02e40794111822248ba15fc2bf0701520e314826aa9031884395547f87ce127aa3ed427093a51ee0938024a8f33e1482954778e0e1c246285475894a3462a39c9c1138a0092902c425240a108aa38c62325754f461ef93d0a8df0a7ca36c063014d3e4e25b83af1f26171aa35c6290e5951a636c87a10b12519e24d849f07be13aaa32c5bf0ed62e1c1c0546384860d22a30c6470845517e3c383c38aae0f0aa2ec72504b60d42a2dca8b03b551663279248a72b0e2464a4bb3a72a4ce45d954578b424b1486ed0dd073d41162ad84d52089515674d85d51e41514e9208776a8935124751545191ae236482588530f1a49062b19240a89f49ec45dc55b09aa0f7c20f8427008622eaa26c70928971a5c3b954498baa3cdaa23ca87209608442b8912ea88b0e249fd4d238982035c34d845311c31bb444088e098e71cec6534c6d98e61c243838c6c98e731cc3868d22a8873c94787836d1e3551061d484f10a794d4634d86e8a69f4d4432a934ea87f3f9430c93aea87b0bec17b87a0a8770c6c0bcc1b702f150e6292853303b948e62959238a86f)))) (q (q (ReplayFast.packedGroup 6 0x408424290a18ac2080a824cb37184e29b40698ce719861ae407a90a09ee302540cd81d89953137c35d4c0d8bca2392544c5a315112b7e0288ce0900f201c1cf4a8981b6080a541c0e502cd269e544821091eb1e243d348938b3a1c1c8294875872e54ca028c7ad10ea014456f855d11262c94383859d20a623f44838a8711324104aa594a4912721d40288adf0aba23d444989a70b52175c2688a8303da0e24596954f144d269e43a89a711ea2b7c43a8c0d165d2a0e02888751649224e44989a78d762cba449c4e126c602444d385a1197521d602885a503ce2b7c2ae88f510ea455c2d493630bae12842688a830e0e32a47b885450e0e079c815817b14b63214644864f07b6040c44981ad03b249548d74ca994d2323cab08cca950715742d485d709a24d8c2d281e7150641240cf907b0e0232a2824ca65191651146634ca98aba16a42eb84d109424d8c8ab85a519523dc61c4905311fa241c54388032a9932a652d8c8b190a32249e7854f0c9e0f6c08183ad2abe4d6429091ae950733545348c8f1996067c83d838902061c0482448758b4a079c56f8a8309da1514383902b02f621d465492092ab6508c52d8f712816297a654c5450e0e079c815817b195250749624875a4424b1443a9457261f0d7c5ef52c586be2fb2904d563190d468642e839e995315146588c8f281632fa541c1e715be23d4541956519763354aad8a64981b15742d3819f29c52a0e2d289a70d76322c65d945719a9269e2708091191632ec66a92c5195902462ae85a7033e52b454581d880a32b7c02880910aba269c8ab85a926c6175c3d284a109a21dac5968b331652289c327889307b6040c29d951f0f81269e028809109ee1c1c4d38b2b1666233e34b8ea281230144383854509ee2b7c2ae88f52712079c815817b0122455c2d493630bae128426887a50ed635fc65481dd03b206b40db81bb00e20d7c4678a83181932a66bf938903ba07640db81bb06be303412b8095228217b42f790f9004930363368bed25fa2f8a541c0950dc9233e3838545119e1a643b988fd12062a1c8d0820d14be040c65548cf8a8a292460c8c1d23424c3a372c9c1138a43e4a39409191ea2b7c02881e70f4a13dc38389a70aba1514815817b0ed61b942eb80911d463a7c0ee81d90a720d7c4678ca91505233e2bb9208812313dc38389a72442076404e80910cda0f447518e9f1d423a742208c0c90eb0d7c5f246e589ee1c1c4d3855d0a8a40ac0bd938903ba07640db81bb10ea1b9475185cf06be233c654c0a117ca1a5c5f648cf83b250e427288cf0d2e32a45f2864f04ae485475048cf97da27044e280951fb6531c01246e581ea523499b88cf0dca385aa46ca491846556c60d487589ee1384910809102ae0f4443a49a7a91a3a9a467c69d01b6385a43ac66d1d463a847088e9d088e3032372c699197d01460288b2f00a22b7c2ae86e522ae16a49b185d7094213443d2876b19aa32b45328cc70a9e193c1ed81030f820e5c35e87a10a7648e40f0817b00e2233c884845590ea2002028c8f515be4e2427786bb0b4e067cab387a527ce4f3c3b584550b1e07d40fb86bb033e4f3c23183cb0aba169c26d84d109be0824a8281dd03760144a39812b134e53344d7864f0206391aa82c6bb033e4f3c23184df0b4e157448e805103760772372d5670f4a079c56f855d19763354aad8a650dca175c74f85770972129caab8cac8dcb2b7c65d81e719aa556c53286970b4a15742dc84a109c213646568cc70a9e193c21683db2a061b943bb86bd072e15a4926873728b2236ca82556795be23d4ab2c19f0d76169c2ae94e3a79e41dc31394ab03b14b3e1cb92d8a46707b49194eb78f121e9256fd4e30f4a2b7c1b08a9284ab185c12a4adf86c23adc56f8abb156246ce383838921ba446a75bc36115be455c8d992cf15762afc5098ab50e0e131c3278eb6a59f16948ab92cf0942134455d8abf14262ad455c87070c9e0f6c081955f0f82541e1cb87372a0d50260698202a3672b7c8ab84df28122aec55f8ab515721c1c32784ad1d6f3adc8d98eb2a81316a4a044adf86c22a4c35d84d109be455c0f385a515be284c55c8ab1288b040ca22556387125542ab0c10307124126829904904212b7e26884df09421dac55f8939126a284c55a8ab90a9e193c08183db0f820e5c35e924d0e6e557c38093e9218211542308adf2151557e3a788ed11de220c82184850ada1dd2028c1f71fb643641e58a8b00a1557634c8772a9c70d84a7155599f3203c2a8ec3c515163e64028d31900a1538e54981e729c65474aac90b519755566a8e8ab6a0bf417c107551d86c2079caac951d1426556e34b85a501aa130410194539002201443f890928a55476aac869706c2538c2d281e715761c1c3b9890710062264101951d075e110c55a84e11d3d55661b08abeaa0b54142708b851d3e15dc25395579bd6331aa82d50509b23a7c25c8cacaa0b541425c84a71a6d5416a768caca463128c91854e3a9c60d8455b54e38d76169caaa83612a0a504c2508abf0d2e538c3f18ab91426040c7b155058d7612841b08ab52a0a2afaaaac30d178d541634b864f29c65412aa9c59d294923d647a87a4912716741ed854f03ba07840bd8071294a224c2014eab8a5e163a69ac3bd084530367558d350caa3032755c6510c9e) (ReplayFast.packedGroup 6 0x3acc88484d3193543cea11878b26c6115464f94230122153ca8d81e70b321724455902121660762855c64f27f12a0e2cc925126e9027e855850081232a0c3c5956309ba508c048809e95071e2ca11936308aa327ca8d81e72846558c04e878b09ba152c2cc85c9115222ac5439021150605ec9ba80c902ce03ec10681ad21592a0e04e855f2abe13749ec9221283e076c87981ad084e108410694c5078203ec54180249a1712c4680409f8abe02740ec90ad0a7206dc21083c103510246a11878b08aa02442ac9563013a4f6426e9075077a450c4d0809e8f17508c22a80910b7255ccabb92530a9e1e2c6868d0b0b5615743d185d709da345468784a109b21cec68483db0d8e51648e1478ba84652342ae925301221e8c2d585d70942136422a95750f16329aabac4551941451e0bd9146a4a7115404892530b5655d284bc5330376425aabbc455193255dc04884552846523435d84d90d7612843d18559194e32843c5c78b193555de04884550b5e494cabacb85192d55ce2e1948ca3f31b1c8fc9064aae34ae4334525388aa327ca11845524a6027464b525388aa3264a1181d902f616542a5845524a62c9aa3ac4bd28e9484e2959212a91b5234a8d51bf9fb646fc012548d88aa523464f555f836e06540ed548da84611542a585990b9222ac8108ca1291a115464c8be1097a11542a585c9115e237432894bb2abd5236a469220aadf1b1c5a3556d830e1402ab5c0c903f955a635e90a90f41559e36a87a0a84711541869422aac7115464b51c59ea603da04fc5b109ba027c83a83bd0e3a108c33191c524f5558683b850f0aae3ef267fc4c3097a33faaaac4ab1a313dfea668f7eaa97188c468551b88aa2c9aa8bc2cd1d21508e4528be0a45b00b43088252a41b012c0d451a19f9a09da857c611049d1156186845491ab013446a506d89861732603c5290931300e450882888ab11541f6835f0cda4bf45f64c01a34222d2489c509230241da42dc3db26b622a4441920c8ac741b442d44558122555422a855d0f4616ac5c28913013630040f3922103c205ec0d68cb70e760e34107837d1012158c8574c0188aa02442d58b851651244e22a80910b5655542ae85d709b212845c287a326c648b40f3835f1816300c6008c070e760e34363879112262454444880f2a2e4192916c35f1605406e0ca922c88ab0c34a8a84550f5525461c68b3888ab5554aa58951013a11524a8d5552036552ca9f9423215a25344a88f710a7606ec7ed951aaaaf157c0ce951ca40742cc83b501baaaa552c9018c8d03da02740488b312a8e42b40ec909f035a05ec66990410b3e406a901d54b24061eaa22ac4552519480eaaa80912406555c1ab95610b322c7aab0c38903da201aaabd09f215a06b48208a87115222dc7ad8b2ea4070d5c04895550a96157c04e8c47213e555c64384dd2ac222ac3308c8b0b2642b40ec853902f6480aab0c8b71eb62cfaaabd5550abe0274aab817b251a2c92aabc54b0b2a17244548a8701221d7c910923b03b606b4aab820f03ce2c92aabc54b0b2a172445788dd070e1e846478bdf0d7a12f48ef5395871a4e52625c3571895552eaaa954b244205ec594928d195d552e1af8be2aa7b2e1455a55098e4e5402a81c7012a01538e0c4916aa9bf0d8455e54afaa161b9a9f2c0fb1ef5477e32886eaa1a70924123837aa1771c9c869500385fa1e82048c0510122329222ac17b03b1024604891df26c61eb2048c051193201448ef80910e0e11548019521194111562d0809d19421a5c0ec85450e0e1152801c051192d11560bd93e5217502460488051193902460288c9900a211543d694e30d76128427084d929be024464b8ca10d2e193c801819d295e540a801c55520063d9ca8140918d76138404855039d7a522475c54e38d76128427084d929be2b54a9e8acaa9bf16842aa87010e12400c9f483ad29c6067c6338c6f29be31aaa71c5a115aa2b2c56794df8d2e153c327842d2a11531e311862120dd52360bd914ca3bf1154a715039808a069222ac051194a0144aa594c708aa079c85a90890aaa327222ad4c703ce42d40288c9d2aae531c2d281e72a96014435d87a50942138426c8455291a477c64b8c990c9e154ca7c8c9b0b4e155421683db20720eb49f48509068a4b3a8efcc1723be3262a46c69719311156aa586bb09b2138425083632aae531c2a9805129be1154ab0864f19361a5c35d84a10b4a10b41ed950320720eb49f487012919558635d84e1061e2fd222ac55319fe33cc684864f07b6115488d8907100621dc8aa81c70805537e60b869929bd557e1858c16aaaf014465044558aaa1c043a5900327d205ec1d6915508aa0feaaa6c6230d69552ea9b8051193d477e06d869d2a962a248ef9240aa97169434e8a892a3f43143bb5505912213f27f8c4d31fe1538e0288ab2a98f014459351fb885a47eaa52c64f0caa2ff2a46d11b1905515e2f886b49a6f34dc26184ab1a9d34de6a084b11a6d51161df90a90a7950ee2fe86b480d31c1c89e406780d2019aa1cc55f09ba109aa11c35f15fd44461cf91110405502e0168252a4ab407c9fe522d83ea50ea904c35f17e14126916847480a31eb4028835f2a522fc41848ce7166e079c2ae8c27061a29b4069904922ae16a465a85d7098e1344667810307b604ec3f087e31106)) (q (ReplayFast.packedGroup 6 0x58ee148828b1d8558e677a82851da958de198833b1d9d40b6153902ca847023404b82bf804a3f6c15f50ff8b3e43fa9f9c4b528453d26114913e9dc700b49c58ffd1bc13b7e7a48ee30c1e3b7a7a4c6170c223d22852c1b904564fca440c5a501aa567c48388031102429261fc69d0d2e30fab1ac1bb244955262d49548aaeb1694aba5291830a4a42b19c75703c558c60f996308ac7158c1cf5199a332180ab18c3951ef14b6e1cd92daac5f04a4b16c4d12b05125624a87a0abb708ac2ae95c32bb60882b15c4f30a7921363ab884cac535714454504d8a9641349fe5627837602347ca511fa23e4f7c4545281a5021e82b12c38d27ba4172b11c5330a4a077a489ca8b122552b62d38a8b2959588607380ed004922c611088b1044d21e61d088789fb33f64453548ba916143c83b846f0aae47d29e2c4f109e6160c2c293c4ac3f399419e8ea68e37184c38d561d88820fcc1db48cb85921ada38dc4fb1fda232c38d561b89f63fb44658716899b1b7c24084ccac333a6c1b68e90ac2f17c433556158c3e18ee31d8668ac2718ec035c06d050201ac29e561182ba0c429cbd39704a5583e24f84e4ac1b03bc05b821eac17004c00580a69e3b3c747348edd066e3b3a78ecf1d1ce20cd473d4f1d867e0ccc78e5609ac1200dc01d8e72ac1339a401c8ed28deb1bd437d834eac0f05b40c756058c2a0cfc01b8252ac0702c42ec81090fba20c2b00c60b04a557fe1428252800b09dc00282b4a63b4c740a08420abfb0e6c36c812925ed237e1c688deabf7157c7f78025011a1082afcc14b2bef07bc10f50f391062a1c0f390f28917136424555f5813a157c2d683bd20221374aab8421032e3fbc07291a49fe70b347f955f382da0632902d20509d557c61a28f50abdf00ec40a886304a21a6c1db55ed886e127a8fcc4a723f157ae0b881f8abd3380c4de55e78d8e5712af2c7810dfd4dd63889330a033079c80c9374abc7408445585caabc308b45c253b9a1d24cf699e813a891f1dac86784310a6211e4247924c907b3f3441e938b0633177c18c5365a6ca0eda159d3b90565577e7c39154abbb152c32785c511ef23dc3a755db83c2077402f803f26b95766020861f04d5575e27a84ef0351516e2ac819d28b5463637c83228b43168406a918d255152fe1a394beabab0154014812f0101574e303863107f21b8c32d55d18c1210a4ae7c3b72b9b218c41055cb896656caa8cd0eb0316226c40281fc9edb0e640f9876b0b7e5462201c1f30ed63db483e41c58aa2147c0e28402a1bf156486f551d8aae5472345c68b058d572678e832d1db9360e6c08d830b1d34ee2598d3a92171d4c1c681e720be0e7c290890aab8f152c2e655c59106412c24355038b3a56e2735c5a52042410c8aa8e6b20a547063fd88fd22aa446c735c17b2a05387605680e09c1727f47358e0b00723872735c031006a39aa883d52d1eb13b864418a871dc143a62ca84bf0b95429e88390e8a08b05c40d1451d81424112243c489090e14748e0479387160e7a245c119280608b42bb857b093214e410f42138426084428f85210ade15c424590a70f25083608181e7041a20343f390e8ab8706e41158224ab830fdc1db55bf825a563468184c71a4956f60c58e0cab77079c82f53f183de4fc2851c0f5214556e60c388deab6f07b41c48210ab6b049c6ff511f83da1d6488f85cca847220c5439422ab67165c2e555b18b2e55da912c08f24492ece9ca8bb2a80708b4a0152b78a824adaabdc5412af534fe2a58d3ea943116ca5052b38a864aca924c54f2491490e2a79242ab5f12d4375521b8266486a993c4ef264d42562a79094a62312bc988523f8a9e48fa47dc4af11f534ee26484c51a755536aa68474ab5b10cc34754798b2e51e450d47338df21cca9efc1ed20962a1c3ac93deab570e3466d55a9875a1a44ac755a78db25692903c1030966569c2e5838711521e8454388830d7a481a9adc4c526b5569e25985cb22fa22a2ad2c397249923fe2b888ff10ad242e4858854a7bb2a1c825878f0f2215c49ee55a38e025572ad0c3ab074e11eaacfc7530eed567627a84f30649566e36c9586981b303438a55998586031aacbcf7b0602470a6ffc43128fd342e6858dff1a09342e2618d0aa2fb220c54381030426084428f917ca9f353e455953d189ae4f42a89c0472a2556562cb90c2ab2710d4063528789e24a1aac8c4c326b15636ac68a7509923412ac7c47b08ee10c4274558d898a130c53e558b89e61cc2a31c24928c556260468f96ab0f046cac2c4d32b0710c424d55818d621e1aabfc36115613e163ab859714363e143bb5477a8ee33643868c58aafb1fcc433557b8b2613f2abcc4f509e60ca2755c4311d56127aabbc7572aeb1a643bb5573899212cc665543784f650daab1c103193555560508f96aa3701c40ef50cf8b7a433a907c883150e15c42b6920ea8f70f2c284541f824251ea903d41f240d523643188c4a8b31b6466352078966481aa11c1032845467e03b919ea847481ca0fc51f09113e6e0648f9aa7b31a6437652538e0e1d3a928c6d9238710c42679244a13b180c7ce909ca1e710b4770c103241d37fe26195548f1737fc77082871dfd0246a11878b26c6115464f942321e6026c038878b0122153c1f684552a3619b4a5285990b9222b44398ca10986) (q (ReplayFast.packedGroup 6 0x1ce179838080bb3284599807319ba166402e89c1138a158425085cb115640842478a6904523d24647906702f60764350c1b904520434afc8084891f2ccc0398cdd0b32158425085cb1156408402e81b9025a123c64781eb20ce080c0bd80d301aa308c65f86a10ebe1b4c0ef85b10d622ccc66e85992042080c06486610abe1564ac786e519a91b4e3508ce5166601cc66e8599091e323c2b084a10b9622ac81081eb0406035465f85b101a6308c358875f0192419c0bd812d00ba06e43c3835f06ae2fb462a9555012a427c39283d52b1d1a8603987ac891f01740dc8399236a03ec0f9812d166601cc66e85990ac212842e588b50fd6270c09e80c901a603540388c23197e1eb43b586b10b620dfc3c3848f0df257c47cb84e88ac32ccc0398cdd0b32158464786d300ba06e41cc91b501f63d2453486a113851b4e02e8f4914d206e41cc91b503e627044e284c52ae632c408f81250da612fc65f46d387be157c2df843123861b443cd86d322ba15d427a909d004a0efc04b842093874cf42e546a180ba15846478f4900e61a843d649bfaa3604f2350ca691666034c96d8c228ac32ccc0398cdd0b3201740f5856119ce1d7c67288b711564084330820320ce05ec350855919aa26fc534822924424b124dfc0c91666034c06a8c23197e1ac42d884770dcb1e1c1d687012af51a86599807319ba166467288b711564084833817b03d6080c06488b510ba22a4441805d037216fc4e089c50dca32fc2d886a114d2034c61186b108f211dc2c1842b0b1610cc2188ccb2ae621bc9b0848519620f64a22486f81f6418411346a183721a82372cb330b32080c0dc80d514d21a8611481dc8ac301cc131c7710f5901ce02e81b90aba08ac3d18f5f19ce323c67280732232175a039cb33045615740dc85cf00e6241c401912d22a901ce59985a52236430c38087072a56315202ecba721963374650805d2cb229a202ecba71942098cb248c8f2196337402e8b3303ce1e8c6738ce50b4a01cc54382110262444202ecb331942098c6478ba72c92432c66e81e700ba158465f85a301aa080c92d87fb19962a1c36c821101f6126c215851b0d41158659981e70f46339c6728073150e45f41088ccb01f6122636c962c80e72ccc47e91c122361c1c66a405d966632841318c8f174e59248658cdd03ce1e244e189bf0dca034406980d5019632fc26d84d11962332c1ed810322fa56dc3fd8809101a21244448489293219e42b6856106e20dbc83382b502da20bc41987b5114201cc0da900500b91b965998ca104c62e9cb2481e70dca339c2d291108dcb432c3d18cdc84c7432c66e82630d431e8c6734263acc229a43b58b33174e32848658cdd03ce16fc3b885a519ca01442ea85d104c6332c081925b197e1a845439273035a14543728cb1095e3b84907842b10de439c3ff890304063e6c3bb50e790e6439a437cb331846034c99646e599ca2ccc0f386e519aa1c1c815817b2aaa4b12372c9c1138a13bc8089557077a065c37280132bf51a865998ba71942598453485a504c6332c92d8cbf19ca1dc40f387fb04060804069817b18461a842578cb120220d5c1af8c5525da2fb2350cb332cc229a42d28ca1174e079c3fd820301a6308c100817b11fa224443782631996496c65f90cb19ba1dc467280510baa1a8466a901121ce32c2350c2b9166616942a2870709fa1dcc3508f0aa1cf439c1848beca4b7079c06a84a924b5482e87987fa84c72e9c8658cdd0aba3284b30877119ca01442ea8b3314d2079c1cb85a50ed627044e286d90f4214dc39a8497093a509c65f843701f6049c06a90a9040620043f3835718aa406ca39819b04c6482c65884bb0275482e98e8097241559865d38ca121963374b2cc22f0f460144672552ba1be3352865cba72a563284b308ba72cca339c8658b330b32079c40350cb8ebe2ccc0f389c1138a0e1cb2487a119ca596445b8a6911564084330966918aa43ac66a85590b5e432c83b56698daa2ccc4e089c529ae42041858c23151232fc7b285b11edd59665998599070e5924926876b2cb159963b89536acc3170c5d396612cca599e0968234accb339429d852b14d23284b3281df2a572ccca958ce4accb026c96256638136077ab30cce516664a340bd9238acbf1a3ca86565dac5a332ab2dc1172835596690386d91995489e2d886b1244d4b8e2d892e2abb706e4aed55718c3e55c2a5fc629297d570630495c0914f07cc3b5839907010016319867b000917767e6883f151e1774453478bacb23b14147878aacb3092c14a878aa14f10b48538484acaf1cec3c84dcd805e3732b2ac5ad077a11cab29c39b02521e842c4858d093e14e411340f99f561a1407c82c6aca3139c83a84e8ac9f0e24648564d8cee02bc07187cf05690e1612482470709112622486dd07f54e6e031939a949f06e410f4a3b9476293ab25c05114792e36620805117192f3e5e78b9697a30d5c5354bcf97a22f543888bce97a31c243868bd0ac930e246474fb39f66038aa2bc1bb1219466e2f394569a5b52548cd4d2198da34b4690871118e1502e30a940aa12f06dc84b4a3b80a228eaa57d4af0e9d591e31b84150cd95916b228f5d1e6a1b7479b56459e723cfc3718f42a29f1c1c88d914f2aa5590e0f8821eac8303bcb1fc0f50b623d4ab1ec00d0651) (ReplayFast.packedGroup 6 0x455c88285ab0af62e2484291171715115660c915701ea233c3d18b1d186a115452948cf9832455c60d8b1914a21ae44678a4c9633455c60d80f522ae1ae422a8b171636130451dc6972891115606a8e10841b305c8ab820d186a1e8c0288c30841b082460b8c3d0aee16ac1068a3b171a305c22a84e122ae1ae462286971d6a129c6f59416841b305c61e85ab0aee455c10684d507be12641809244841b04b435c8c2f041a2c548518c3a841b12a423f812d041a2c6458e4c3d8aba504c88285d709422c6458e8a53041a30f258cc2090f46505c51d820d00a22c62106c103041a147c853541780a230e2a08c38d0425495643d844e8ae715cca004b8b97162e3e0dc8117043d2e2e35c8c17171e2e2ca088bb3073a3c9288bc1b9222d1ef6a0b87bd121d20361c5925484271b1c40681030425220634b84c1110154ae9888aa8a03f407c3c75311982e0d84612511d89824472905ceb5094e37ac58a50a38d2e428a8ecc1af041943461ed86c702064764939456ba622148c2b59272a123079c90590d08aa31544848551da716468c0ec4e0581aa3812a8bd319257947be2a8807723dd428e09690a2a933079c3bc54939f0e4b1a9eec59d27b9523637c95f09d1b3a341498e7e8fef1fdc0e453d7a7ae0d2aa39c0b51e9d511601795c0a7bb150c28053bdac76379a9c5c04d07a14dce00f802303f24a1a61bc59f2b7130be58b8a4d185e30dc9b7c5a324b54db602d8a8f020e46863ee88268073545c01c8e809187118c8ad403980721a4416492db1d3a18ac7d68ebf05060a9c14c8dd71d423a243188057265a3a7cae991a111854cf60e3802b01054cb60ae846301e92866317865b1432230a7f6c6df0c66120408486cb11421f7a3d7c23f016201543d748e785924f5238dc55920dd197e3b887a48bbf0a3c2ef4657807a05549274039aa2e3a0401c8283054a0a9c14c8dd71d423a242efc63107ee00bc30795d108521a6c9b740398d22545c74092db008e0b2413293bd29263a8432f8e651d4e0cac164874b11ce00e43078fed0e36586c43486990bbe231c32b465fa9263a9c1648047277a3a84132832b06823a6432f88e787da0fdc9968dd68cbf1bcc164865f1bae0554188465f8e96183c0178297267a0edc34e869b0e2a239c32f533d90ce21a441588c70e2a1a6432f4fed80723fb241ec16d10794cb60aa960b01dd49ae7e8803909f649aa84dc2a121354c761f6846323e918ee30e863aa01702d480552ed90d61f3404152dba5b63842962c61507ee0a54a058819103a20ac44f87150bbe1972781d5171d45284654692db14220b243128dd71d7f01047814e978086499a508ca1115193a4e318938a951b3a441658e8094234b6c5469217174e3a7416492db1d2e1894508804b1d2609a47538ea105060a6430983f71d1218c49c5936d0cb928465088e649d2f0a9ca1f4a1180e207640e38a1094333f342144a119432035c06d8a10943328640698a96951b2a3496d8ba78f022d9616486b8951b2e9c54680d301ae2d925d3cba71d270b2402592db0c4a09a41538ea10e963a9a5d3c2c9258a2e9c75f82cf1d263a5a75fcebf0e963ae296dcea3059e3a425d3c2a70cda3eb45d352c5aac216bc35c4e938e963a4a546ca8d01b628da960d48d0cbd4a6e16480f4a4d755f40c950a18206079c069813b0fc21f8c77090212141483e1178090a3db48a446951b99ee200928c7c19f2a01245e1c693dc911316640f5881181a64dca406c811122e20344448103090f1b1c2435185ac5a1af43c8515da4d609428a8c17b2ad533a667492b2a25f08e411a81b9236944668c5853ca0bb0e349ef905ca1db58a494150e783ce417c1cf852110aa215c825902121da1e32865c59901a6270a864c1870a0d237e2d188dea16f0e3484650b38b32419a0d8c05503620722674c891110648c21bec1af03ce0e341be44959ebe0e643b5853b092a088a673d1510eed1146400880510fe24243bb87730ada1142672ca890ae24b0266ec37723710e463da884f072133562cf956c999722542b89184997f0eb41fe4cb18ade463a650c1a12a39323e39387ac98ab167c0c381fe974f155c2864b338b6e167c27681eb22621d6494d4abf80ba2afc650836119c929a689285c6838b47b40bd81c90e9607124e0c5af0b1d1b96543926482271fec810904b11561e3428985c880bb339402e8c5506ae328202ecca10226323c02e8ce9071649546724113a03642cc66e855d0dca27044e28a69045e2ccc5d381b9214a043435081132192076a599c22f20c129a68598cdd0dca328402e8ce9166629a485b8ba7071a079c4858ce7213e32c40818ccb09a232fc06a8cd51666167c8884cb19666079c2508211101a204444487e7122e04ec06a8cbf09b613446588ccb19ca0f6ca4c856d225d42de859908319b942ce02e909d8b861eaa830c09119c940160dc839523693e6e2d88eaa97db42dc24f46e58dca01743d546e580ba15745f68a69045e1b925f6cca100ba33a45998bed04562e9c1c681e71f3632fc8028a8727ba084435e80fb02065972802cca100ba33a41c6905c9f372fb41158ba7166601746748ca10b4603540f3838d2221308e0f3838d04061fec543904b24ca14848c44bed8aba0174372c5d70b561e92369c09503bd15868599010891f0dec1c081f52635))))) (q (q (q (ReplayFast.packedGroup 6 0x15ca49ec229037224f22c9c229037242b22b9c9cd095626944d88593124226f455f9023002217ec00f85ed12660d8449f89ad0ae6274249fc55b101a16ec49c87a324662522499c55b074e0ea426d841f08420aac9f545738b4a1dc40f5843d01aa1a5c2b980f10d6635b2497c7a3137924ae50491bd1989164e4e684ab13620e9c2c99023116e1664455902120ce05ec495892f0aae494a497c92b0ee207ac2cc88b711564084101892f14c924ae2cc88b711564084833817b208626e40f583a70aae40442868701223624ac96389fa8b2727344d880110046007c00c942f0b2607ac45b8069115640841018921125f0324259888901aa24a61d383ab13a226b497189808ffb16948aa88051212414a2cec97120dd12ae4d883a70b3a24a43fe85af095624bc50389f509621524499894320da22ac81089650b324154833895d132924ce2a483a70ab22594284859902f64494836492f934a24a43fe892f213e0d5c4c4492f934a167449487fd125e0d8449f492f936212ac2a584b10b9a22ac810893302f60d84859892e92670d842d783a70a1e1c9c1ab8932895716bc1d389f3141628142a784ab12ae25042e688ab204225842cc905520ce264c4aec17b2305255e1d3855912c238fc28447fd8b3a1ff44f884e3139a34fca6583a712ae27cc5028a0113f2164c1d78f930e963d1a4abc59d0ffa27c427189cd299626a41d3864f1e8e26b41d789b88ffb16743d589a50b3a24a44e685b10ffa27fc69b8a0112ba17044f7864f074e00441d58023003e00643af928712ae079445b8599115640841018ee923c925764ff836b12de0e2488f8a030b7e4c423fec9a90b3a24a44e687fd12ba164c6d189610b620e9c1d5864f1dd23d3623d815d08e53ba634893f89b4716c41d380110756007c27491ba92bb16744ae49458206398a3fec9290b3a1ff249ec39b25991ff64de859f03d616c44e689b109561ff406495a10d2242ac55f485b84524b32224c4b1250622b443988ab10a6164c2a483db085a0ebc224885a92531eb42ced4cb134a26c41d38011004624a455f859d139a1e8c49e84f7279e4fa40d183470656482c1b081eb074e3ba44a28ed71e5a368c2d2803b0c2e0d7c2b992f5077524f63d18abf139a532c2ff85ed0e560d8449d8ee9127a251425687071d7b3d342ea8ebca4170d844974a0f874e004401193cf27d225c639381a28b3b17fc2f687a31d521cac2ce89cc8ae71d5c2da842d0ae516764d487a3095a153c32789710b3a26e24b8c7a313a116762ae85bb0022008c00f80190eae1c1c2ce8f4d226a175439b8051288206e4a124929934a26c49058a0b141e4ff41b089151282203c9b98971241e24a29b9ca0b06c225dc4a0520ba6e627324bbc5bb241525264a4897707120d84aa78947241e24b29b9c9a5101a27dc32789b1095a532c75dcebb1e6948ce0dc94ce9d7717547504929a46624a2723cebb1c8e1b1c081892ca6231d7c9b9526180f237d2929c5af0a11482e0dc91ff8aba533a8f7c22d1951478e9e792bf27d144d63ba9043226946f61d380110756007c2d484db0f4a46ee23a84730d6203ba88ec64f2b5d445e2a08f92a1eb58dcae4494983da07ac4a44e05820638123e7c7570b4a4aa48aa8777006202bc07087cf273942f60088023003e0064a1250a78eb21b1c3c750a386aa2c52811c0110046007c00c942e9fdb1d947b14f878ab214227b1c5c103e64a1a754c5a727cd38fe0bd81eb0b32408a71cc2a92bb1389e7818e809bd7079c8ff92648273080c09c81e523c531162d7906e988706bc8f7415b82b603d261ec6731fd930ee7e29070986b0ceca054c3385b63afa618c67b0d9930be264888898471fec9634c0d8a86193c9294b8d833e42f25c5d10321e9230611e86331181173e2d890ce856708b4b2d420d841a309c6128c17056608ac1b08aa8856730943d18c2906c22aa4842880d182908365c4820d184e2e34096823100ba43941418c17184a2c3c1ab8c13213e307c2a281e70b561e8c2ea8c2917161154406873b183a305480d82b30b9e245cb2b88ed11ae2454a57880f0c9e08449f28c188b9f25fc4c086bd2c5a470c07d8c19288e131c3f085ce85672c3c0f3812d21ee03d460d84c1134e38e407e82f705e20bfc7118e271c7e1b0c1594b8da6220834524822f155108361068b8901223092106cc272a5629242d5855d0bae128460b87a3041a0fb45c4805d18523094a088c1d06ae134460980f5183643dc84f8c1f2a3a49825c5c38d18512c76213842307823fba241c3db095a1b1c24191ba963703ec7b14b198b1e11648de4b1599aa43243098c0c96271d6480f4a538b1611ca528d49321d1293606a90e91f0e07f2512c1b90452421a2e7d62d2b6a1cd407d8121027a0094038819b2439115625a9410841b3064a95855d182e083422a8a2514a6173c2d594130bae12845248abf282230722e7d1570aba173c2d290f71845173e8ab80f514a2173ca0985d718761284a088c428b9f455c2e78a4c94a7289422a8c17220a16ac4858c26944b11548ab8b13162e289488284e10aee16ac58d86b90d2e482a512ca2522ae2c4c60b838d162e13041098b1509aa504c754857705fe491222ad0e5014211547ca4a4d9886294488e8c32919f06e410f82fd044111560dc8b88841b3064a958455041a) (ReplayFast.packedGroup 6 0x124e2de852f0926163a50bc3dd1cd20cec73d4a0f8c361cc2505d58f09d5282633d938f1f820ad2502c05b1409281e4f683f31f6222342664a05815a30f2501c173034928060f9927693ff16b483749fb87ee0ee2201c399080527e601795d093ef185caf745a1897e16824fac0292731216e2a0885a93e7022ca1b49f18a8e43224f7c555295927b6307961c93d718447f945958b2a445a49dc61712750b8e1718fd293af0a4461a49c58cfe41c24dec0711b9926e62a38cd480a31dc402849b79d9201724d9c119280526c617293d488770bac70740c5818a10ea4d6d13700b926a62a7919e930316bca2f468d8aee1a324bbc5ab2511001e1d08006813f151404f49678b7a3aaa4b0c4c12975257650b8a1c92b307dca3249578b3646424a3c5a729e525161c693a0927700ec1dd4939a0ce05ec4df4933897e4ee2497c5a3125e15bc2b6951f258d24be2d180d5089e478443f8571120a1dda496c1e7281124ae01e924e924f15743d649258c223782490c5ad28f502fe123800b003e02fc04947f188f213a41e0847a8f730fb41f5467997862eec3838bc08b9717ac8af453f9ebe14ec83e41138b3207ac0898ba30a330e2440341138bea1ee453281eb0b3214fc66d87590716044c10180d30a32331c25985cb1152211c82583710fe219ec3c745198b3214fc66d87590716044c094838b0eb217d43dc8a6503d616642d98203258e034c65d8f7b195a1524262935b207a22a428c884720961f0c3f886790f1d14fe2fa87b914ca2aec29f880f198d246636c96528f732aec0f58599136626dc48c8ba3124222a44558a8720424104adb9067040606cc0da80ad00621ee43f9818f06ae335a490c8b719ad246648c893d19b524662cc904d19ad1f3ea0087ce8f2b0e6c36c81292ca61e54940453f8966222460f853f15760d741848be88a7f12cc2cc85cb116a21740f588ab2042080c29f810317460e6c06492c71976419c0bd88af11ba222460f847f0b8604b44da89b9037221bc2bd858b0b1a2afc48a86910d5e1aa4ab486e8922b11ec23c84e908263e5a29fc59903d612cc2e588ab2042080c06492c71976419c0bd88a9150e04b4adb8ba30bea2aec0dc853f157d1fc60f587590716419c101836f06e200c40b680cb065e0ad43f8818e8a7f12cc2e588b50fd622b443985c308fe26fc29f855f19ae32b4274864f21560f6c8ac83fa901f1b640dc839b0252594c11387a78a6e461a2fac36119ad15ce11684df281d12ae3b887a6829f335c86b8c5081a3167c068818903fd017602e85732a6d01764d289cd095626f44d889cd029e15cc811920f124227442d2925b135a274402e85ff0bda3aa439584b51266532c4dc89a90e0e17d22fdc257242917d63278ebc8ae72afc2fa814f0412203c4e680910032007c09589b11242040c25a8e4509ce10f425a81030ee20044011801f003226f4a178599214215cc4e145f5901e17ec2fa87a30db624544e2814f041227344d8801f003227ac3638091025624940818e48922b053c4e689b1122a25844b3809108aa246248acabf029e17ec2fa86db0b8608244e689b10022007c00c8091025624548de80f1124e24b4702892a924f115449049158122532c723864f13ee1154493480f927224bc4e285fb0bea1b6c4d2893912ba053c4e689b1101e1b1c50485d5136227340a7895d127226942fd85f50db6203c3638a0912ce0824008802312b2532c4fb84ad0c9e24549078a0f128e069450181871cf924560a782091362007c00c812b128a24b2407c209101e28242ea895712b227da407c73b071a115496a8915101e1cec10487ab0baa27bc4ab81e5041e44cc28f91f912b224ec493936313d9256670189430461255e1f684ad0c9e532c7a54939934a27340a785c3041208d41af830d12f5112e069813a829f27340a7844a89570d8449c414fa17a17040dc84ab23fe053c4de44aba17a12ac0a78399202a26f2255d0bd0372053c2e084ab0bf617b44eb855d28822c444bb4887910e24442414941a0de0d1c284493186820d0c287485b830e464a0a7c14f217912960dc885a829f25740a7953b075613c49fa8931135a14b44d884a503e6170c0088023003e0064a1783951ef2421c11388b1130208a407d90cb124124c60a789cd0b82533c0dc844b889624e20a7c14f2a6d221625990ca829f0eac27893f5135a1dac1cc81f3139a152c4d884a5264222bc46e814f236a4a040dc86bd12ae112c4a093511261112e1b089a4829f26c44e6854b264222a444184a5075613c49fa85c301f64fbc96e86bd20fa14ac29d8f5f13520e9c1d4844b029e0524210444b89ce250c11c41fba462221442985a3085a16d41d78ce912b207ec22549ef8b760eac27885ab27b5084e25a82128423079c108499581ae38f24c9c09d1f2d25be897941a92cb05eca8d495d895626722cec52d0b39255e3b58f63073254ca4a4c59921c1250e2af83a70752107c21080a127d524fe3ac91d2925305ec38087fc8b3b16bc1d38011004616742844573819224a2255c9cd095626940088023003e00642b9893f285e0044011801f003207ac45b8599115222ac5439021040205ec4a1913112724f848919555284a06b482049438b3207ac45b88ab204208040bd9043074e2afc4dc8557202214244d685af2802274249fc4ab2bd2)) (q (ReplayFast.packedGroup 6 0x159a8f9cf3d1dae0b4471845678ace47ca959c5b70eb2168c3dec93f085a1ef2954c5552912531c85641db8aba08ac0dc81daa52316a4867515da2ba24ea943ce0d1cf20b3c7374115822a10c4943528989de3e648e252878012004c07b528180ae18c497052778a5214ac322525b8eca0e0a929c3f71be148ce1d483ab092e0172918c31b1fad482e1d694608deb1d9418e871f0dea1bfa8ffc03b23f3185c9cb49c189de27028f2c00f004206a2103c18b21d63e2c1034093a452024a8f0c4b9075e113274ac0391d2924ae01e892b2c19476e094805ca3a716bc87e95171889473e2d7850ea37b05dc0fc4ffb801a05dc7fd51bb8036003407751b180164ca28cfc62924fd464e06995189d6b3ae475883f11d6946462f391b09d1b187c33446d58daa1d14ad24e859d1a0a341428e849bab374c1448dd4a30f16a49865155a30645548458fff22e545568aa91839d320cb4198832f1d4e3a04a5f8e649f834abc7e09380a2e73a0419c8e64a2e31d948afc5b12b014566483880303f94556135961f1f5e0034849426b809652dc2f5826a909b07ac426513783765622899c765237d44a618e86fe90471ac42d8958e8c1b18344114c6389821a5c6315125886244a23aac59928120e7c86581e5224919d63aa86750eed449607d917290cb077c0ec81b904691a8e307907d10ca1a8a891d64f1751447e66f8b3519ae445e2cc91251eb5438666f8f5b19ad43760d38a030695435e57f835f166943268368bc721870d7456050bd8b5e5352856d3e9200e5402855cf8b256528061cc8a00a1270d0ca41507d8c1e00d41db506d97c22f1c5f74dbf808636fa81ec62505ce3afc230903ca0ab0cac0d4503d85ce3ee47d682a7084d40a630582951bc1408e29e814d1afd3fa61658d889fa7179c9d74df1851e37c2794c0af050e0b2c5044f278b6211e26f8c02929b537362d594128cd7187c153866a99cf187c153866898f716c423a4c778b32578c0fe4c638ade15c4673844e98c307acaad4c5f9be237b41b68dee972707ac2d295412235295e50b94b721e9262e2aa9300927337343364767ac323a62372c7fb0a2a1b92343c00923b5053e49c86871316053c52b8c490b4a1d9c3af85791946430c81f8907100645540bd89af1939295e49c8687131607ac2d2814f0ea2317c6308b930402201448490c314ad318662f89390d0e262c0a787670ebe15e465185a5218640fc483880321264554568817b2029317e0a78c489727061456990d715ad295e693929115ad26462d292c70d2e0354a29498b829e1dac6414939829e2c9a425c61d0c3641ba343c14f0ebe32922cbc00d014d053e3af814f18b21a1c425858d0f3245c41158229029e1dac3b383230ebe1e544c5892714aa314c58f87510b2e295c45590430eee1a4445a87eb204206e42c6822701f645c4115822903d6419c95492c702f603240bc8991099224e24c8c05d0b1a16242bc899118ee1fc49154a578b2e572c9538c7a93171634343879500ba212c0dc879922e208ac1148579029e1dac3b3875f0ea2262c5908c6314ae317c2d295cb1156410c3ba8c650e0e31844d7819d032e48aa343c76b029e2e4c3cc884b029e3c9c7948b910ebe1d440f38c5318ae40a445b94770d0e22aa794c14f163d3c9e0a787971e4e1d44a2a8b1f0b4a2afc36f90dd0eed212ea96884a97273fa4a938b929097053c62b46878ab21a1a0a7c14f06ae3d620a7c357029e3f4c59a875f0ea216944258775120e200c811872f0f323ca2811c7670ebe1dac2bc89af02f64554648484b8ed60cf41988c9122aa212cb1950158aaa20b21f5c63f07d526be2ac882c91d73c8c78c414f870e3f4c3af87670b1a1d442bc90152046053c883917115d22ea43849029207e1ff45d28ba302f61574416414f9fa60e1c81190150ea240f40a789af220d053e4759055029e062c3fe414f829e334a82ac7090e22335a4d7c75f1fa61d9c2c685790ab24f9c4d7882d032e06740e5835724562ea281ed015220e08ac1ab8ba891d72cc44758b2e935f16344a6896913761e5425281eb135e247434388ab2b9508860dc822b0441408e3b58387202a2e643b58fd320460d5455850238ed616343a881b9044208ac64690d7192140563b583572c9d1a1e2d287510af2408482182010d0e1dd235cd54d0d713fce42b839e9fa71d7c1ab8cea9f27134421891cf22cd371e34b93cb280130d63298ea0888b0e549154101888a30d46e340e1815a1f5407080e3020206043dd4f5f87361eaa7a5c3510f024f32774c4f309de1caa764c4471b393af620991a29d57160c2778575242e3ee4208847889e3091c27984f10d0a18943014e7d908a209273dc67f0c421e0435a444588861112724c9f30049391e430883f273905260a494969c8b010caa54e3f903621a47e84e0f87da02a2702c33f272d380e17f82269b9b18742104dc3850e4e5a4fcc3f713f12ece5d993a29b4713bc27a803f1b4536fe2c184ef0aea41241e84da383a206926bbc4ef09ea40e26b6cd79038e356a6accd59038e35da293c5250a4d34fe143802d0672071c9d995fe940f04cc5034a058262281269bc7b704f1281e2208a0699d318cc9c186cb98061b2a66ac05b090231469c188270fba042261ec25f069530d62238dbe96230d7c5bf4445888a370a50ec25f05d9) (q (ReplayFast.packedGroup 6 0x1dac15c83970702162c43a85d508f1482e357937aa27f08ac89f519782c206c42cf8c2519d62afc69dc7af1752079c69d9123192244bc3e74d3b8f5e2ea40f38d3b14d6502498881c9100215b43f1887f29ce33048cb91fd898e12d465992511999465e069813b214203ec8fe8ccc9a771a643d78ba903ce4d8c9d18cc1199a036c54484a728a51ebe4e689c90736576a3bbc59f0ae207a43bb8907120a200c41c81fd05ae0b640c487af10265802520c52b0a76598a4c9c71f210117263b583970daa21d496782b921a60c741c0858b139a33ac7b0878704c7535cb2f416182c2098c0d8859f19be15042e488ab2042264c11a8a41192214645d44a418ed60e5c96782b921a60c741c081e50f5a0804101817b019248e49268ff10d5a28724c9c30b02c3098c0d8859f02c208d466f85410b9222ac8108c25148205ec91c81d913262e8e80d83970f5a493486986d9062201747b8808b226529068a68a4103f9058613181b10b3e337c2a085c9115622bc46e81611327448c2b141618daa0e5c80d902121a60c3487289cd157e2fbc5d481e7229a2a240bd8cc12b36043c6668085096205840ef89930a5632cc926865320b505862df852d0a6614ec035924d0d7a0582131cba31576167c0d8826319be15042e488ab2042203c02e839b127a06e45358c9103d64a9483392c7019205ec4e48cc119d616c4358875f122a1e1c219872529ae42a49534ba38362203c49e81b9174606c466f880f00ba0e6c49e81b90ed6406c0f991b5070a48ac07d819b080614ac2a0859f0b9222d43f581b103be01c404b8a6b1a7604f2870c9f311a5430e29586d2974729ac2cf8cdf0a82172445588b5204221745d190cb18492e8e67c8c2d09661d52369c19b0da524be25a90a08b73061c2cf91310402079c5d841b183622b020e4d02120864b320d8d20b0362448c61b8ba88363482c8708ba903ce16e44e389cb157e4ac40c385470b3e13b43d18ceb040252643fd87ff100a1c143878a870ff222544849197039227c433a81b121864324038802f075a24bc66083af196653fc66681031746020436285e50f8924be0c381e70b3e08043fd8a87232e03ec3d1830923fa0c34497520ba4162afc6489131100a2424870859f21920c2461295770f4633aa973c42b08621f0c2da8ccca417482c870516789a2459a905c7a303e60acc3ca8abb125f061c2cf8ceb157e29ac6668c25096a034c34c892f21e207f4660807100ee1ffc4008cb3112a237426d89f124164f62947c6230845447e0c384f7223e3242870d0e11582337c9478ba8a1c343841cc81f3114e22c417a853b254d438627b8c911582438489852e387364b54974805d01254b561cd8919025214ec1124e659cca3a7427d8ea6a54f4ee43d050e1a04222ac870525589524952862c45908ce163a372c1e721fe1b944784ff18db2017482b4cd9a84228f2663c16308ed322e86287728f9f1d5c0f5839f10aa215c423902120860dc4abb87ce983f062c97341618dd60a5c1468de71d12058477a4be9823256125d1c4a70d2e4c5c40049b582323fc2499cabf0beb335c64e85f506be2fa22fac5f5126626d464e8c1f21062e8a60fd20f14ca307c66d95ab08aa331c0f39625073e4fec35e885701f64a9a60fd20f0f4629940f38cd919162004402887f11ba242460f85a526221a642b6877329ce1d2c65d93d90dce131c25a86bd25a9322e2d2892d183f0c2460f49b5926632742fa8c8b25c620345d18cdb0736203c02e89b52bb54b8e0f3920f14ca322c1c4880d2a9e4fec1cf8cdb198e03ec42b86d9254f4084b1693aea547079c1c49110926717d495392a325c6299406a811319a624cc07d900517454b8e0898a2517454a8e95385f50412079c9718a65046a1304669854b116e4a8c45a817b0fd64cec03881d8a5c732741af92e2a7731d7c3d653b3873225ba9d7d2c719751ef63ac85b70f794b362d292cca7470e5c26c86d9280a14dc92641139916044c6695279a3860f7c93c9268a1ab131c443887321a94e86104823100a143562a9807721a94e7621b868e9a8312f425b8d40a73306ec0f0525581aa168c21690f324a9355e61f869b1aad308e9ef8c22a6e70354499535ba8ce139a63bc0db18ed4d462c4858b06fd3396821902119c94ca606d94e4a64324e42134573822e15ca878c1fd21e204fa988c5a52aea4b868629408a54f334c3f88b2ea40f0af4ad651b9a5d248a4112512f81a644423f8c1130fe144362bc858908e914660f585990a31432e0f59408a10b4434b034113822632723f8c7f1165d404e60092a68fe31fc46454d4f8372404c8dc410f81ca10d40fb810f2b311fc665d85f5240e170c9708ba3210a28941ca912f14ca03ec0948d4f2622432c60f805d072a28940dc81f32036170c15c953321a60e049158589033603b412e93cd0fe14c461ca81f300e71d9403952e1a5c232726a7c4c90966353a97ac2f3114d481e65d85f50b8632743d681e70b3242749708cd7116e22ac8109207183e50241af8a6525c70c345f45207872e08242e1830b259e45c45328235068a48e490352e1aa5e335a96ec49f00b920462648810a40f1dac9039459249947f621886d923fa569288ac0e522294b5665691c3198d4b36a0485712ae92aee15c88a68beb2aec2fa8c9c8ad3034c0fe45678ad2) (ReplayFast.packedGroup 6 0x7ac1c58b1322221b1c06a8c7d09a231e20f1cf9306e2078c1aa8ac886e3032c3b88371155d058627f85b901963e4c0b085511902078c67e45b981963e4c5cb81e31761154604280cb09ee1cbc1158ea70e224aaa27fc0850b7205860658f58826f3dd47e4897681a3259409b40cb819603444b98f9281a3167c0658085000e3e4c0688c39071a079c27b8ceb2c4a4fec88886bd0206035466682d7198103467c9890b019705840658ba901a20214115855d000e3e4c2cf837d192233ac0f587590b56407c2eb8abf22221b1c06a8ccd09a23302065c161000e3e4c64880cb157d0df61c58c9085af45c435891c30e4a29320b0c0850b720346195816115823e4c1c681e7000e167c0c39031035e4b24a818deb1012202c81086610ff203444f885510c260edc433882b0e2a1bc439f837c82c32b0419582d702c21dc41b8c5471f26167c64889cb138e0dc20b0cac105ae05821b8c1eb0eb20e2c89887790ff61ffc423904b112a0dc41b7878d0f1e19ec3798741162905862a380071f2616dc2cf84ed192233ac4e589c719ee07ac1c5913109fe2ccc0658705225e1fec402904b121246240b0959e85af42ac0038ba90eca02142d5877103e60e54b18838115823094157818701a61f8c3ff8801112a20e44dc950b05ad07ee3639624836306e4117855d213647940ee40078362001c0fd8a6a92e7417464841fb810a4d8c7c9838d03ce167c660911101b60c2c612409b81364842003c1b112e629ac0038085045e4d8c2ae8f9312ea2ec45e58bd317aa1d642d591050bae2f2425084d903f62f324bac0851f26122c2528387157e32443618ccc800f001c32f4973810a06c42dcd083175106c60d88f93071a30dc56041b194d63e4c85190ab0ee2423c8098aa312e625d45d883130b721d640d8508f810a122c5608f93157e3244666838b2262423c85350ab800e1e92851c08505662ea284dc55d0372045c9f8821ea0e716d491e45139922078e3ac838b0316167c83387fb108e078c825878d0a260cc49985035871a2ea261ec7251879404e1c5838d17610c4e0f381eb176102167c9859f19be150480980850625404e66f8f930a82167c648838b0ac502160428cdf1f2629ac1ca896f01f604a466684b321da1b1c55f4085810a337c7c985410b3e0c4e5d4838d0ac5021666f8f931eb622ac81088a9108e16dc2cf84ed2026447c64881eb0eb20e2c83392a506e20dbc3e189cd13922b040bd80c9055e0c4c215822903b245dc08b8f910109404e5128f9f861a43227c9c00719d909760cd825d069112de25b9100999703546654f7785a2384267dc5750b0611ea67cc587044d33de4dc889b112a201448191312292324a665d0ab03f922164428ab898c3116407a41b183622cca620c63f1f3d30e60f3838d13b130b60f590fe889712d422548818eca16c4ada8fdb004a04844b3470f831654d2225c44b0d8e57143f046c38d8e2c4a0fdc6c703f519d62d8907283631de43fd87ff108e412c44a837103620dba217c38d21cd0e96b188c2882c319d40b0424184565522065c8810ea616dc2cf84ed03d60e2c589955122220e7c35f86c30d8e1c1438780cb10aa211c3e18241074a10ba5e8c47708f20efc8e34bcf871a062c8734a4d8b523e4a4ecd12f04191cd62688734930710c426885a90b76066c824924f266614bc7d246e58b3e1b923f1c569041919f607380ed231648aa0e4c69901a60724aba93110eee1f8c46c8905031620e416c93d9052619f2478c4c7096a2ad49508ab88f5f16a4176847b08f2136c7dc477781a64564aba47138252560a372c779199626e233ec0d30dda112c3bb813e8c1b07cc1ca8f768a2b04a4802443f8716404a0f4d1cd221106c633e86f30a8e167c3c68741214505863a0843f0c1904f630c909a80b307cc1ca88b0800f001c3d19035027a058402c964f25a21b9209ec0070f4640d40c5816100b213dc0f48161000e04f40d841e9979e2f543fe8bb0827b13dc397822b25a23a9a02cc0070f4640d40b081e903ce43fc4028909027a07a481a81e721fe1ffc44a87fb150e062c02c816125a229ac67588f127ba1454659925124e633320f4c1b1000e44fc5d44059a06a06c400387a326c644fc0b0805903ce43fc4028909027b33ac9688abf2896330202cc4f702c206c4003822f0f461cbc5e78ea6800f40d466f8007253e2ea2003d035031606c40dc87af0b3e31845e88cdf0a823d6c45c8a4d115222ac45a871311064084330885d0fd643fc83381fd0a0e07942b781e90192034c1d6886f130633dc4ec8c2d0d62208c67d847707da13242678007027a33e402c8484930706e4437839901a6203c7bc8c411872260c264813d26c2121402c8006879b0f342394bd198c22f4481ac16118ad318649e81b08f5f05849688c57206a337a0b0c1610f46465c6758abf19221d5c0f581610362167c27687af22462ea490d8a6b18c2553c9fd839f1982333407d885525ce1b64268849aa43704b43e751fd8736203c02e95daa32f465c0d881610b3e1dac841839705720e040f28ceb17522afc1858a6b10ea556c6604875957e0c245f7887522ae19b461a8cb290eb2afc8fe86d5072e434c967831d139a482c184876b05720e042c581e510ea0324172820310021f9c46e8bef027e04ecb1d8297020601b490d8ccc90eb)))) (q (q (ReplayFast.packedGroup 6 0x180c29d85370866077c445808b1fb5237e46f85c892b30d5c52a48df845e22c61be8a548fc7212ca6445c9957e043c56185c9021e1f8c0038ab103d61d5c9888aa906122f1a3f1c7e3045a043c50947e3862617240878ab1074e2a7a2e4c5c90f491bc687e91e28b933e7c11883550b9111461b08a9e86fb0d5c0034313821e2b0a120d52d000d07ee54f810f86c2001e087800682c3169c27785bb0b1e03141c0410f8de2043c3f181fb198233b464885a301aa0df40f59110821f043c0b085550fc611441898ced19222afc1be8759203e41743638ba904823332189c1fb02c21f8c228810f025a33b46488abf06fa1d64189901f0d7a1b1cb178ccc8fc707ec0b086f119da1f8c66085a301aa22c41ca810f210607cc3b285a70aaa3d6485d94c729ed22c65d4903503ce444243ac76509de16ec39390bb10173ea49f447e3821e05842aa86f10eca07ec27787e312ea420c67689c9139a2afc5d48aa308aa3332404d18b0e7d1f8e0b0810f0aaa1bc43b2877103f604b42d384ef0b762b046768abf0fc607ccb1890cf041a4c9c66680d3089612d407d86c328351f8e5d492b1206a56ea378c16108a31e8c087416199d607ec0b085a508a117260f985a709de1e547b644878e5243021aac39503e6169c3b58f63070a0d520b0c161021e15544e48ceb090e1724115897525c61e922e4cc91157e2b040fd875703d64c445894487821e05844e489cd0f4a0d561ca908303e6169c2aa84ef0b761dac2e4858f100e10d48c5922b033220220b0c16103f62ea467585a506aa11463f18cc086ab07ec675890b19da16940878abf1a760e9c6128c9110ea121c62b4161821e07ec09682310d7612842aa8ba919d62b040f385a502c211446488abf13220d546608c5710ea552461290a1199907ee535880b021e07ec3d185a72bc226cc8f782b3157e33046668cb319da1bc4648480b83f6202c5358881927a1e9224ac1f30929202618d91768b934c144044451821e172467541fb821e11444408ba914d627c43d18ced157e07ec666488188a222040878f592a121e8c0bd8ba91582330446f8cec88a322042288a6b19d6043c2d39105045e1554458819f12260762458c10f0b4e33049548abf0d76128451d4451910233ac55f8ba903ce043c5608cc10d2e114458945c999da17245d44881821e202c9b18a6a90173e7c53548098ed60e5c1bf4807834224821c4c4db07111e2e3c58df48f27169c27785bb077a555c26d90b91ea657ea361c5d51c5d0e26808915121710c4e0878555062608c4aa486c3071241743c98a908d872f5c5e98bcd20261b0a3c9d54f1aa917262d281e7071a40bc3a987012a0205ec80b459d8d8e50b47c444518b4a036c2288a88874f0e2440541619cd620248314007800e335a08ec11d02c248a2087c7ab157e0e9c08783132246337c2cc88071751043e1d380071266043c3d6909f127a337c62b8c9114d630bc612848786a622c21d3cabf000e24cc3d6859d090e043c2d785590b9242f483b8509074e1c7436a83970ed6272430182c512e5172666f8197033a05ec1cb85af0ed616fc27789c90b920ae4967897312b2505498d85eb0bfe1c6c8b880251fce401a2e4c9c90b921b644e68c251102272c66045c98b322ea4666914d0962578a2cec3990ed607cc1c2810f037246d42df80071266156427785150daa017438887ad0b5e42f42c790770d1a1c748e34487821e001c499909f0f5910fe1c4905e821f2b0466f843f021e593c846410f821e2ea221fc10f087e337c5608ba9216e33b221fcac11eae2b0466f810f0f5a411c4559021072e434c00389330ed642ec4c987710daa17246128ba9139a079c7b28a891981043e2ce810f090e337c3c9859915ca287c571843f15911e4e2ce848719be411c45a885d19221e4c67644878b3a043c11c839525de03ec0948cdf15822afc82388a92096220c6768a6b199a55cc243459d95822afc0878cdf0b3a29ac6488c2f162730941ae88b186122fba2cec23907fb4ecc29f8305114d043e7ac810f0f5506fe7b090ba821f337c3d680071266043c64887270736166455f8ac10a9a411c45588ad204221cc83381bf02f624647e791cf199a32cc1d684b107b6071c1fe41bf8a5614ec2dc88b0821f0e640f9876b070a01643d6859d00b206f40df852d0f5a16bc087930126362802087c5af03e61e542778727021e3db2426c5a510992abe2ea8f34954749647ed929093e308bca7041118222534a4e5c4bd18ed25fe4bf8a64938f1c047be497f94a21fc24bac19d124125ce1bd92d30701259684088679fe25692423cd57187e309a415d1a104f1202e7358ff28fc71c1455f477984921de23c7c4c721311e368109043204a4b1a3bcd2d912fd1cfe0f983950e7d1d0606a8f5521d11cfe1c2922a8e2b3e748cc4711832e0674914470581aa318caad46f187164c2c85345b98af60794901410fa0f6043c86c455184522e3a289c4ef298e3f1a27fc04f08450dc624c805c83c74044494907483633f1435a4161a1b22482065c7f119a502164db81b0800f3e4c0b08bcf000e032c7c9816118fe115463e8f9302c20e340f380cb000e02142cf905f073e44449fd852110aa035407d904b230a31e20b0cf93010a13fc2dc81610b56078c2ae822b0bae144c06580071f2602142cf8c6518fe) (q (ReplayFast.packedGroup 6 0x303439b95a491ff16a40038707157e24dc1af812d274201440f3837d17b62f642ea88fe926f1a64645835491ff001c383835f12f225ec2cf86d5072e1dac2a2902b02f60ae49678381063a162c905889708f22f8c07691371fb523c68d9800691af10d482441c98f4a07245d58313139e47f241cd27b09b649f458e41c98f4a068441c81c911e2001c55f8b9906be07ac3ab8b7f2622213e1848b88907306843d281c911e20dac00387070b3e15141be8abf06be2dfc1848b890d32034c3b988d7120e24141c98803113220e442781fd09fa0b6440b81890c2e094a44bc7070c9e131c44b83ad08e61a44a7e48f1845606e489f855d11e226648fe48f1800e44b48a741c9821e2a7c47f810f0b3e2afc3828ab7021e2afc558893711e21d5c0e489879552256618490c891ff043c2cf88ff157e1c1455b48ff821e001c383859f157e24dc55d88f115521a640e487730ae24b8246bd11111fe0e7a43ac22d2a79068649980b395820df443a80b30342427c4e68c46894b129452d44838d8e1bac46b88832096120a43ac0070166068484f8875241e256443a8007157e2b041af837d034202cc84f877108aa313c5ed8987189a168c1848c38930f427c4c489870eca13bc48f8aa2958302cc0d0909f06fa2b0243ac0070166068484f887513912b0e8fd93ce952359542c593c690eb420c0d0c00706c206821e1d22523d906860d08a910483273455841a183422a4405982412a1205ec2178a9e834302cc12085a70aaa1c9c8379509034213bc2dd81f30eca3dbc43a8fc524ce18341e1487583e621d2160c2c107012b063d18c5a95570df45554a9181661e8c5624a3b8952424250fc2871dc51a362c5868c943348cc97c409b8452026a3b7c76f15c1281e0178a0693f718244fd4767865e1d9a4f7c6e11ed527b61af8006939b203400349cb895243ca135c34104d526ce01690289353111c83e49758eda44a24b6c61b1dd125a61a1946a926b00bc4f6491f8ab225d2461c0491185246e45b8006838b153c0e248efa1a6508a46fc4b521a1236e86991be9117131c4d4484d851e286241ec535212d1a362c1868c8ecf0a2c41e472981624db224ac5bd1f3510fe2578c4286ab16944964161a51a001a059c0b3000e05841aa8091087e2724a158b1086ab0d540b0c43f110210fc0dc81610166001c5c68958887f0584003836121920c34509435581660584b25800682c30584003849501660d541ab8c9318b207ac3b38b8d175606b421f4161800e0d5c3d2849506aa2afc0b08c58892b001ca94835581661aec25085a7000e01441aa84950e52437c0cf8701279e0eb43b3884d283a2c42426c0071732446c4818abf26b22e723b3c1b917191ca60598729000e01444e480068e5302cc3d284950b4e06e4a2d839b25c60924121824729a21d9c9569312892b02cc0038495048204b405986bb0b4e1e9442692d509ca32849718729000d21362aa8007100e4b8c394c36112690d56059800700a2169435d85a70aaa0d54841884d21be067c3948721279e1e9455f8705111652ac4b689b291170d540038ea9109a420c0598051033e169c86f87290e421e942aa84ef12ea25a2426c84d06a921c6012808b024e50da426c0b3000e420c02889c886ab001c05987a506aa1256028845086ab169c2dd84ef06aa12522e4c103134d146e37c89ae874f3d4caac41e3890233a2059cabf0f4a001c2e4822b045e3aa42d385550166078c86f819f0e521c8453681611756079c4e7954306be417caa793fb17e206b466780fb03be415caaa962d13dd05860cf80071d52273c0b089cf0ed6067c9e783ad0b4e437c39087290e023aa42aa8cb50c9e131c91f88db0dd61bb435e869110ce26cc8548ae113dd0586808816083c754e400340b3800e1724115822f0386169c2aa84f70b4a222c46f91c11cd623bc43889cb0656437c0cf870101661c141d38b9f03c62e7432784c7248502ce3fe8b9300622a1c2d28a3d1236247c66c90410a3656dc42681b3036a02cc84249cb800e0e9c4e4c35717211006327854f0801237e44585a50b9208bc2d388df21be067c9e783ad14b61c144e49011190d27263808007190a193c263923f11b64f641af89ab982a0c245ef48df911616942e4822f14b6237c3828c8691bf1724117888b14b6053c75485a70aaa16ec277897511be40441de907509b6065ca6895fb086a3d4c23a48df800e17242d385550b7613bc642864f098e2abc4258f670cce54040e592b8911716942e48ea911be1c144e5888b139226ac0b0488b833e40442aa89750b4e437c3908729045613bc003839706be25a486986d50ed63fc43018aa315c2222c3548be317ce2f6426390a092d325a44458b109397169400388df0e0a272c1ab8c4c93971dac2e48ea90b4e15542dd84ef12ea272c80883bd20ea136c0cb81d1084253441f190f91fdd272e2aa85c912ea237c003876b04563aa4277835706be312c4c38b9117b6131c5518309189e428460949918376515c0ef48df8b9208bc754899111be272448e8161872e169caab819f279e437c390872920361dac2aa89b31fe2104c046947d1fb605824e4c19f279e169c86f87210e5215548c089ef001e26ce433853b03bd26462aa85c912ea001c1178ea90b4e13bc46f90df033e121c390835f123a290c445c6d510ce) (ReplayFast.packedGroup 6 0x25645098aa92812079c54f40cf800e02542cc904d1562284c0288239012a2564a0d80fb0252221455440b380a21eb204acabd00a3043c00381c9012a02442ea8abf000e072409b835f071a1cec04a809101660144499859f025a079c3b885c3048208341cf9625085e4fec82f911110b21b1c0c4851f036a033c06d887d10e604243ed87df0f92223c03e84010996057c6fa42418392001c1af8095241e0c24552413780a21e8c00381c9012a483c56240958392079c0598095071a04dc532859f05ae2afc12089cd27f6589488880fb0d7a1b1c525962d14e50b5e0e48095016604dc532838d021e167c003873b03ce01443b885c306d62afc1af8241041a0e7c9fd905f2c4a10bc88888590a3e06d435f86c70312033c06d887d10e604243ed87d90fbe1edc3e48fbf111e09c403e82b70802132ca2a82f705e23bb2120c00706be04dc1848a42826f025455f813700a21dc40e48007016617d42cf89cd071a079c1af897917bd04de12080510ee202540e48007157e02cc2fa859f18720d7c22a8313061202cc02881c9000e11541af85f50e76079c2a2859f0ee230e416b8765071a16ac5f280d50982269c07d81371ede1a44a2886ed0c8e193c4bb8be2826f2f9438087252a4204dc5f142d78b561ac48b887010626134421882d708e61af41d689172a090c4e1848be6848301443b880950392001c55f80b30bea167c61c835f06fa0c245ed41fb8b3e168c65d409580a21e8c53780510f46072455f80b30bea167c04a81e704124e541ce8c9525464fec0989454812b01443d18a6f00a21e8c003836106be014455f81fb039202cc2fa859f0eca079c3b889d517e62b14184820d13b2034ca04892f070e1fec6688a87012a03d44788cc4812b406c2ae925911b6066c3698095243a06b48bd8fa483f70df42448c5a839307ec0e48241139a2e620fdc1fb0aba072412080510b561dc41899363045e175c5cf830b041a036c0ae8e108627001c0fd8abf016617d42cf81c9048201443b88313041a120c80d8875162228f45ce86a101a60e1c4388b9f01ea23c626088818d863842438c0a112d628f43b28871096a2e84a7f92590782236a438c4db0b5616ec7178d9f2c7e03bc999804910e121d60288abf0ee2001c05981c9048217d40fd8313041a1d942cf85ab07da193c42a8a3d12d62e8435080d3098e0e1c43a8b9f075e348a43ad01b08624964268898311b638bc02380491e9611ca241c007039209044e4431386122c420fdc1c903f6090655f83130166014412089330b5608ac2ae85d70942001c4e6848306be48445ef80a11909120e11581b90aba120c0ee921102f601c481d8c892a92321a189d0830483043c18980510b5621d4120831300a216ac7f681f32c620e540288765070a1dc410685ab0b76001c555838106fe0b0c18e831b058a0d7c8368ab51426156ca2780d3107203d40628d650b1d2156256848286270c4c00389cd2afd0c4e159800706c20c4c12044838c9e120a350c0510ee2001c4ec839f0ae252a442a431380a21dc41899631041a03d499b8ab7157e384425c86c2862701440f98765016624cc003854509da1cec2db8abf072a0e0417a82f3092a46d455c81ad07b6148c44341c980a2072418987a3175a01443d185ab220a32dc05980510b5644149b186e7000e24cc3d18cc50d42157432783af013619b479646e7a3464e2c0ed46a1845e1e8c4db85ab0aba175c26c84a1220a28346a28d5301361a841ed8c1103b619548a344898f4601420e4c0510f4629bc0598051039224cc2cf84890ee232540f586e713b20e1c4e993390f9f570c8ed95da8dcf07ac05989330b3e2afc5d6800704560c243739157198a0354963911110020e1c3f38b1b2b851b9e3368ea10ca2193c605448980a21e8c189908317590c4e02887a30393043c56241a1918220a2028ceb7000e072418981c9034201444408baa8803151432791ad08010c4e90780508393068418940518342014453641a180a2068400381c90dce1224907859f2842296c3e78abe8dcf001c0d0854500a21c1c0e48489241e29bc0f3902b02f6167c55f835f14860c2452486990ee6241c48189051006226443e88dd040613f499b83ad10e2297c3278c0d2a0e1b9a438c55d0142136c90e84208ae712b4a764489800e07249d08007021e0d7c1868aa48393068402887a5091215cc9b1822f127a07222b9c00706fa28f41cd822b101e570c974805d02460d7c48e8a551a9e290a244c7a50342043c003805114262a7c383839b045a045c2b9940f157e138455a9521156d07260038707173e2afca2589071132554c1af817b24422dfa028c051039206842cf8871091223c24bcc30913b112260f38c932a864a8c9fd80d501f6040c6618489199d21c602881c910e223c249bd3f3221d21c649b8313157e0df462c89cf13a2157480d8309184e24bc66786d92b4a14dc29d94270da621c249bd209000d23c66778051839206843d2805111e2001c38389ed17be2afc49b88ff86123052028c0070e0e167c55f870506be24dc028889798361f061848be480a3001c3838abf126e15140f3902b02f604b49d080510b3e23fc2d48abf0aba1c1c2a285d506121f0460c92512aaa028460e81ad0a72108408191b68f83193c2638897085610c460e810307b63b843e088ed0d7a))) (q (ReplayFast.packedGroup 6 0x22ac42990210b321eac55f896b171204dc5cf80db15121a6c25e9274827304ec05990e500e6246c4559021023a079c544800706be044c1c3809b21a60e3409c897b026e2f9209dc113070e026c028800705924b64a998779063a02cc7bc858b0f5604ec1af897a82771b543b282b91ec204ea131c7010e0e437c4994139800e0d7c5f9411d80d22c44003411380e6300448d409b80e6246c45590210b32026c0f382d706fa0c246099409061a295204dc00700d22722039c139061a014409c8095091201cc04d838d1216079c6708a67213e334c2cf912f18420b24028811c80e701cc089413793261b542d88f651ede535c3b7950c8227044c186813882270144533407380e6026c244826300a2120ca6c809500a2427c089859f0ebe079c096839f20be44bc0d6813684c70254244806900a204b411a80730eca4e240968051000e35fc28f8c210622034c7b896411c2104ee1318f6e813701440348ba480e7001c0288069025a08d456f8ba480d30254003806902761664826807307260e141898a5b133a266404d439380e6001c2cc904d0626114447f4385800e01cc2cc904d2a890c4e4f6800700e616648268bde80e740141ca81f300e6014447a413b80d20254028800702760c34a8a413b8bea014453389cd191a14548028cc901f6112c55f411d86123082068c70122bd01a604a8069023a04ec068839b101e24f448d88af11ba22b443988ab2042001c2cc854b037201441c983a501660e1455f84a514c64a9483384b101924cdc0bd85b12aaa0c4c52f43858ebe203c02e839b037207cc802901b070a121422243a581a224f4003835f14850e4e1c980d18736203c48d88b50fd6217445590210b3206e43aa9409096613140f2822701f603442af8caa8277246c4559021000e0d7c2cc813b17e629bc114855121c6488209dc91b116a1fac42e88ab204216640dc875528120e7c25984c503ca0e1c11380fb025203442af8d3c823b02540288483127a299c04a806909061224069880f073606e402880070166427c3af89330b3e047409c8cc9191a2afc86584b510021f9c46e813b01f60e940cd86d32aaa14ac65783d90f410e960dc839b044e162c2bd82251ed2203c66489bb00ba47b41d29225243e32bc1ecc6bd22390e96407805d073606e4870413980a25454003411d81661d7c407805d03720144003900520361cfc201852b0da6545208bc2c90621026e2a881ef022e08a40dc810d01363dc42948e4881c307cc2224069812a17d448d88ab2042001c2cc81b900a204741d2893d00d203845248a5b20ce05ec1af8a430726427ca5c9555022604e4380859514bd0e4e49e88b081c32afc407893d123622bc46e88b50fd621744568873115640844548883000e16642a581b900a255cc1af8357135607ac83392a514a205ec06480e10272439460e90f72aaa16c460c831387b6193c2b995a907f504e63af880f00ba518c09c94b922be2f9209cc75f0736535c95387810e8a1b243e040e1819255cc0dc8c13189e31342d886b1122a10ac2c5886f26c226fc2af8c4a80d30e941cd880f127a047448d88ab204222a444185990372014400380e114b629b453181eb00d20c4c3ab913d02262984380855920e616e428b822701f645fa070c11d074a0f641cd880f01c207ac4f68a510272309c1848bf082730c4c44b40e1923622d43f588ad10e622ac8218661204222a444180070b32152c0dc820900a232244cb899b192612cc4f68bdf0272044c3839553253a1e340bd81890ae215b4aaa8203190a4d84070856310a20e4a09cc1b9033e217caaa8071190a04e41ed80d50d42321a1ecc93d123622ac821800707b2295452d959514d90f661be80070a96316462383130b4231321d2cc2913da0c245f9411d837207cc28a9005072a0174091811d0ed60e14059963121ca0e9449983d9203644cc242d0c308050f6648d88ab0cc2001c8758c12874b0e540f9876b070a1b5428a805d200a170427785590b5e1c441ec90bd0b1e1c7438a868c823b0e9408e43d98a2a017480285590b5e1c4483b411d872a28941ec811d14dd0f6612492d9130904761ec811d1852246c4559043000e1664306875119de4a7466d411d8a2a017480d9005024603ec2ac811d26e633121ecca25090a274c1ec8a6e890b33bc62d8c1f19b50f6680280fb0a2a017448d88ab208622a444180070372170427785590e221d04a59853d19a233bc62d83d909662b6c2424741a0f6143466283ad0e811b268af86bfa40e543209bd09f1266167c003854500a2215c8108661191a07ac9529067258e03240bd8c21197a457c380835f026e13f22fac0510bea3082350c55910be16b40388cbf0a1117d600380510a3f0c24a8a4489800e0144aa3448380a2338a228c91b116a21744559021000e0d7c2cc81b901a61d5486581fd098a05ec5ef95551909034606980d103f910be319827718061b22200c0f50b5a4c9a189c91b115640842cc906702f6001c8218051112644f4189811287fb074474243138e0242c216bc00713da0d5c5ed4241909619a20e4c00b11ad04de5f583ad2aaa208a067d07b1f7902567cf80cf000e025448d8987115640842cc8137142624b42284137812a04dc4c38007157e55fc6178a12826f014411c8ac500a20ff2067c095123622ac8108599019e) (q (ReplayFast.packedGroup 6 0x80c4f89105241e083c6888d071a361a6c2d180db097210b44808f8884070b242aa84ef0b56079c2dd800715aa2b3434d85a301b6080c3fd93df158e1d949448e330f02531c35b8fc503ea262a188d337059203d47089337059203d42aa85ab000e1754717831114ee29f434d84b9094e38cc53a8a79298e480435b83318d064912188d337059203d47178007157e130464c41fd83fa001c2448c4883fb07f416486f10aaa08243d280070622247c198831301a60cd435d8e811c2211a47d08f02866b001c6388c6f0aaa16ac2dd833508021d9462e90db27be06b43fd837d0712319a19ac5d5217238bc2638c6686631e9422585550b760b2406983310d763844231836f08010cc606982c9000e2afc19885d5217238bc2638c96866315542dd83308623001c56b8ad504620e3210fced9065a3c6a0fed363013505860b99324812b025434c869b1a250256695869d1a1d0216039813b000e026c2ae8095043e16ac25285d7126612840b08085172a2f045df8bb70316151438680db040e1a6c6584085827601cc04d8161012a087c252808512660b2400380f5266e07f46388d111a5256f434d8e3325861e04a429083296e0e9c70d83351c5107f62cf800703fa373455f9083062231a46358c5d03d611420fec2c901ea4cdc00386e71c5a07f41888c69075e319a0fecd05075e343a0b0c21f0b56157404a84a50bae128449982c9000e4d8c8ab954903fa06e40b091bb12564c940ed4161a6c61574aa480070b56175c2509157071e034c0b08d1b1a521b1c71a830105fe570a0b0c55d2a92001c2d585d70942455c55f831118d605846334311a1060c42252c007045608bc5ca8bc1147e464c5dd421f812a001c690872f043e3a9a1d3c2c9000e03d471b80d301b629da10fc00704562e545e08bc3207e2eea04ac55d000e025435d84a10f4a087c4f894eb074d121676d8e3505963c4210fc55d012a1e9416485a7000e121407a821f147e2edc5df80d30d3638cc3c094c7240242b471a8dcd0d8e2ee210fc21f0f4912162ae80950f4a1aec250800722ae55241d3c1fd043f420c10f438f94fe29e453a816114f907f65e08bb9176a05845df40958592001c115822f147e034c04a855d0456001c1178a3f172a16ec2ea8bbf066238bc0fe84c1176d0cc68e991bb08021d843b2877b064e43d20fece2f2172131c5da4095800e2f045ca85a7178616943a980950e122e4c3ba8387175e241c40181fd040605ec0f28331135e540437b837e871b455caa48acb10aa2b3a1b7c77b27d104ee1c6813a8663156428d90768277047419887a50ee204ec106431398e2483c52c421389de0e9a09dc007189212241b78073000e04ec28c8485157e2514003838f04260c4a09dc09b06de01cc003813b0909083e694920f14f904ee0038ca3157e15742d585bb03ce001c09d820f19324dbc189420fa2ae145a09dc73b09de0fb43278ea11096199c2f992b9035a06dc1928e99027623b4543820f070e4b621b7c09b00e6112c1b784899266079c00390c71945112e003848486df079c003836f128a2afc1098519071e112c64c8c231905112e00386b1192e326c26d844a871f153c327838f19050dbe277822f0aba16ac2dd80070eca129455f85190a2a326464b848901aa130426a836e8a33001c6514515898e0fb42ae85ab000e0df40e589471932035436144a58eca16ac35885d5094a145c0f380070a2a328a252c9ad0eca2a442524517800e325a28ac91f135a15744d08abf06fa06b441e88df22ce326a252c793032e4042248c64f248512260038c9926de326a242cab30907328c9078a5c80f7120c522807b14e9120e03b807517e9114625387bc889710c4b2a444583860d6c7ac42c19f3a0b021ecc18719950e960038c48873f1c1464c4393800e3262198c331071b001c624800706b6328a198c7a5066204721c2c4910a790cc604d833101650df627785bb07da131c32787e3155d0dbe1d38e2e86631dc410680072c62087c4998ca304561dc4106963100e62afc0038c4906231cec2cf8007031643ac3868891013e320c825864f127e0c4a10fc007194608ac2d5800700e62afc188821f0627326c6e68c96843f11fc02e86c70e7608ac0dc945b0aba175c2508007022646e41c38791121e40841898cf1043e44145384313800e07ac64b91572566326210fc22b0372001c6789157286233cc0bd87110b4603548e5821e862308ac0dc945b0aba001c624873b0b76533c08991b9070e0b5c0f587592356243c488884910fa04ec1b742d7800e320a0b0c73b0d8e05841ed856682c31cec2db864f110e0f6c924413b8a9e193c198874e8273001c60b411d800e327a089c0071341043e0038ca48167001c5cd40958e12025204dc007156502562d2901c80e7001c65340698d2e2b32003c10f000d0146380872710b624ca003c051061a01cc04a8007061a014603980510a32026c039891b115640842cc805100d228f4865884e813701cc02880958a320472028c05100e6246c45590210b32026c04a81e7182a502452d409b8612001e0038051261d02560348b9900a3026c0398069012a0144089838702720c2405990d302760b5c4c9816102f60c44520945d10cd0c4611a92391746076216bc0510f5504ee0898387013602cc869805100d204e418480731236) (ReplayFast.packedGroup 6 0x2122252c46f094929dead08bd0899f133c93c4a758b4e4aa2539c01b1ff51676253859c94e30a3c9404a6fa07a485a351c4470d4529b6195915494c7169c80a4a6180ae34fa52fc00721ad296e094805d24510f0e0dc9555032a066c91483c29117222c64f4a5595fa001c5e24a5394a2326250dcbbd000e2bd24dac57b21992526aef8a1a9117001c59847f983d6252208cc119136a14e411241c5898e01dc43e88730ff207144454a4b989243ac6514a498a6e14ac990468d8eae07ac3e1402b80561a32489c1d11225291603b94fa8fef07b459d45b596de001c68e456b9786001c57d455383ce06bc3fb443f87b612bc2da8553035e040c21f91af0e9215aa244c489169901960328fa48fd3241c3f4813e80c3155454580a500c201947d34a43a5ca094a3fbc5472216061c3fb4a41896a409a51fd14f02f60cd251ec983194528d60038b2492a72774003895294532eec0038af2944329c40038a28942b28fc0038a20941b2ed40038aec93f7289c4fbc00714b927c60818b9a93db53e47ac48a58386229465149e597fe02445c049d983ce2eba4eac5e925e501a60348ad8840713bc1014305860a4bba4e9c201075a1ffc44a850693a319445f04093a5d2024a4e7c80709c90e7e2d2839f14b927360038b289393001c58f49bf89b634d24ddc0072a7d26de1b0898292a3001c4a849af875a214c82190328897001c22549ad896a45f24cec99d130526ae25a95e6932b130434d8994933b0d844c4497b845625ea4cdc007165d26660038ae8932f001c513498b800e2ce24c4c0071525261e452906c930b034c0c382049307001c59a497b8aba48424bcc93316911b9638386e492d725ac7264977800e2bfa4b5c12f1c3d168630385a092c312f453b495b835e15348ca492f9cfa0d922b6c4690ad92006400892e92b3394c1658e4a925b24b46e54957805e27ea1d4c3a912b5251e0038a448c7f18fc21349459a52001c5bd44a39a96350c6a684a31aa124fe8dd81f8925f3cd46fa83f71e5511166988444925b37b41658dde925738847188dcb13f238b21d5cf0d05963b5a1d4c00713c906f60de95f686e30ea41d58370923b001c68b491b85d602d48ea49179b263fa46b240f5803a3d9407a49159dae38c41658f0c921b3b4478382cb1c55242e5468e1091af235c6eb49058012004c077442f8ce610ba0a9c15325bd0b8605c82e1253124061fb92c1288923fe78593431c5d23d6172929891e30fb427548ed829a3a8a474c1651d45237e0ac8ea291af38440978e42916328d40038a7c91370edc44bd37f10c1224e030890c910f0b2407748858af6294a37bc0570ded052e020851b083613a4053814b1bfd21fe710828b1b9521d66eb8e11026a3a7a438c57911d121be2bc91ea90bb15ec91b48598372089a42bcbfd000e2c22428cd25000e2dda427c2390445213611a8e268d8737b46fc82cf1b9517fe2ff83ab1fe21b0a424c155007a51b2423c33b1e750c8e9a2832290474ef4b1d82851bbd1f8e0ac8e268f271e4c3f182851dad203e76d82cd1e2120064008f2d07f237ca400c3f107e637da3e0c7c11e791fee6ef8df9059a37b23f3c7e71d9e0cbc73447e7865a0ce473847e3851a1e4a3bcc7791e6d1f4e7838ed1059a3c923e3ce5d1c0e0b4472547758eea3be23e0ced7059a3c323dece4b059a394a3c9cef705263b0a3c8cf371daa0b44717478d9da60b3478447799e160b3476a47759d860b34776476f908e32ea3acc1d7039e14f23aac5ad10951d4e78b8ed5066639d23a0c61f1f911cfe2e091188e77462c1134711ab9a0eea386c63d0a79165605685948e0b011c027847a8def00a404046f19b66367427d8d788dcf20fc00246cb87da1392364c62f0c663bda361c3a925b91ade1f683d28d4318cc365938e8d3b091c7ce868a8d1b071caf9466784a23cba2cac029025e16522fac61700760a1c02b83f32b9e4df22dbc055026604222d0c3f9109916569c187d301bd052e02f814a8a37106c28d42a380c60a8c0ab4571805202b4aea87c701bd15b60ae82e901e9145620d851482af00f40ab93aa8acf27dc41045518c4a0b9c75f451f806a3ecc1db414b8296029a28dc6350552452a28ac16309d5129631191f481bb02b409780dc81e70b240794489aade2d42228cb270897503459244459a6634e425c8d48874f28545658079154d0e9651c80d716d10e3e5db8697178508361068b1716c61a745be420d871e083434d8b66871f1a64937438d9c12384c27d8e1887134fa423086ba86fb17ac2fc86b4817f02fc229436f800e168c2d28d12840b167caa9889b112a201448182050ae24a7219ac55d037244ea189c1a3208a529a188c0391d45083e7518f771d01081e003813b1c2101ce03983a48407531c0d84073888a01ca0fec00717c104ee0698a5c810b156487e95170e3501ce08e8073027602143d285ab03ce001c0fe820303f624cc103855d062204b4882920f045e0c4c1078d071a22175c0c5869b0972255c26c842d1a350c460f38007266e0c441898c6f18d21a6c9b792c7098231ac40087e710fe237499d91e112c201c4a748c6686234cdc0f38007031608143fd87ff100222543f3887f11ba43ac6948a7f1a221a6c8f089cb12c2130499d8d0729de346a103c00715ae2ab41038acc840716ac0038311025a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52348b94ac18bde50ea55ec5250a660782325c0110c952ae62229346956f05546634ab185064d3c5bd865316b92aae0d181a7009a3112554c35919450ae615c8138954f0cac0394a9f8656285c87a8173153e068a552c2f505d9211e4238ed4953f2a7c50b4aa3976e001c5774a9f8396422a549cd0b1a06345c2568d2494d3004429e873f04363e42533c1fd15fd1cce310873294a7219c3d44a4bab1a56fc53d4a2785ca3eb2512c2e505324eea507c52b0a6e1094230842693db4b3c09c4963800e258a4f3c9e713410c26184813893cf001c4a649dba2e204e24e8c57925e126960088247252d1bf67ff94b70dfa1e1a185d345171658f4134402388d2242a00fc74b25890066185813880230044011801f00322694003942e938f162c2bd84db08e90bb617693350271270e90b948f06a104e609c8b0e90130b0c404430587320c124d7c40b082e14f2428c8510d3625824bece5b0e963982092c125094f2584253891d923a2daa4b0cd0d000e2d82092c4b1024a12f44afc00716bd212e2d7872310960f24316494b99ea001c5a0494993ce001c4af494396062c1458588551619249625a84af1a09248e4be80071295247e37086df1dce3c041438e009227039421a8f2691f32e040038ae6917f05942ea84ea86a70d4c1ab8b0a917b00e475a40cf8686033a38dc5ad0e3507a632981e9214d0446889849e80bb044402e84d7246522d67ef8e8d06a122262ac8fcb2632520c38d4879944e016453348779526016455e47c3a1ea41a450b431f811e521a160cf9d1fb600941bf831f05811d7604593988923241c481817b10ee21f4248475b86a205cc1a547218e4214e41f388d28e433e0424f858b0e751c2e090812721b11a8e26392848c971dac7ed83808c933fc43d045ff8b8601ca2f6c5cb141d151e2a38500862700fc18945e5803e004c005801b057d171e25884c9146114669818fd726010afe86982be8a1b434c3b585192462236a067c341019e14322e2c7212101146602e811b0a31165e25e86972b6622ac8109043229a1dcc380817b135e14322c9d479138e25222b0c67f0db514fe00a85968a3317b42ff43b3808200fc1a8411f89ba19b2086c3b30e1655ea04dc55910be1b4c997405980b2043408f85c301363d249d980fb000e1664a9b9631182e034c55f84c91385145e1a291368357066c4f6411f800e047c6534189800e292a08fc7892139043604d8059000e289452e409b800e026c64140d18302538a04dcabf0a32152c0f580590b32001c08681890136047c2e388ab20420344529818913ed03462cc85608137034400389330136312208fc4c90b66404448f8197023d0626086859300b1049625e84b113c257d4684410d8a32152c2cc8007021a56342e388ab204204940bd90b2824b016428c81251266043428b864f0b32152c003958d0b8e22b4439887d0372170c3d685af0311049628c810d0b320344003854b2b1a04920c4c55903ba077c9218912821b03440868518824b04942e3410d80b206e4114810d000e062449989a5134223e20c4c0070b3206242e28c968313001c092c8ab0cc243ac62440d1957e062402c81eb2a6e427c0d580d0823f248c25885b3023e29e40928f7a81a301640dc80d12aaa146400389d1000e14640c4805903720344aaa88b714ba30bc60b88af11ba22d43f588ab0cc23e5c0389537213e24cc3b883ed213a1d7c2f2870122be22dc45a87eb000e14fc64c45e5899255ec5f091df0d4604fa08fc4a1099212c42d9894314f2009408f8f7a8b6713244b040d181a205ec0c485190b32152c003958d14d1062602c85c3127a1eaa068cabf0a32016445f909f126613b484e875f01a20a0c2cc854b000e2a7cac685c7115a21f4455866110a622a419581eb06d6070c2e085c30b662a8c38092b72af606244fb8889182e095c1a494292af2006c00681ef0bca1f0c21587830b1d17961d080070eb61d7445e86490c9e192c4ed85e510f2204c21e80d52482249427580f11c3d22f61d0874f0e7a267c64b8365076222f2551c0d1000e2a7ca5c8c17185e297245fc0d10b3214642a58007153e56342e388ab208622fc53e8d2b1112414c60b8701297122fe00388bf182e52e4380911b194922fe0038c2f2b622a02068c5990a32152c0038a9f2b1a171c45788dd115a21cc43e909d00b2170c3368a910f5a427c3af893301a222fc3808c9714ba42545f048bf917e13ac79a48bf8b62488c3c340d18b32152c003958d0b8e22b4439887d14fa34145fe8889117e425460b80d11a1d2a7e28c8059000e08a49108a91217d04667dd81189523548ca528d048d7f1d143a18f610ebe457c3cd86be896712cc68c46a38dda19cc35141ab82f606aa4bfc249220506ae2cc8201035625fa3fcc66d0abe55c202cc0590945062e29587431059026e0c5911680b3170c04d80590a762a2484e409ba13a026ca9b8abf000e320c82388af11ba22ac81080510ebe0e6c00385990b8607ac3fc8201126605ec2d790bb20ee3f3c348852b12324a9c68586bd0dd12a26ad282f5114d27b612c83508a7f12fc99d43058a7e0c14453468d8b4a1a32489c559122524fea6f8c9e923702dc49f4571825e15c21b8c37125f522961ae88a48947441c4f64445888a128a0a3c1471235037601480dc822b04544824849853e) (ReplayFast.packedGroup 6 0x1df47fc4c6f8f0a11c45b24c6988420aac20f4c3ba9920ab25b5c6e30dc23d0a519c3f7288a00bc976492f925e30ea2e3ca330b8e12d45b54c6580725242519c5c7146502fe17992ef017d318e1468ef8984714cc29784f518453186294852d00dd31768ab929a8f7b1ef472e4c5b80723ae262cc2971bf1315e424946d00820bb24acc9591c0d314e94d888708e202dc7a98c518efa06c2627c625009609a2626cbd329b92c8e4e48b22989719b42d58b85022d311e234929a963f2c7c6294c43939201cc5914c3f939231220c5c7431ea2062a3e1c685119506860d0827880c3169c03045498eb61f0a25bc549096d2f962f48be48023091c0084a578656295a61ec32b0f8514361cb850c97b300bc5ec4c3b851a45d25c6c09d2871212e355884a80570cbc0154143828651ca12ac03b04a9051e02381469073092437c86028553156c41c414b8552052a539c4f514e525fe4bf8b8c98734ae47fb4c3788e601244434c2f9a0201dc5674c29834a0d3a613d1d10291309612385f10bf21a1453b4b5d96ba341a611c06f004930861a08b76983f3d4c5d74c1d942e43d40d38173260d0e9e23c8b41266901ee03d83a695af364c6d582cd1b11261e83690c9130e229456b4a199f4614fc50c4a9d86be0d7454e4c1b82ee0d3260cc6b108ed305e02c8b00982b19ec05882b698272b941c14a418a961d2c9fb931e91f7327c02c8b268fc31b7455f40a580b63142032c3ed025a070c3f0843109a21e3c052805f00c9029605291e7007a31ea3f0c1af00ee1f840038b6c8fc329043f08a87110623ea608c46109d529ee2328f8e896712fc2598a4a897f12fc53d8a7d89822afa25fc4bf097a29f2259cc110966470c2d9c5b31a1d12ce60184b314f9304655f8d0d2386300a606cad92b49302e0038b2c980312f4258895f1801300e6018d17096a29ea601c4c9096229e25aaca93000e2d52600d475096234225fec7a10f552fd61ab898286a7001c1a94bf3832e00925aec00716b926e632986ec8ad3061c4dc8f8b0ad12c7e02c8b1e97e300b41264b219642001c62e473b858e07cc39d4bef8c4a2b025acc675087644925aacb5516d612b45ac4b55898612c45aa45cda6ae17325f5c62504d12f9e186826897cb17c42198aec97c701644454bdf8c8a180a5edc243004a2c0c027847497b318241fb8a7097af0aec06342c9860e03e416f40ef859203ba58cc2c916312c561648b1486170b24185476f85921dba560c2c91fb90b061648ac082730b0409c4b0d961a04e22f2c5e502710afe15f81388d7f1afc09c4bd5859247c25e9c2c923352f4616490ee84070b24101401d85920072482c2c9120903d616480f492370b2448d4bcf859231825e6c2c920d50df6164837c810b0b240424bcb8592472234ec2c90d3902fe16480be841b0b241064bc985924a22200c2c90801097612e8138837f06fc09c47af8f5e04e233ec67d027106c616481b0978f30f409c460d8c1a04e255dcabb02712f1616491c4822b0b2408a4bc385923f4a5dec2c92c7d2ed6164933297630b248cf4baf85924a625d6c2c9237529ce1648a7281f30b2407c4bab859241c250eca1d02712e961648e7a8d730b2435c44538592114a2fdc5fb02712e8e1648c3a82b70b240ad4ba1859240324e2c2c913892e7e164900a973b0b249004b9985923afa32bc2c90cad2e5e164961097230b249964b8f859243f25c6c2c927ad2e2e913813897130b248164b81859234b25bfc2c924fd23be47781388d170b243454b7d85924af24c0c2c913012dee96c813896ef0b24a424b7185924b0a5b7c2c929692da6164922e96cf0b24a1f4b6385924eda5b0c2c9249d2d7e164932a84cf0b241334b5785924afa5a6c2c91f592d061648faa8f630b243d84b399ef204e2564cac902711aa635481388d4f1a9c09c42eb85d604e2173c2e7027109b6164826c85cb0b9409c42e985d204e2076c0ed02710b6e16d813885bf0b7c09c42dd85ba04e215ec2bd02710aee15d813881cf039c09c425784ae04e2134c2c904d10996164826481ef0b2407b42c785920b1a357c6af02711ab6356813884c3098409c425f84be04e235ac2c90d690c3e1878138966b457c09c46b18d6204e2599cb71000e347a075c0eb02712ca6b18813881df24140778ae501720e02102c17b040907760dc86d303ba1d740ca8a5b2c86009258dc93316e22dcc3278b56963305548774b178b561e1a58ac4231632469c3d64b138e963cf2588c0391d0d1b9e7e686e690134ec4129401180222022160c01105812c3e008941e8e170044385472180221c82586c0112c41026e008809a857f004415f46bf80221afa1e1c0110785024e008809281eb004407a469d80221a7239fc0110e7d1cee008873a826f004409b471580221c520dfc011037d20e60088838961300448f6467d802219f2267c011099d2c0e008911495fb004491540e180220382043c011010d2bee008950c95eb00448c548ef802223ba41ec0111079236e00888da95e70044afd4aef8022535a45dc01111752bb600891d695cf00449ae4ae580223f6a571c01124f52b86008926895bf00448954adb8022436256cc01121511da6008876895ab00447ce48d38022234a565c0111ec92b260088f608c070044301402580220092563cdf50dc237da562d1832116)) (q (ReplayFast.packedGroup 6 0xfdc46288c710c61f2ca2280d70ded1bc68918ca28cd70284156457d84620c4228fcf3d13f23cba278ce751dea396479d8ed51c0a3ce2271ced71e5a3d0473b8e3f2c0911160ae929a868f27c464d41479b2e36241998d788203017c01240c785d6040406382a502aa582c47a40c78202051c0ac82e51362031c27782eb1f7216142ba83472c462d5c94d8787087a36ac6ce8d5b1b4a147c6d9874b11cd0d1e08089b11aee0d1c27782eb1f7236746ad8d6d1b4a0fdc56e41478202031c27782eb1f72160c29785750a4a138c23985d709e2051c9a084451b0113c608082e5018e0d1c2c284ef0aea2d5c3c3876f1b55138e55e810109de13d40ae9039028f04041728047018e0d1c55e84ef15363e846324101818e0d1c27782eb1f72160c2ba847b197604040a384e30baa13bc58d8d8489c70bac153866c828f031c1a384ef0b0615d41758fb908f632ec297810109c6149429885330afa13ac81191f7093d04060808d691ade11046b540c78aea149433586f1018e2e640a385d6818f14c417386f1189e0a6402585510486161456884f1018e0bf41808b328de315446b689008cd71bc42a8834709de0bac7dc866b0e320a5c48081c71afa0fdc4ab8c0510c20a647e68e931ab124062a89623068e13bc54d47198aa2356a335c5511ab61bc46d285512c460b9c1a384ef05d63ee42c18575054e26c4335811717862a6c23a81c702ca35d2378c55105ce1a441a384ef05d63ee46278b7716ae0a9c19583410f5a1dc437889011b82357c6e48d99005e1bcc38c8cd3157e35045204901868e13bc1758fb912021d2c6e283f719591bc61a384ef084b24cc5b9414785ce189417585830a5e11a40ae8147173a583a1a3c425167e0d1a212c425167e0b9c27782eb1f72160c2ba8b7508ea2e9c3784b759afe2cfc21285512c46322259fc4250aa213bc27a804b167e2dd45ccc2e7189e0a6415382830aa213bc1758fb91aee056494d81c3087a36746ad8da51b1e015c5194b3f884a0b9c62782990096154412184f1018e0c0459f4b75957a069259fc243084a154402582e7189e0a6427880c705fa14c4212824300962b442c28b338f42366c2c384f50a662bf45d940c78b0e160c06344f185320a9c297853109e20bd43224ad185ce2ddc1a085870b0a4ed49e440c7818e308a55acbb105c910962128daa952f0c24a5f44258b0615d427782eb1f72109423d8d9d1aca111c537c3931655294e54b8007159924063a58d6091cf0fdc48086991a8d109617289b109de0bac7dc834716ae36ac6ce8da51b661d2c28f84251ab60fdc2ef8c090532363a28fc297051a356c4248d8e868f26c427782eb1f721bc46ce8da52986588c6ad8d6d07ee2ad2175c34705d62d3402784ef242e18ac121858709ea14bc2928a6f144e2cfc16d8eab0826147c17d82f9278a564c9d4451f8b0e147c18095931845147e297853116650d1e1a3877105d613bc90b852f0a4a0a9c1528a52868f0d1c28f88e705d5147e1758411167d0d1e2978525068e109c175862b17320bac59f83478a3e0bac209853316ea0d1c7cb82eb09de485c26d84dd15a12dd627782eb0c56562a59fc4ef242e160c29785750a4a29bc172847891cf0a9c5a6451f8a3e56741a082eb0a66239c5a6955516ea2cfa607c231259608ca5bac2eb09de161429785750a4a29bc3c34b3f99d654a465248e78a3e567427782eb242e161459a825711cd147e175851f09de14bc2928a6f1b55147e2c285750d221e1c27782eb242e18ac29785250a3e2e3c59f8b9914a73214213451f8d22147a4d4c3091f95147e2c285750f0e13bc17592170b060b9416d87af0f5910966d18d7e85d7109417583ed05ca0b6c1738d931b5636746b2860f015e111c1c9851e91cf297c652442591ce26a41a083470a5e149459f84250aa2149429788e713520d1c1a08b3f084a0a941758a531b560b3c6ce8db31b4a364c223874b05de303c1468d8e967f187c4bf4a539aca0bac297852513622cfa4d4c53313523e5c292852f084232246bf49a98aa2294c3148b9914a618a41f68d9d1b560b946198d651b2626a40578e4694a7294c175852f0a4a26c41728b3f884a055494d4b338c8a4f12529c6f109de15d4292852f191a10842128b3305d632ec250861f0c8e090c2c284f30a62322c64887871afe059453280d516ea371c59f85d514a532461538c9099170a9c6458c9196ce0b9a645cc8b1add32362a88c8c991713bc64586f11975323617584ef0de232ec6d58c8b9d923592473c4ef09ea4834175852f0a4a239c2108d7f02ca322464585d50469322e2c385830a66076c27381291c06519a644c16523d1239e29785251c72107c0b188e723d235fa473c0410b0e2d7c16d858311ce090c27a808d004a031c18085850a620bf452d82bf0f4232065d98d9a91cf14bc29289b105ca2d7c21242eb99020bac26e85830a5e15d429288e708f632242a8842499130a9c08b48e79902239c1758c8109ba14bc2928425190f0a9408b4c8589b61eb2640c2eb09b6160c2ba82e508f61ac43d64ad1847235fa175c5830a5e15d4292847308ea108420f8b6305d52a6e568800715352ab64e48aac98ff39bc1658e68945f12f42648a2e98fb05dc0b8834c98372b9405e8ae7183607e263cc19f1f0d246e48d8ff898ef31bc7e281b11196) (q (ReplayFast.packedGroup 6 0x128c4538399041a14ec17991b481fb03f402880070ed616fc1828a1515422f042b580d3130a28a47088555080103f63d1805184720c1405989fb00a2001c569859903ce204455f405180a2001c49f8d2680a306bc0f389fb01a616642a6805103fe406446487ff02664a2a028c9fb01a6001c1b58789030a01444c6898f01f901464fd80d30f5a1dac0c3817b0472001c4bc80510b5e42ec7e7850f2916292c6088e1481fb15340038a8312b642340be818301fa03fc1c8469d9ffe0ddc1bc8a7a8cef14c45b945639b1236746b88db123fe363a27cc14502aa3182132c15904ca0c5e14c811684cb056401782651dee015c33b8f410c260c5c0e181c71cee2f2c94d8c2b087a13dc3888270862f099477b86771e82184c02b8159005e01c41d68da51b4e0cac34e834117964a6c1708f19016e10f478686f304e22084412847d10c621147ea8317076e0eec1b483651e4620041fa84f9000e158c40690c50baa1e645bc469d84ca3bdc33b8f4100ae056401783ad065639dc27d869d03264dfc3f6469d84ca0d3494d8931126519de1958b57068639dc78c802b838e1d9c3f688430056001c1b24265808e4ad45d88265160e09b45c782831e8217ac3028b5f053237dc34e867716c2396a657c33d24d519de796869d1dee015c01783a11f423bdc11e8f3d1e1a19dc0588caf05fe3cfc364938310423efc3d9886d182a05a4379836b064e3c62657cf0d01623cf433b823d270220847df87b3056e05a41b5832711d51a760ac8ea08bf3186c34e883906fd0d4e87a8352858f0ca42fc82c6995b15647cc883c995710cc7a646cf8d9e4e72650cad9112532560d681de8e371c243b941a383461c6c0d44c938c7a52c2080c03d016a0402648c155022d32362f985eb15be2cd2645c52b249532260168e591b863bd25b4c46300922da2642c5d5041d319687a8c4298674fd41184c29942e310a60fc6211811305e0698e3298131a1435a4b178aba0782300cb1727d2188c2dd84ef0b4e18047e28fa911961bee18489868c0317549f49501009a2c5c11885550b4e13bc2dd904503e6085c10c81f1181217cc30085f906e22b6c36d82c904f601ac37d9366981354049f4804d046241140089344980b138426f83d297f34c145bd4bdd97f205940e581cf0a7614e429a85330a5a00641869613180a10845a68a1706a227244118bdc980b2fe4601c30d0cd92fe61868165039e14e47da8bf902ca073c29c8fb5045e300c6028a5f15222a4c79a4c05a80a1eaa601c94514be349c5ff84c30ca63cd25fcca5f192d2f8e5f1845097e74dc45f28f4e97c300ecb0047238e3a1c8c3014bdfa6a22d025dbceb91d62376c4fc8e8e974f485c8ab8fb8926316b44984b998b1a16042c3857b06ee03e25c3c0b923492dd60ce85590eb912c62588bf88def182437b4b738a5e13cc5ef428d9bc60a4c1464b3f98062afa599c0c7183d2bae21e89f893b304b408b47f78fee07ac4ec47f78fee2baa597c3091fbd06760ce8bf2960f011c30f826c9437286c25e8aa2870b1b6c2de83850b1d2bfe1c38648853b0a74b0a4abd8b8e2afa4f2cbf5164d266618482968cdf19bc830866f01222d74329899913c900460f98395246200441c045a38952168a2e3c5c7000e300a55ccaf515f91bde1fb86310dee197254bc2ed16ae2a5a544c02501862e1a4cbc01509ea05bc321496597f6001c58349398492003c0108c28926f3c4c1658e36924b3dbc37e48ef88d22d92368c53b0a562f445e581de8bcb3b747898efd1bfa3ca471b43cd872e434c12d83411fe22af41bd420d872e434c36a95a50da20f344b2883905ea0dea04ac095000e08321e6c8ef0bca17542e985d1072e1e8cad286d1068e1dac2df811705ea096c1c085870b160f34a6386b9176a4f321e6c3810b16434c176929b079a03ba477c30d11dd23ce4998b2e91df179411789868bcb5694ad38347072e434c3d6813715de179408b82f502be05940ac92ff1ede2f34312862308462ae22f2c30d151208d21f5cb55157d0d1e00c839716f60c7486983471fe21b643b586d50b7e23cc184860d05721af41f58983132e17940038ae9157e2bfc49b8b2c8bcb001c55f84b516590fae1c08587046a08c42ae806b0baa292412f85e521a648c449c853d07d623bc8908fee87d719b41f58893124924e629c81cf12722492561ca7f1a3612d44a24a4994ba326c25a8abe924b1e2c5f048f38f360d1a241c9251a32131c680434795860e5c00c876b0c1a08d411885d509060ae41c0858b249a14dc24b83471936328c29b852b072e1dac91886d506122f844798c9711de2924334842695870c2452f4483932e1dac3068483142928ee587947f0049272e115855d03b921ee80d875d1ee2236a3f8c2c70031168e2d180d51476272c0bd887b158503c60bd8045236203c421e88b90fe113fe02084fe94574cdc5154b1b9cba110472b468b8eca1a2a585cd0902062eda56ec58d01f128ae51580d716892b4611a890a9333001c585495192a2266255ec247058a3032554c799060d2a6e96b82f124b529068a0872e93e30a3c73f490185e60bb2407c80f1e85239e0ec8986918b08d4107476f8472083a38ccbb31d350d4e1a58c3e852f0d4c5548be0815308d460b8bfa80f702a403d8df4851b0a3414b8ddc83af075c0e786428def) (ReplayFast.packedGroup 6 0x1fcc44f865b07da0fc48ee8f2f0386189c1ea84f7031d001604280050556204c08b8202806705f41718df900be3b64042803f00663cf41e688130556029c08b84190ccd0f360198f3d05c637e40be8ed91f9a001418182731df1001641f8fcd02fa021478782f905563be408b8004806705f41718df908063cdc76c86470c1618bc3708033103a227c32c865b16260f347a240339db2093c12980330cae38ca201c05f1db2087c19c89e71cf200fc0b989a502020bb21e6c3ed07e2235479742039db209448bc824d1e5e3cf49f683390832080a171c17d1db201c401682e305f23be44118633143e185c30a8f2f1e8a0e44126832b043e0ce47f18e7887233b64182c8131f9a09ca171cf3702fa0bcc76c817d05f23be4143802d1e1e0bb405a82e300fb4e3c41387cb0cf6015c041807d095e131c35042a386720a8a171c085038e0a8e5e58e788513512411c420d9366094479e88c31e5d0616a24823482fb061472e8ed9010a08346fc803d05c60b7478785d9105e205c3db83051e6e05f41448ef9054651bc79e84130c163cbc149803b1bc105f6141829f02f90a269c1828906e63cf2182c20d1bf2061417182dd1e1e39742ec8833114227bc79e882f0f6e3b649cf8e5d1df20a149c142e38d7a08346fc8185007a39740428c9105c60a0c14f82ab1e6e591477c81e30cf63e8478742e3841a37e40c28e5d1db2021494d8b91192210f47978283053e00ec30b8ef927064e5c410832b0672087c4318e7902c213dc49d420d830a397476c808500aa00b41718117175a4a6c141843d060a08345c88f3d1e5e182c31783f714665114434881b118e58041aac35b0cb9083614182a11df24e0c410881510c6230c1068f2f1cf2185c49d804504a613dc82a43059cba1af40428f372b0604cc2408a79000e28c2171c2dd1e1e02c42ec882f1062205c3ee89b31e7a0a441288f2f11863cdc12cc4810b6d083614182a111863be479781af867247e20c2ce5d1db238cc17681af030a37e402a812f015a02141778ef9050e4e0c41387cb0fba27d408381c30412081e1188ea2830b06141558372830b0bb476c8f3d040e0a240c2420785da0bbc1038f2f07423b6479e860b1c6600cc056823b1df2016c9c1939710420cac3d9816927da4c6c10f42079db23cf43058e3300660bb414982071bf206140978ed90526182c0198a61272e37c473c93ed07da2352103ced9010a010c209946f1df24e5c19c93ed0407235473c41e59432291a0d7ce5d1c663cdc09880ad05de3be41428cd4830b0bbc77c418387e6110c9b295d4810b06bc4768e5d11be021417682ef1df20bd47a18ed91c6602b4096828719aa060a042c183010a37e4250818511be38cc4768e5d00320c345a68f2f08ee110c1f98bf7000e15c20c2c185035f02146fc4185830a3cf414e828b1df106160388c58830723a479b417da7063be209dc4190cd903be0038b5281370fb41fb83d31e5d02160af8ea280a301440be855d022e021404d901b0ed60e5c17a82f32b4a14ec29b86d313e6236a04dc0ef000e05f4652809b010a091c08b818300a20b0c17a82f32b4a14dc3a189f3027634843978f451c6e1a6406988b0827715740ce85a71059026e042818302fa03bc00382e301362d9460f8c09218204ea04dc05101de05f4042809b0aba4f3408b86850ed62eac1cb82ef269621ea04dcc1f231d021608b818300a205f42ae80ef0ed616fc0c285a7010a0bb4a6382c106fa080c1cb886703ea07dc4b9853b013502162d38085033e07920c2c117030601440be855d01de001c0c282ed018e06bc1038d211e263d141678e36840f045c0c1818505da03bc0be80510aba031c0d79081079a079608b82a50aba077c0ec853b041906be121876b0b7e5254397862912d22d5c12c8ad91322304a0c2c0ef1702060c0778007030a04ee690813b1c6d061608b818300a205f42ae80ef000e16fc0d5908113ce06141d6954b08c2116c2d4930d209224cc10684cf0142322c2cf853b0a621cdc0ef8647054e2e8c0bd934703ca2b0c2a29263119a1c1c0698a80830b045c02889e70356060c0be80ef0aba1dac1cb86d516ca192c1c0837b037609ec04589c703be537461082ac830701440be855d01de1dac2df8bad120a4a6c2008183022e0e5c46d85d5009206141c0888506fa2e040d58972830b2eb41cb876b120a236c005805105ea1b44ad241838b7e01440be855d0ed610040778007022e0e5c43d8d212a6105f607787ac81ff0144003913f11f503be3d18051000e1dac2df80ef253616c407f82351afe2ef45da8baf17a248ecad295a7167e0bd47138c471d3d03fe94d801d175a4ecc5008403026e5052077c7a301de03f697a93b281df1e8c11a820680a301443d180fd041208c4028800701de16a4515929b1c2103be07e8051000e1dac2df80ef0a4a15544bc8ca503ce082407f80d304620d547088805176a3d4c443890900923994ad18abe81ff001c5098a7f216a2a02077c0fd041208c4028800701de284c53f80ff06b62962077c0fd00a21dac1cb90d301dd03fe2eb84a1000e284c53f8a8111621a64a2486e516ca23bc2308a651c224fa44a08c1f151903be104823101a603bc04a929b16ca385a077c0d3041208c4003954922ae384448280ef26f200f47218dd7020630ba07ec0fd0462)))) (q (q (ReplayFast.packedGroup 6 0x2140028df900a6045c04d82a70065026e04280051bf2014c08b80031df20a2c02b80011e860bd4787823d1b5636bc76c82ad005a18d417f83011cba02c409993811e6e208441388c3102a3cbc4eb83a10c2e3d143dd95ff0c3605a41958339043e3ebc4f38e7925fe2b545da405380063be4145805705ca3b641388821102a2fc4128832b27da0ce410f8f2f1cf214140b04033a53600146fc80031df200047a1843d0602397428f813308c63cda002c0031df2001417280011e860bd478783011cba3b6414282751f824fb419c821f06d63ffc73c4005800a3cdc75180011e860bd478780031df202146d48dad1b5636bc08b82ff06020a0c15282ab1e4a397476c8f3d00b602c4305863104ee209c41487dd113e2afc25a84c9098e042c1d1865d04162c4c3a68749113a3d1447e877300661b6466487a3199d00ce3d587a50ba21dec7a98bd0800b01c40648001094204fc3f588e30dd22afa001c00105f63d0a000c00100a60014042831680033be40298085022e037404d8df900023cdc0198005054e3cf47ae83f901c639740f18cd50bb6000c53840e380023cdc04d8df9000a0a9c79e83f901ba038c6f88e3281c7014c00280dd013637e40008f37054e3d7479e8bd91e5e013c5cf40dd813637e402980011e6e001409a81331c6639740238b9e8153071c03e409b80a600140428c8680a700cc00280531c66026c16d80f31e1e19ec05782b505f220bc9c88ef88137014c71980011e6e00cc00286bd010a397405684810262029477c809b1bf20154b0182068137090c020829b03c9014e172800480030014042800105b6014c6438df880a73a8c002800105de3be416d8085022e0a9c79e80531e5e2da4027862b1c66037404d80a881bb001400082db010a014c7978b691c660bbc77c8033087a0bcc72e812f13ee1652054c2f31be204bc72e4053800a000416d8085022e0a9c79e82ef1df22bac002800105b6021408b82a71e7a0bbc77c84a10066090c35e95131c661bdc58994491e8a22fc27387ab0c520bcc17883df2bda2b64a344001894200cc0028f0f1d46000415282a7053237e479e8ef90d92015c029938f104e20a43e5889f01520374797860907ee197499e8b131cf22d5c7a240dd80660014042804f0c562e3c468809b267a39e40cf8288815300147878001054a37e414c8ef900664e3c41387cb10423efc02982a70d9219ec042843d0a3e2e3c2318e33015e0adc05482fd1cba04bc39489f50412070c2be40a9865600cc9c78825108a0014a21834306823d1473c8b13038e0da2000cea30cf600cc0028085022e0b9471980af0baa0ad441788310f6e1f5406e8df90002052c21e80e3000e02a20a5cea3010a03746fc867b000a045c1728e33015e0ad441988a10baa14542738f3d08fe18bc36681078f121eaa000c033010a0004018803526fa39e47978ef908264e6a06ec67b000a021408b82e51c6602bc15a88310faa00cc0298ef905f23974097894701b9014e019800505ca28240578e3280670014141808502fa01040198e5d04863a8c0c2810700a6016c0518ef9039e0bdc469410780663974002828302fa055c719810702623cdc7518085022e0b6c78785d910621f7405681850412042c23f81d70082090c042823909ce13a40e7814b011a234c79e82f718c5075e0198e5d000a0a0c0be81571c66041c0989448830b00cc72e8005050605f40ab8e33020e04c475180850309041e7518283010a05f408b80331cba001416d8f0f0bb220c43ee81571c6602b40eb9603020e1204104818483af00cc72e8005050602140be8ea3008236ac6d7805300b6028c0eb8ef882fb0014106817d040f0b6c787417d800a0a0c0198e5d02fa08346fc8e33005204bc02a808501621764b01882f106211fc24087c90faa1f7479b8e1d020e10f410484e507da01fc0e18206841b0a0c0428116831f49b41344033800a00cc0c78283010a045c6fc82f91df2015c0798e3305e63c3c33d80af056a080e69b882e831f0a0c0bec085022e0b92019c283000a00cc0abcc9105c900ce17c8e33000a00cc1418085022e0b6c78780af1e6e0104a4b805f014e157c1f68dab1b5e4e1c4178fb118c63cf420c8f2f006a110c1db86131d463d140e7803da5722cba019c2f9000a0a0c042805f0082029c20d8c631e79001676c817d000a00f40198df900be2404141815705263cf2019c2870065056e0ad8bad218a0de47d740f38c6600ca01eced9007a37e4016800502fa021417c82f31df20bb49c780b51042205410680f31e5e185c151825281e7118c0248bd4807b05f402f8005007a3cf41558157120100f60be8403000a3b64042818f022e0a7c1798ef905da09cc05a803d01e62084231881517c23cba0c7ced90c1605f4201824f10260be41798ef90dce3c3a002c17d1db20014142803385f23be2002c17d05c637e4201805f1db202140198e79006e00140c7820304a6185c797841900860aac053420382fa0c0c1c88ef8831f001476c80331cf200dc0be82e31bf2100c02f8f370d7a021479e96450c1618bcb008c3f103220741a887f3113e196c1f683f11e5e010c31383d523ce269427b81c302d2063a002ced9006639e401b89e702fa0b8c6fc84031e6e1af404282ed007a04040b480051e7a5914305862f2c0230fc40c881d06a2) (ReplayFast.packedGroup 6 0x560a080c6b1006e0bb40758101073a1fdc17f80eb01921e8c2598b9b14ba0e1cab189a682030bb4064800702022be41af830911f1040655f8007070e04040818a3706be0c24511410383da001c0818309160a0d7c5b64103896a1722080ca21167a12d408189ad29e903c601b80310d620bb40788101028e4efa080c101028f1e8c1ce41018f561d7c59a8147187d03c61c3803700621ac417680eb019216c4078817f0f560cd4080803101e200dc04d832125d505fe3d1875f163e2cd40a3d18d25d503c62e0803700621ac417680eb05fa086407887a30ebe1e7c58f8b35231a125455f81470b8e43143a940f18d620bb41c38037006203ac06485b10f5608ac0788101957e2c8c4e48a5916422ab40f58c7518e246ac4878911204231544999011038a319a078c7ab0456307401ed18d0fcd00de35882ed020200dc01e89db0e4e1d9407680eb0d6248c41bd82bf0702161c2c581f31866027c28b9235110900f601b86b105da03ac0788031007a229c19a87aa807b276c08087270d620bb4076817f063609245868517246a16c43b2883d006e4e249df809f0ba611cc55f82ff0b0600f4b22417f820200c41a441619bca247c3c5403793b6040439380310d620bb4076843d0ee2279c1a4831b161a0d24740832b02c2095401b8283050a261c0ec851700c648d47454161903a1efc00089eb1d2100de12690af006e399a080c999187d03c6594823081c745cc61f409f8baa4efa042ce770dc60002018c0e30062276c0f9817e8063021435880e305da00c404f8b1f010a038c35882ed01da00c40d489e71fea16c437e809f0ab2212c87a871d01e21d7c7f8839b2b5a03ce56c92a681e3021435882ed0062038c3d5809f93ce03b4aeb8ff50352039c2d88c3f04564c3422c93f516ea29b2042c0e300621ac417680f113ce03b404f808513b603ca04fc6b10f462afc58685c102f616c42ae822b12f64c340cf87cf0eba455c02980710202018c250866d070e42945278587224e224c3808737013e001c7428942813f027c5ae894b084a2ffc68d8d2f0a8607a204fca91013e2d245808b3b16a22d1c5a1854503d1027e499859f013d03c60bd81610e021c9c44588b911e5038e35882ed01d6038c11a80f1166a276c3af80dc81e31ac4176803113ce2c3407580e3046a03b404281bb01e206a4aeb855910961c740c285bf0ebe3fc4ad68ca103c1061607187aa81e31ac417680ed0062021438089e7161a03ac07182350e4a1c7c1a2962711aa0c249c486b105da00c44f38b0d01d6038c11a817b01ce10f433687ab0ebe27b47f886bf287a57acad695b516e63a1486280f082c3469c59a40e380621ac417680ed0b6216ec07189db010a15740b084631fc2235498683450396074492d8587187206141228b2f0cd6065a0c2c0e7165e2c720b0c6b101c6276c0b085d5110a05fea46925a82c31ac489c82ed01da00c407189db010a455c0b09325068a496c0bf8b0d048a53340c28f7f032f0a3449141858d620bb407680eb0612029a0bfc58713b61c948ab855d0f462afc2dd81bb0eba53240f088491d0a05f60fe894282c31ac417685b10062052c22c80ed01c6276c04287650b76427c61f89c113ce2b940b0808b1589058635882ed01da00c407189db010a1d942d889e7107a2c5a079c0f30695038e07187a301b9038e07182491ffe03ce646832281c700c435882ed01ce57ac18480eb046203cc992855d03a21e8c55f817b01922f1c1a5871f02c2038c336817d149a250a0bec6b105da03b4073828d0ef6091417d93a92b5a180a071c55d0f4616ec2d884db22861dec22e858f0a5e3ed49b4839d1766038a0b0c701000e24cc3fb859f03fe1ffc44a85010a06150c2a283ad228a2d72079c55d03a2072c35887a30b862afc2dd80e701d616c4277909f187e279c37e90f5161a2fcc391827f24b24ae414689bf01e5052e35d930d2071038e6de8db70dbe36ea018c6b105da03ac01885c30f46038c268913900a605bc0b8959711aa052c38981291c05052e0b98231032a3192079c0731285038e0718171004213d401885bb17ca1ac43d1817324b60bb407585b1061203cc115898681e716ec0b7817109ea00541189379073a15744cb83070db6310438640e380621e8c0b8817324b6026c06e403182e205cc92d84f50d620bb407680eb0b6210f43d585bf0ebe2cd42e790c50b1e1174071823500621c040b7801502f60c2407880f305021d14a1e40f3851a19b47ca898681e3215c4b285c711723a0c8ae8eac806308d438085bf02de13d400a8309014600c45368997032a065c01e8b2313923a140788bfa81c70c240b8802125c60e6c11c8859157e06540cb83010bda591206ec39d0e31026e0de82fd25d102164b881a480f70c2403d405389a210c4a0395490602301a019c96313d100c601f81d50145001602d842e800738841678eec8003000404289fa800300047a1803300a6001471980031df200047a18131025e3cdc6fc809b05b60a9428d8f3d05fe318c0008f430a363cf43188f0f008202b402d823d0bba3f6413b884311ca176c2f185e11042209c7df92af06d6510c13590931cf23d1401887bb0e960cf438b817f06d1026e0008aa51e85014e00280011e86021408b80531bf20a945524053800a38cc0008f43025e00ce1808e5c800b)) (q (ReplayFast.packedGroup 6 0x654045ca73069d019601886ab033e005401187810f560194042c117122e4e2456888a70736242c11c81b903561d6ca1489e7161207440e983c304f630ea032c0230f5600c43be87810d561a940cf9389002a11a40328235003a35fc09b891a80cb1eac1cd95fd022e4e2400e818709e6314c0d58239157a3a7a011c031002a008c2d880310efa01943d18781033e022c04283b306961d6c0f485d7045618040d2408581160214018877d00ca1e8c3c080f50b1607bc63d804d12f60694300838881eb00c43be8065002a02149a389170f4616c486780f505fa0bfc242897b030a26742444185800e06f452e40f58f4600c400a8085122e1df42d890cf00ca03d49a3890d08a2001c52440f583e60e541c0408b80621e041a8819e810b00542d880310efa01943c0819f27122eb41a88bb5029608ac6bb406583c200c43c086ab033e4e24195801500ca11bc0428c7709e6045c1418351008a2d8407a827d0ac5021601880650efa1e040cf9389002a16c42c3819680cb1e8c018877d0f021aac352819f271200542d88917022e075c87d80650b1607d4042855d0356279c1a58025063a09ec0dd808b055230ea042c015122e30cc48540658b62067c9c480310efa005448b87a303ae43ec08b80850f021aac3528a7b278e0e0492d934705fa0c6c18e82a90e2a061400a8117033e0d440f283e913e625741b08abf14d62ea40328cb283d315742aa8a0283cb00940cd8231121507863d180310efa00540f082ff03ca162c1c081d683cb078400a80850f460bfc4868117122e00c435286db0bee17cc3be819f271216c42c781e508c24d1c0eb923103ee0aa44a8818483cb00540f08c7b03c7175448541e18f4600c43be81e10b0e0bfc1c08c8083c300540cf938900621df43c085b1032f2ed41a84085810a00c40cf80150dae065c0f083011f4907869c4877d175a1e8c3c086a50b6214a429c85370a5e0e147a98bb5069e07e418e80f4832f496426884310f4600c43be819f002a245c08b830105fe126429485392a92075c61992310da6236a042c4d100621df4355819f271200542d8962d2386501c39a85d30a7214bc1f28493299204840429347090a2454052c6e1157d02169c48bad176a07e437a80f48063067c00a82ed010a00c405287a322724964024819703c22d84b1641e185fe1f4c5d987652462236a0cbc4d10e2604a400e82ff06e1029600a808500621eac36c884d123214dc94a408585da067c00a85b1010a1eac3af87870e4a1c7c05287e3109902969c48ad705da3d4c3d58031073602943e941879fe203ca052c01d110e3fc457f95ad0ac9021600a8ad705da067c9c485b103c2078c55f80a502b21754115811714ba00745d68779090612d40cb8b47159e1e1c83a8933030e1d8c3b0903915c602120f1c1e1002a00c452e811705da24140f193790f7a389c2ea8779090604cc05087fa83c30bb400a87e303c21e8c55f8007002a2b5c176819f271216c448293790f7a078c2ae8e270baa1de40f2877b1ea62ed458c8887243a1fec0248133084228e45188a2d10aa28da0f2c5b10f0e3dbc3b0934483c708c471341e1814a08ac4ce41978b621c7c3bd8f53032e10cc15441d797660e7448641d5ab2e156c31f86da837b24b40998958833f30fc01e87ab0b862a9c4f241978b823d4c61b4185890629720bec0010eea27e43c640238baa008a052ce27002900f600a803d1c4e1e048458c3e807b1e8c05288a7007a05641768b1f0f0230f201ec03d01e31e8c11c403d814a229c3d1875f13ce2c7c1cd803d0d4a1aac3c08ad921ea1e8419083011ed100f605280150452229c3d18b1f0ebe16fc2d882ed15ae1e1c5da803c814b1e8c052823481bb0bf495340a5987e0c3414b403792b224b42b884811c4a388405880a480631f8c176402182be242a00ac6b105da00c401b80f1002a1e8c3af8b3500424efc06e803d163d037602983a900b22532029c75f166a1c7c39286bf0c91008635882ed006200dc07880150ebe2cd40298725285213d401080dd0b7e039c1a491bd17ca2b64ab38afa81c70b5c59240dda5d250a2029c03101c5005607880370d620bb407689e7002a024c06e40158062005435880f105da03ac02982350b86040e1a88c2880a71ac489387ab0442170c1a88c1d1885005618481030f561c949c486b105da03ac3bd80f1006e00c407389e7069205f4295853b0a623fac00a87cf03be46f42e78be526d620e431e8306802b014c01b803102060d240be87ab0e3e1ac417680eb157e175400a823082ff05fc5a78363152905fe0038a9c802b3fac1948c93264600543899165191605fa0bec0310f5605f419a898682fb00c408183490f564e2435882ed006e014c4f3871f0e4a1dec07680eb0b62174c118883d03be0ca4abc81770a7e14f45f283e11071014e01887ab0d620bb40758abf00a6455c336817d1d0a315c4734103806e00c43d585c3231a1f9c62141018ca2152c47b95c681e304041cd81010d620bb40758031006e03c43d58103045617542e9821d157e4e244f3834906a21dec18482ff05ee1c4ca1495792b5a005457d9165257230e40bfc28d02f9040e01880f1006e040404d942882031ac401b80f105da039c08081030ebe1e7c3678b3505fa16c490c896707ca07e40108afa82071eac26882fd05fe) (q (ReplayFast.packedGroup 6 0xc0463043318b0a15fc198437983ee245c7d443618a5e13cc571842682070d3c3118b9d16ca232c9e99471242e1a0c9a392450f022afc1a685c30f46040a1a7c62308de12941eb855716ca2f0c5b7878515be4e245e4434d9802129a1a0c78115960d3418e91bc8667306c13643318b1a3142190c5b10d161e1a18bc5d50f590b86096929a82fb15b45c88445087a05f417a800108ce11640ae8bad1f42009c02282e106062afa170c28d1b4e37dc6d28ef71e7e3b5c73b84e3271e1844410881504a60cac1998f1919ba3eba0bec7c102fa1fea132c15d018e0b94023831700022e4447a82e1016e0c8417f83031bee316c1328f2c86432d8418885d503ae08d218bc8ef08d231bc99f877d2a210c0e36e8dfb1df6177c79842eb8f560b8e3af878685af375c75083f71d390afe30384ab0d3d0ad67168bd91c610ace72d83f71cad0a8e30c87c285373c245038e52852f02445514293957e05640aa8dd714ce0a24000815d1d3e1b7c75282f506220062144c43b1d020a541438ea1275a3a22034c069157d0a161c78bbe84ff36246ad82871b1d09f68ab86bb286909ee3c087ac84eb37ec79883f71e7d09ae6f38ef307ee3bda12dc6bb174d09461288117169a38c40ae815502b2108c0d2825b04d60fcc757426b84a2045c718815d02b23aca12dc251022e38c40aa81591bb109461728e30843b2afc8ab81a525fa28f20e4cabf147a1df42d58b8501220694128801509be42240e485290a5a114c843916f14aa215410e4251947a2afc5c281a50c9e02442dd8bc32a1e537448a825b2cb6094212dcaa31452295425c83af0b3a3d1c26c821c84a303e417880bf176636e2127c4ef1015023e04781a4849b0b9c23b423387be0692114c55b0349089625f85b31a1908865ce83311741087e35887a4843b2ee40038af0841b0a1477f420b8ab6107a103c1db2abe066c01241ff84564c320fed34d052a27c20fbc1f727123ea20fcd2771fed07de27782eb1f7107b640081e9884606920f0c0a10349065e8ab81a481fb1e948ab803280c312b474f4051886249140d2403383d22c9c07e81e9194a01440f480610066328c03dc933274a2aca019c1e100c224cc0288a3f034a078403089330a8601449ba822b03d22514638803314ce19b461a40338066272a030c1e903c201842d381b90456516c4d092e280c32afc03081e9073e01840f48c9903c208b455f80610b4e155407e869700022d9453a94c70d6617f40cb4061957e01440f081e923de29740f6875703d6069426393110b4e15541cd807b0baa375c0308a8b0a76477411241ed83c207a48f78a5d034a01dc55941e9800e07844ce894d23f907962ea8df4832f078407e8019032d078607e87ac83bf2fb424e41d790b2213a07ec7a301fa23ea0e9cff104b64d1207ec7a31116260c0d280fd0f462afc4db81d710ee06ac0d284c30f464a0c45788dd115a21cc4c1854f000e24f427481d31e6a21e45968bf5223a0f6c224857322120fec59582a70542183c00a8ed505e632220ebc99b034a260c0eb8abf03be130c3af81e10dda1a4485d89ba83c3130c2a785cc83bf1e8c44541d7930603fe0d280fd8c9e2afa028c0ff0f46014400380fd166103fe028800701fe2cda07ec1d701fa3d244ce805081fb075c2e180fc83af28d4028c05114ba320c15988fa80a3320c453812d00a103fe07f8c83146a03fe0eb966501fe077c89f899c83bf229c028cb2700a20ae207fc8a7057203fc59841d781c61dc415987ac835704a40d541d394ce19b45588f3483630c2453341ab92321e5436c87a6834b273464b41978aaa1aec3d292d5139e4b8a0c2cdf3088e372a0b3c2311d0104de5a2805912c104660ac8e9e81eb059448540ef836e06540ef40e999fe12f426180ee81cb3c2403e8ef2814b1e0460f408b8486091c00a40898bd2585a043cdbf1f5101962c7877f036100c634d8b2a80431a64000401580621aac0cf801500ca1e043be8021014a11a423780e901ca022c04390750846027404489390049021e00a819f00621aac3c0877d014a022c07a806508d200840ac80871d3e0464581811516aa2a4c4a2800701222bda045d38909ea022c63b4119929200cc1d4809109862832043c0e508de11a49c48e9f026e021c08c8be8826f13d40f78c76810f2d545498945000e3a84043934e81eb0194052803108de117c234877d0f02067c00a85b127d205642eb85270116052c7a5408789422d544a48b5b010e2002052c0a50042005448a8065061a03d49b187ab2b3624f43378165268e2d545498945000e4d3a07ac065061a261a052c065061a02949b18986814b019418689870f56019482c830d002a13749a38021122a067c5c6809d127a0f8c21183c10a1a029417f890d0de22afc328896512ee12c2052c4dd268e029424240dd8466242a010c03100ca008418693fe804300c40328021061a3f92010c0650062067c00a85f7026e19b407a8021002a067c01880650bee04dc33680f50c6e18e40c284dd22ae059c06e87aa830b00540cf803100ca19b407a891709ba1df43c09389030a162c63d841517ba261a0c2c9171f5210842af898681eb137480486ab271203a40728155028a03d46118c76826f0c3403240f58f0203a44f3877d011611bc83a80f520723d2a045d38902e2022a07ad38915e6) (ReplayFast.packedGroup 6 0x9c000818b85de05c617a82f311ae05c40c540dd80fa27ec09a80dd0056033c03e89fb05e6235c0c5c5d50205037603e89fb026a009c00082cf0056033c74a85d511fd00ae067807d022e0a0c013800103160bb43618b8f05320cac00180dd16ae0d0c943802b1e0a0b3c71441ef8002045c176829900060a9c4fd84a1024a04d41808e311c6a59142d0418b819e01f408b828313f6009c00082ef05ea0bcc0b88103031607bc0978e351c424e3c4108815020e1a5436e8e31054e104470d802d272e0ce44eb8e0d11aa38da083c283020e00120f7c0cf00fa045c01380010f8e397c15387e11cb5062e067807d022e009c0008dcb1bf60b446ef82a70fc237da0b8c1251b9637ec6f38a051b9d049609981351c0d040e6fa83411cb1033e067807d0206118c02480271f4227ec3fd877902662d843de40f18ba63fdc07840cf8206118c236807d048626c43159389019e049462e85d31fee2ccc078cadf01e10496067810308c6012423693890c5628945c789b1018e090c03e80dd19161eb43d5877b0e3e3fc45d68f53254e0bf40f840cf971e3ee40678c8f01b9033e7dc81a5171e0cac081846300924e243158a2500fa26c408b828313f6009c12d85d3019e3e842008b9f02462afc263878f2c8a37d479a8ef51cb20bfc02a837b1e42112c49741238f2e2aa2081c07d253503c62ea87a51fee1da206ec027009e1eb2055c0012c8a0bd43bc86e30f8101f6019807c810b0bd401e404f809e18ac9aa82ea80fb022455f802700022a9401e86df0f2201760b2820e807b38d41688eda80670c3414940278156188c04288cb0206009c1a78abf00660f140d289d5147a193c48a403380662afc31180851196009c277803d0f0a0d3c08180ab00fa3f145ce848516de2f0c5b892670aae1e0483b817100ba03c406e8aab024a03d607a934681bb427c06e81f3268903c655f8623180a4d1c1868fe50dc22452055c03301130c345a64085807a00cc08180270c460f2c5f38014807b00cc0818027069e188c5b28ac10d6a11841de83cb010a0c3401e4085925a37ec13482a7158e2afa01ec1a5169a02249a383f9122900ce01e87a5069e27ec01e8b6508c221d401383bd0c461ad4340846b15820df40198231010a1e8417e81f7157d021629d885f171e1cb40c590f5187d00f6081802709de0d3c3118785015616fc3af803d06020bf43d087810f4614ac29d9077009a02144f38b8f01e62b447e2812303de2c22042c7a313f6427c042823904860cfa01ec0ab13f6009c1a788d7007a427c078403d807a02ae3c289fb0206009c1a78623157e09fc46b81f7173a232c0558683171e08dc49640ab96de188c84f8727047208c4a848555015507de23083bd03ee0692055c4ef17862dc446590370e8e1a0c0558f9115b509fe3c28103004e0d3c13f909f0e4e1eaca84804d0332279c52d82311c220e24508433f90ea1c2cb28427f85fa13bc3118b8f033e01f44868bc316e2232c7e2878104fe2b440f98be284ff2e3c03e819f13ce13bc2aa90ad2a020f14573874700cd09b60f19346846f25641a085d526b500f64fd8103069e188c5c7803d125a25645ce88cb06821a0c3d1935a8207009c1a7862305e64f4c23083bd034a040c4fd81f7157d03ce3d180f282070bbc1868b4d04d9009e1a78623004e06947dc83cf08c211ac22d810305e60bbc55f81f7071e27ea0fbc4c71bea0d042638e58837b0c345334103834a4d1c00a892d07f21ae44ea891481533bb41658e20806f39a476580a91d85009e1a7862307da00dc230841116ca2f0c5b788cb27a6552ca389217122a1e1456f8683122e24b4004800b004e01f42c781031c3606f44fd8117025e0a0c4ac8e8105f2085c761812b0852015c26a8827046e1f2c0e18082837b0594740410396ca4f4c4968915173a0fb43058295020638340de812d02a225643c08055126e0cfc40441bda7a62454496829511961a0c5b28b9d028e0be47108429104220543c09605126d051e4fd935b0baa235a081c485122a18bc4968b6507da31fc16581030f023c4a081c2950c16581440e889f0e96197203ecd671b2a0b2c6c64037869e188c081846b066200dc0fb807d14ce051c17793c304fe3ea20a3c1f706f200549c9407d861a11ac311833108b6149c1a789fb022e21d49b883791f52091c3428360806f040c1e0845b08d60d3c3118147006e27ec08b8875050606f418082f305f2085c2429347125a08c409a81c31c4a386c710802d00f906f64fd8875022e0cc41c88c09037a4d1a1c8c5810b0e005412380f915ca58d46194037828e040c01b801505de0e3e186826d9046299a01bc34f0c46040c235814704da3dec55f812d08b610f41f686b918122b049a38959090a120437085b5122a530414182a1170228f42f28037070b1c1c499426d85e6053400a8b850f59051e311810308d60cc41e0834f04d209b41538a0f028e2fbc604838505fa1e843d2438597de0a9c14c830d13f6235c183821904623ed490e8b57147a25f41a08dcb026237d21a0c133025e38ba0f8c02518c22c720a3c2a7141e0a64121878118fa0e140fc8acb0dfe25d46108341004a02f40f8830d0b02161c4fd88d70592051c11a434180260c7c1a0812318c10e16352838f070a0c7a1c7c025017a07c418689fb11ae08d43d181d4870b))))) (q (q (q (ReplayFast.packedGroup 6 0xac7108057047a009c716802f0742189408b8283054e38c4495842907ee18c4304843d1042209c41488cb10c61f2c44f867112ae020c99e865d10da166c381854681b7128412580030d2200a416c883511b200140158e2100ae009c716802f025a054470380dd1c620ad41fb828f01021f147e693830dd100a601380050056000c01480db054e045c08480af04f5042601380050056000c01480db17120a9c08b8625048602bc2e5804b0f560e5c18540db804e07b4084826b01b6054415940db804e27ec03c8077019a034c06b810b1e5a036c72d8f0d06020bf413a867b271e20847df82b706d623ac61087b11cee32bc7a0410b804e27ec16b80cd00f20fb40f683f70c6210a40988e57104220944148f0906020bf47df8845114209d478f867b056e0dac1b685d51e2a13a461087b108fe39cc7998c31067a1d2c1c583668213042408b828313f6035c066810b1de6393c77b860906020bcc17e94451df63bb4778886110d218bc33d883f118e0adc32e836b06da1d2c77787b11df9042e08b828313f6033402b810b01b6396c786830105fa3cfc33d938f1042209c7df87cb056e4cf44758c211ced042e02b8117050627ec06b80cd085227e441088270262395c7df87cb1e120c0417e933d1e623c7c739867b18420adc1b68f14821304b40a88e571cb6494c7274029800a00ac013812f13f600a40f6816502123a240978df11d41042608589fa8053001409789fb00060a9c06e802914cd0376153811f16cd00a600182a716ce000c002802b01ba00a41458ef480530a9c627802700520a2c77d40dd800618941538fc8805310f409789fb015a015401486bd04b21204ac387db0fb21edc7d887d101be001c4f189df0f6a0374319827881bb3bcc73683f303020ed203ec4a109ba26e40d24003805600140138001000601f40f680dd030a062c084817083170014015802700fa000400181ed01ba06147168109026106160c28e2d1de63cb4098812d1be106160b8812d02ca061475092531d11061671885df1c4105c608b82f505e605c471a8e071c62388436e810682e30bcc4fd80db025e177c72740dd804e01f40f68003000203740d2816d89c205360c589fa81bb01f40018005004e0374716810b026327ec09782f31cad042e01381ed0213059416b40dd8056009c03e826b000600141fb8e3101b60a2c0de40db93f604bc1798e5a80fb0a9c08b802700fa02be153866d19ce13842ad900080fb000c15382f10c3e090c025c5cb0f5653040c34003800200ac00280270006015c03e802f015e187c153811704d204b4025928701b623fc49a83f310d61f340e3807e81b70a9c06d8116815f009c000807d0056000c00285df015d01f671682cf1e1100ae14c82ef022e00ac03e80db82ca0c42067c651147902be78682cf1c6101f614c802703da187c0c7402b853218941348009004e00ac14c862504d20024057811702ca299c55f84dd00fa0692057cbc3050101f6329813d1d4100ae9d381ec800b009c002892d005601f46f38dd702ca0a740f6407d805600146f6823f0d8624b431280271be60e846e580cf1bde02bc6fe86130de601f46e88b77189e25fc14181ed1bee05443188dcf151e208423e886d05623f5203ecdfd0de6009c6f986130c4a0e8401a816d066e01f427d843d01b606445ce87f51bf619ec46040af819e37bc0158dcb000a37b4057823f125a009c6f983a1006a2d5c6e8816d065e037402d8dcf029a375a06ec7bb104e210418c8278819f00ac002892d004e033c1a18b8903dd033e002892d0d8630846e8826f005618946f680271be6372c6ae8d5b00fa10f42218b9d1bea05445b28b7111961e147e2830d060e099c1ba830a80fb009c6f98dfd025a02bc7e888610fae375c0b2814d03da37d46e782a700b6042424087411bf500ae6e580051bda02bc49686c3004e37cc4fd811701ae0a0c15382991bee379c318807d1b9e0c0417e8dfb0cf63edc4108fbf10c60adc1b5802b18bd01f6002892d022e0a9c6fb82991bce18c40138df30c120a0c6e589fb01ae37b4057823f0d860e8401a8a8f00b6208423e88630f660eec03e8dfb05fe033c6f78c5f1faa05b46fe8b571ba1033e27b80271be630846e88fd1150a37f203ec8631f7e08fc0138df3074219ec60a886d06d60c546f7802b98421ec46e88fd11bf900160138df31b9600d46ae8d5b000a0bcc3428dcf00562e8417a82ef1bf6379c03e89fb022e04c414182a71bea377c30b939706760ce41968dfd1ba21a746f7407d85e6373c1778de700b60bd46fd86331b9602b4096807d1bea120441581088057009c0f680dd061a0a0c0138df31bee18246e582f31b9e02b401a89fb01ae235c1778de70056208443183b707da009c0f68df705060bbc6f3802b104e1f741798dcf00b61754274847f0216082411a40059b96009c000818505de379c06781ed1bee05c414181f113f60bd4179802b060637ec46b8dcf1042001433985d511461e2415f41f19b96000401380cf03df01f40f64171804e372c00080cf03da037603e8116819f0b446ef82ef1bce0a9c08b82f505e637ec6e78a051bea01f60b28dd680570bcc9bb8dce804f009c000807d13f6045c067802b01ba372c36182d11bbe0a640b840dd8056033c03e802701ba07c40f7888083e300ac067807d13f6) (ReplayFast.packedGroup 6 0x2c6c00fce570bea393a002c003004e0014014802b1bf63cc400f803702b23a9201bc617005a045c94d8283054210f42348efb1e72015c1f9889a803f009c014801f000500ae01480050006009c015801f004e37cc01d86171aba356c0018037022e4a6c14182a108e200546f38bab0d022ed46e88339060a094a01bc00302b2375a015c0050006009c01581ed006e00cc016811705060a8494d843d008a0ce47958ef50c2e015c9be8ffd2bfd01160168339038e0394016861707e6290a01bc029004e00ac0f68619000a000c01b8033022e0a840228065253610f423880150bea4e4c6c78e6d06622ed2032ce591cea02d45e5404593f604cc6d08d9f1cea2f2c94d80b708e200545d140338066000a01bcf2b1ce600dc0ac8e9c806f01144fd813316c2395a015c0290ada000a014c0050006009c00087fb101e0b340168f09074200a40ae802b0f7a015401b87e11e1900de18887bd02ba045c1418001059a1844407867304760a843ba863326fa4e5c410832b06720cb419d886d13ce39bc7828f130dde01140b98fff013e05d4070402b822e0a0c0168001059a184405a82f90eea015c9be8821102a094c19c8bcb1cdd00a600082cd004e1fec7848f0b08820a6c17c85f50ee9001600180271bbe3b4c76d8ecb074200bc33d823f000a0004307802900561de45cb828305421dd402b863326fa20847df886d0dde00dc3de80b1182a1ecc1b5831502d20ca47674037804e3b4c00280290006377c0158779172e0a843ba828300ae4df441387cb02ba02d401b83ed1622000c0ae85d509d600f600a87ac806f4cf45e58e688057000449a8a0710c2392c7e6814505f2045c3ba8283271d00a600280010fc21f02002c0271da6377c0028002803f15b40f64005800a15b476a4005805e3b2c1f980051c96051405a82f9022e0a0c5e58036800b0154058813304b227ec3ed81590f92020414182888007009c0028003137a00a400f802b00ca3b4c7258077007a07b49a38619010a121422183f3015a0154097848104b21f6c3ec87df1f621f243e8888f076e0ed403f80df0996184c42d403d80ca000c03b801f000a00ac725812f007a27ea03bc01f000a00ac00180651c9604bc4fd802900ee2afc34882af05aa20d446c8685061a0bbc533828d00fa2e8203bc0290d0a007c002802b0006019472580ad004e3b4c4de81ed1daa2eac1f9844305ea3b6c3c082591dba1f6c309927080cb020c533830d010600a403b86850056007c0028027000626f44fd8117026204d409782ef05ea185c0818e4f1ae235cc72f82ad04e618645d58ba110421e1422b881513ae094c730832d00ca2e6472a408380ee000c177882280ef007c0148003000a01dc14a8287075640240544077803e0014015800312b204bc4fd82cb004e3c2430b89bd03064d1c01ec165151900ae00f8029000a009c00189bd05e60be418082fd090a2434015815113f6045c06b8283007a0b2c0548f09271e185c410881510c6275c129893b126e0cac19684f726921e04399403d8506035c06980cd1d8226f47698ecb1d860e8433d80570c6627e49c783ab1042209441387ef1f7e218c3d988450f960adc0b4836b06da3b3c01e83ed00ee020c43683bb0dde0c9c19583690e0631343c08edc8107184c1d88edd1f5e3ffc195819318fd00f61db933d0c2639a47ff8edc8057000c01482f3003e001401381ed268e186409a89fb061a2d9c334801517a5007e00f8e0705f200140018e1b1c420a1c02b801f1c0e009c7168617137a0c0471a863304ee208440a825313ae00f200fc0271c5a000c70d8617005200144de802b025a045c141801f034a0fdc7188619027a388404193971c6a0bd4042cb9d002a2b02041c33b007b0ce41968e371c1a5234714401f805604b408b8283000a01540138e2d0006386c30b8029137a0fb400f86190542388444b83b7077210f427b8b71179a38d49cb832b06761cc471b401f805604b408b8283000a01540138e2d0006386c30b89bd1c620214129801f10c221a44358fcd118e1f3421480831c420bec71a862f06a9007e0148005004e000c4de8e2d1c3600ac09681171c62007c71b8621068203eca22843d11962e7401e4085805200140138003137a38b470d802b025a045c718801f1c6e18841a080fb1026206c7e6886908525114710843d05f6232c01ec683028d007e14186170676094c40d8869288a10f45b28771003d00ae4fd80db13f600140018e1b004e00a40f6830d14ce0a1c8048e20805300140138003137a0004176802900561e441f9808505e6049401e408580020bb406e8135126a3ec444683f308821334042402b80060014015805d05da27ec09780dd85e61f1a015c02b004e000c0008029000a26f406e810907da041c0968151007b1f1c02a8e1b05da000417782f51c4200f4143881f271d041e70d82ed0002045c14182a105ea0bcc710803d0f8e041c2b3938e8213037400182ed004e036c4fd84e914160bc417a82f303be15ec46b8539044e08d206ec02b01ba138460140dd80060bb40a680008057009c001800100520bb400291f307ee06940b68027000647cc002800100520fdc01582ec81b70594708402b85de0612014ce2d05a23b4a001c02b004e00a400180db03da21fc1538a668007092c001869100520b6441d8899000a)) (q (ReplayFast.packedGroup 6 0x8c48980e10642007c01880870c5211dc655888516fe22cc1a18a9a81c302242508023003e069400a80e1054a03a40ac88bd003e1284043825b009d03a600a81a50062200443880870f0d038600a8b4d156e07b2044c01f1805008e00f8c030d5600c419887810045021e7dc8727171d008e0118003003e12840aa815f0aa2021c1f587a319520722043c5bd010e19d2011c6ab003e12842c5802302aa057c2a88c7b002a010c17a83d522c61aec1f54023803e06940118015061a0bbc5338abf0ca6378a011c0230b161aac00f84a1006202240ac92b5144a31f45ed811509f242241f540898b1612840448c7a8047162c2c08587006212847a980c318f6022400a401f803e008c55f830d14ce28f432880f101d2172c070800281e30c345a680030aa22ada074c023061a299c00f808b157e1284018801505ea0bbc0748acb122629dc19081551fbe247c6f240e9803e005417a8023157e0c345338a3d0ca2128401885f101d218dc0788b870fe25694001815f170a1eaa078c023003e2afc18680150942299c51e865101d20ef49af800281d30bbc17a81f901c3057c7504023803e128404580230006045c018809901420a9400a82f505e23e8461287a301e61aac3b74023803e022c08b84a10062565c55f85c70b76156c8ab80e105ea008c06380cd054a0a9c315842701e207546208b330cfe2172070c01f0116045c042801f2b2e2afc2e391570b76045c00a82ef05e20bcc07086a50efa0374161800301cb0264050873b0461037635586a500622d0422980f9018614c406e8b7281c3007c00a84a1006203845a083a708e601247d040e1803e005417895970b8e045c25080311ede0b0c16280e107823e845b5885d23e6198c2fc40e188ee11cc5d68bdf0df20aa206fc5250a5e31a206ecae30cc613cc57640db81520312059c8cb17424a3a058c3df1f462e745e686d90c46082c3d540a985e60bd47d1401f894200c400f89fb2536045c05480b10ab6175c55f84c1005a254c04f823102523dcc17f86d7154a0dc467384fe8163007c05840a9803e02c400f811713f61284018855b0bae2afc01683df29e22e741108f730a3a303a00fc01f006202a45c2401f803e02a60af8002803f2afc1a684a1015246a47d1858b05fe088c00f40a9957e046c1a640318aee16c42d5803101522afc1a69419010502a62d785b10152485c01884a10b5627ec05981a5019b045c15282a7084502ce26284bb12c102a63c280310b5616c405480b193f6089453e8abf000e28bc4b040a9806216ac2d8857709422afc1a68083248a46a40a28aa48107069407484b912c100c62d585b10aee00c406480830f0a02c4176805d015102c604180ad8006058c64340838f0a00c406488ff0f22000c5b18081957e0bd4b2240318b6200c494d807f82aa000a018c5ab0b5e16c403f8117006208d470a8785118a485c15282a7010500c601885b10b5604dc03f857b0aee2afc04084e70252519c17f81d6810301fc4fd8785132901fe01885ab0b5e16c42c88577157e01fc5a48b4516964a0c34d88ab115e214c46e844f23c21ba421681a50d7a491c5a3407f81022afc2d585af0b62214434d8cbb157e16bc2d885910a8202b43c2878302f601fc1c69217041d02b602c9283150623244558aa30ade214c994409f8142000a018c7850b6200c494d85ab0aee027c3c882ed0153139c17982f528cd027e0188091822e02161528002810716ac2d885790aee139c90287ab0db2519c2959002806300c40ac815d1d3d0206040878502ca38f2040c7851c2d00c655f800700fe16c43c280311c2d01fe0b28e2e80fb043c59b407789aa0692032c22f13f5015e6058c9a80ab2b644d74045a54e1eaa01bc55f034900ce3d0852b0a6e1eb413e94dc805f0e5c09c402b8aaa00aa016c4c1096a32e2015c5bb0b4e084a014c6390c6a1272013c0b315d1007e51e8abf0122286a002c64f1479000e55f80050006009c4d881ed02ba045c14c828304c9001600282fb0006001417a801f00520c440ac8003000a0bd401487fb13f60c043de81330ef20c4494d8015062d00a630c8084803f000c0138028800b007c1778004803f000c013801f005305f40f6401f8006001405c80270066045c14182a1003e37cc6ef8dfb1bce00ec30b82f31b9e4e5c19c8bcb1ba1007e019811705420a0c0028003004e0bcc00f856d00523b6c7988e5f1dd63bec01680551d4a09c401b93c08053045c14182a105e6007c2b6800101720abc064867300523b4c6c68d871b1636241698e4b1d860e84017860f106e0154319938f1d022084412882703422f2c3f788450f961bbc73481c7267a0fbc1fa802b06d20d9439c80070a4605ac0c6402b81722f2c19583dd00561f9a014c11705060a84179801f0ada00040148e89271e208440a922d01722f2c8b94029822e0a0c15082f3003e15b40008611005a02e45e58029006e158c9cb8117006e02e45e582a11b224a6c5e78467008a0d2461f4045975a02e466e82c6806f02e45e5832b142e1f9c37c83391af635e4015cbad02b60ddc1934029805a395c7278e410c2e4e3c19c93c0803f27ec05c8bcb005200043428619119610f401581331c96007c72f402bac123cac76a8ef51e7239640d78e7480531a440148ed51dbe3ce464483391ce900a60998e4b1cbe) (q (ReplayFast.packedGroup 6 0xac00e943109de14d465681b715120bb200ec09d13ce13bc0469371046a084c00e82ed01b6163a015d09f013a00140158c3f05da1f9c15c918c8073008c01c909f1c8a01042ba85850f0d01060118039008207341a840418046010c01c909f07a2028420b808d1d8e299c9c4864307fa0d4201cc023000a279c01c86a70d5a391474b84ef0a16104c0e881cd0d764e2402a87aa8073008c76380470072010404e92df01020bb2020c023234616bc020850a808f010c2098ebd07a616bc2f58f6f14ae30fa01cc043003600e40d485af008324941a940398086006c011850b11a217ac61f83251e39008e01180050031008e0188a6700463b1c8b680630f2500c6002830880470a944c3401f87e20fdc6fa401d842a01fa002c01f0046017400e8005002a11143bc4005803e011c0568f35000a038200ec05d004603da002c05d0046010408b8005054e005494d82ec800b010402e8023000a007401c803109ce175496d40318082045c011805d00720bb4152801d0062136c041855f10ca2d5c3c3804f10dd020e11c92da80730074020811700ba008c018844508b22e4421e801509b61c1406382a5053223d405b803926e22c5201cc039176d0076020811700ba008c00f803111fe1de406684ff003a4a6c44380c7054a0a64315938908ba3d4c05b8aed0ec61d7c0fc81d50f550176011805d0106005202ec05d01071544001407f842e0864469405d8046001400f805d00fe020c2b681188107007c002802300ba03d403fd29b09ce4d1a02ecbc30046007c02e929b04d9017651e8abf061a299c7f2805d0ca2138479a405d957e299c0d2907f0ca6042448a40238106021c0208005012213942ad802327a6188c062856d048e0bc43d18abf0b76011c08b89fb05e60bbc17a80310efa175405f805d266e28ac06b83a500fe1154551405da93a000c04c8d6300b902460438083157e28f402384db034a193c00f8aaf0439021e0418abf147a011c020802305ea021c9e985bb022e1a1417982f105de091c00f8031043a3cd432781a50ab60c7c3be80dd05860394211836103f2116c1e080f8810f091c1788083157e16ec51e80470082045c011868505e60bbc17a8005003e00c43558623018a3cd432781a50166156ca4e80df0132021a041c04100460bcc178801f0062020c11a8e9f00820bc4011868505ea091c00284e70d5603cc3d540838b8225bc0eb8add009714cc67c404781e20106001801f0082057c74f404182c6000a011c0230122008c17882f5157e0c345338b4d0082011cb2282470c3e012a023cabf003e28f43288f3516c602ba020c0ad00470bc41778247003e00c4007879100460c340b1816514ce0a34625804b0f56186c1714023803e003c3c88005022e3214274809f0edd003e05c8b1900050016011800f061a299c002801f02aa0574023804105de02a4601878a80830014023800f02ba0c345338abf0106007c3bc8bc3016241fc0d286530211008e007830d0106008c07b8bc3016241fc0078abf061a299c01180f7010602c40d28653000a010448a40b18236135c0584023800a008c020c0410005008e007830d02360bd4a698c03157e299c0d2865305de007c79a816302ca4d32007c005022e007c041800f004602640014023a536045c2758023010a4d1a011c2f505e20bcc97b82351d3d003e08b8005001a003c005801f147a008c75d80f1822e022615580028047191c45d80fe800b020c00f80230112041c94d80f10106008c0448107253606945e1810b29ba001448a410b8112020c0118091020f069400f8abf061a299c3298107178641fc0848beb122904262b68f34820f007c07b80c902ba1de4336825081ef007c078c8ff015a0bb2044c0230106007c044811b09ae4f4405880f711fd02260118083003e4a6c044934709aa2b44074c1ab0f550226041808916de0f7c2de8031018e18945ce88cb1f8a57b409481270f020cca044c0832536045c011808505d9008e04185bd003e00c412382f505e20bcc39080230b0616245ef8bc501121e1c074879101e2135c7ba88c481e3007c0188bc50f0e03a43c888bf041d03a61a18b7c8113008c2c480830b060bc45ef843708720bcc17a82ef1bd252f49e982a30c0a188c044849d006216f45e2800302c6045c07488bf01c23a82074c2830006091c39080e5130202840b38a0321163a247218ea513fa4e5a070c1a5000b001455f408981064f4c311860500460a8ca5e8de9006216f42c48583178a0bc45ef8b4105e60bd4177801f07ce12341ef88db034a2afc0b98e0b1e6a194c278402385e60bc417782f5048e16f4018849f0a5e0f9c01180878efa0176078858e8047020c011844505e60bd4043805d010611146429466810f02b401140838b7a00c404584312b2e020c26884d301120bd417782f105e656d424f85370a5e0f940748fa10e42038407c8a0b010e013a07cc08b0d562b7c57680f195ca0b22070c08b118a1aac56f80e115d903a6268800b0d162ff2070c08b15962e64af24089810602b400a4083886200c4011801501060c345a68b58810710c401180910029008e17a82f30935007e00f81a5004627ec2638abe8047008c00f81a5157e12e4256808300fe000c2458a3d02be0a5a03fc95f1a11008e011808901c20bd4074807f23e62dac55f40e98942) (ReplayFast.packedGroup 6 0x4340f983950022434c55c8afd0ea2162400982c30a7214ec3bb8b0d14d104360238a3d0c9e131c07181eb0eae4c44557810926a6095c2f9934480f7011c00489330aaa2afc080807d147a04142a7864f098e01ec071911b09221ff203dc0470aaa201c51e807d0b4a001c00887510ed604e2004cabf0012040403e8a3d09ee1c1c086807b01c6047434c815d000101ee03e84f7000e01ea09ccc73226904761ca90d303e6464430682b916f61db456a831b290219f450e410d8136011c2ea8abf020a131c79d4105820201f4023810d022228f449987070209044607993e8821b011c080807d0e02043408880e30ffa05ec499811381e64f3a088c10d008e040449980f30f4a4f3ca468a00821b1c0451e8105820201f400480070f4a2acc9d285691576038a080c00501a3002437d409b808e002455f800701361e8c51e8ab3008e16a40f68007010e329c26890d51935026e07e80468013011c11580090b521574467858b013607744ec80d103b603b423d811701f90346023822b119e026c2c592e301260bc407e821f213e005417287ae813708ac04580fc8013001c4d081b9008e08ac92f855d01a2026c0048097040d026e04d81b924be024c0128a5b05ee0234057806e81b3023401240d1808e08ac0dc925f0136233c2bd858b03fe068409495c305fe28ec0cd833481770ae407140878bae3a7c2638228808f011c3d6408189ea160c2c38bd70049016603c8dd6808f001c0238c9e80ab06e48ce40478f561d7c002804702aa0e5c36a82b90492051c2c5811d132605148938aef0d1e2bea023c0811eb622ac81080e3185a001c624805501761eac51e80811eb622a45438113115a21f42a08abf0b3e01645378053039a011c1c3817b24ca14843a795dd0ca200dc53381e119290166002830901761eac51e80811eb622ac330810d157e12f44548a87010e001c4cf811300b21fdc4568873110616fc2cf8a670ca204e40ac92a7070e49941089051035a14840da81b301f612dc08080370e06034464d82330221034625e80810a82419436081050d8a03448b580d91505056655f875f000a1cdc3a28743020205143808123268a097c56c82bd0d1d04e655f8651097a3d6c45788dd20b5048e2bb85890f0d04760408f5b115619840c440cb8f022a5a040c081017702ec050409d837606fa040c11d000e02042ac8c9c810301640038a3d0a96027403e808101c63e144998123157e0a142cb8a6e8103001c040409d800e027407180818102327204eca3d013a0e4c0f5800514a2006204ec43d0196015404080e30b6222dc4559021115a1664827809d0082419c55f870102f614241d6959101e5048e04080e30b26152c51e40bb8176229453340bb8612047482388ab000a000c03e807119ca02ec07180810196154c02a40bba08e22ac8108599219605f205bd667031608a490e8106801f00143d28171000617540ac82e102e22afc2e985a90b7e003c4ec813916320aac14f8657017602dc091858f0a5e2b5c23780ff098e367a0fec73f00ce04aa0fcc4610d6d07de296853901fd07c60578893020d07be07f801d020d07b611480390bad04b6218812c83cb04d400041df80c6029a0edc043009a076a0ebc079098e07920eac1e10005073602388b88393224c29e80a701c901960328185230d071e313810e837f02bc29e41bd800a00620d7c233093902c605880f30a1106a60458052834b041ca1980f8825b08cc24c40a7825a029a0d0c12d0d95064e09688f0822b04b408a40a3825a028a0c8c12d09cd04ae096812a831f04b4707418d825a08e20c5c12d046103ae07589fa830b137c4fd416582ca27ea0acc15913f5057e0af89fa8237046c4fd4183845a27ea0c0c30f13f505f618689fa82ef16ec127417580e207f20b8c0050f59014e002805282db0b3cb26416b800a1afa0b4c57906610256002809482cf17f45f24163a1a6192a0aec0051701056e0028c0882af001460c4155800a27b20a8c005171505360028baa828f001459c4145800a2b2209ec0050d6904e61528156826f00144ed4135800a2d92099c005166904c600282c0824b00145e9411f800a0df208cc0051389045e00286b0814f0fb4053411587da13a2087c3ed07a9042e1f683d082130fb43364107884e069207fc41f034903e621081a481ef10440d240f588260692079c3bd034903c61e081a481cb102c0d240e18812069206fc4070349026604c81a481bb0efc0d240db878e069206bc6650349033620681a4817f10740d240b988320692059c40f0349023604681a4812f025c0d240b18aae0692057c3e3034902a61f081a481432624559409f959e001c54c409d9316329a048c9e1000e2552043c9a3000e253a041c2b90705020655f8a3d010242743b583970daa17148699537000a06fa040d09d0b8622dc45588530b32001c3b5839718920d6c55985592a6e00145bd82b9167205dc2479127282a276c62286912b4e32641a683ad22d2326a03fca3d009e0e1202eca3d000e2e541ad8aa080ab001c47d8026809f169c00382630e123122023c7010e0e01f4020c0050b621ac4171403989b6069200cc01913f5008e17a8720803b010c011801d0c56485c7de9355213e0284444402ba0f239d200ec023008600e4344862723024d544688413082e1dec3c089e7011a)))) (q (q (ReplayFast.packedGroup 6 0x1de00980470b5207b4006818b030100be02780610012011c009811100ba01c44f3949b15b2495c08980f3007216a427785bb029e43ec2aa800d03d207c401f802e80e3011c009811301e600e42d481ed009e0024030814f0aaa0034a63875508ee07a407581d106260e640c5404f808e004c02e807d01c6013c08889290225013e02e807d01c61d5c2d280470026155427b8abf0b5210f4327854f009e1814a6390c10eaa0f2431480010e023cb476b8693226a0e8411d893b0e7a1ce4949404f801201740718047002601f42aa84ef0b5216ec0389353257217cc92b8a6302f605bc980804f0ff901c60238013157e193c00484a300db04740324061808e00242ff401380ba011c00985a70aaa00242dd800700fa0dbc1c98abf0d2e28f4624944d0002241c2899489100616e2009c01300c22afc0038a3d126643ac44a8903289a3262030c07d00bb011c00485c30f4601ca009c00700123122006c07b000a01f42d28009008e2afc34c8001023e0034009806500ba079c0308907100608040bd870f14c624ca030c047001a0194002800900fa2afc34c8001023e4c242e18073029e16a42d280072aee55740718d210aaa00461cb8518801b001403e8abf0d3228f4001807101a600340238abf01a60014004807d0d32000408f9309147a16a400381ed022231b40078e36801b131c327813f2a4a1bb2004c061001a0014069800300fa01c40048abf0d32131c000801121e21c042a8817b06a10026006807b001a000c0308009008e16a40f6818b03c22762034c09701b100a629c81cf020d009e321806d011a041a006c07f005201a40138047015e007400680770d1217540ec407f804e0414003809f159901de02385ab242e0d441a592bb28e217ac7b78322801b00a401380af003a011c2d5806900ee0eb409c8229001a05eca38868900fd02be51e802700ee00a41d6806900c20024003839301aa05145dd8bb90cf215142548f8280ff28f40fd80610012011c00387a31ede2afc49987f7005a15146fa8507119a224406a812f1a1226ac68a400da42e018400480470b76270c1a883490c4e23448a0800d008616ac3c085d705da062c062962319ba50a2013c029008e04e41148061001216ec2d481ed00720374078818b004e039404681d1039e279c03f80c705ce0b9429e847910ba10cc21a8ad9004a1e940bc8343024501fe09c80470b5207b403080090316009c0e883510e0200a41848a67157e03741d68069000e28f449991410ca2167c3d18c7324c5009e1848029004e289c16e8015019204e406e806900fa28f449982052281009e1848061001204e402385a903da062c01480f1007208a42dd80ef004e090c06382e708f210d401280af03761fe40834027804e01840048139008e16a40f6818b045203bc01c806903ce28f4499807f02f602dc90a94290572005203fc5450b3e274c0144077808e04e40aa802900d2485c09c8233008e01dc114830900fe0404083804901b6013408d8fc9035d046e1798f4b05d901fe90b8e4500fe0504480407f8466011c03b8229093206bc2bb843905ea175c0a982ec8053011c09c8229020a001c08d807f00ee08cc07c80ff0556055452989dd012e056424c80290aee4c340e888b482b30aac2dd8b0f09ea06dc0ca92b9116905561198077025a0c0439a407f80ae011c08d8155072616a409c803903da2afc03084b5036201f402380610012062c03f8a3d157e01a414186511e764584557415582362afc09c80610012011c00383090f46299c0aa8d09161600b468a95e70d8e443c51e41558072055c0a3c2dd05ca005208dc027013e011c09c822900c2046c0a2807704662afc07c80ff098201c40e7933b0fd6238c02380610c8e078455f84c1046601dc21e85bb0dda1bac34886bd035e125c0a082f30b061fe4176414580c24dbc02b411b80c24dbc02381390236015a04fc139020a01840048047000e062c550936f0236027a034c139020a01840048047000e169c0a28c7927d2062c55087270d76065c034807714a649545674145827204140308009008e001c079814503162a8452986bb0b4601dc04f4145827203cc1d68061000e427c51e807d06122afc533865119320354260869711c2113209cc061008e28f41848a670caa2afc084811d898e3aea086c1091d4104160308007020a04341ec8c9d00c2011c2d38105021a2afc06a8a3d038a1f94522410d820a043403091d9004d043602380610012070c0c581050236001c0868bb8823701dc55f84c11d3d0436023822900c2041406a80090386062c0f3810d00ee015a086ca3d008e1aec2eb89330b563e3403e410580c200240e1818b021a0414023410d957e01840e180090316131c74f8a3d004e10fc023805709a229ba082c19714dd03461cb80e280c303440af8060820308a411981a4812b0d1c07140278012009a030c04700c2061404a40d18006006204dc39702c50186030809580f60062030c1bd008e16a42eb8529012a1aec4998abf03da28f4032807d00c21c1c004800717725264567409582363e92004c0090032004e002801300f7011c04a81e48027011c0c180fc8013011c00480d1012a04d41708c168023000c069955d00e21fa2004c105020201f404d8047157e16ec004893309de1554403848700f61c04a80817b0332) (q (ReplayFast.packedGroup 6 0x30405e82ed0b1e1df42894063808a08a402482f300860c2400c800d00ee048409381290466125c2bb85d7270a062c17694a12a961e040f794c5033a5402022cabf0032003402284c7098212d4264805b92c2014448e4045801a012417982fd0f56011401e830900ee016c5334045957e0034311804480b74a9c3d68745002a19a400e878a8093012401e8abf06120064006807700b60c1c16f82dd0362591409d8df500c60a1c4b540639ca204bc711405b85e2012401e800d00ee06c40318ee51c9a3b14766863300b6080c2ec406380920c240068063021202e41488df480c72afc067803d001a0834024c00d157e012400c404d898e020c016403d85f2003455f8019007a012626381af008f12d402b403d807a0ba455f8309001a18ecb2240458c3a591201ec04306120064006803d03be011201ec2f9001a01dc17782ed048a010c1848019007a11ac22d804500c6039404080470afe16049c68d82808f01cc03182810c821d6474f403d801a011403b82ef05da0c2401e806300d5011617c81030031010e55f83090032003403b80490086011417c82ef05da01346fa804714cd01aea4f8280809b131c07881af0059011e8048a3d0ca2398c0978e3a808b0c245338045061204240788abf0032011c2608a3d06be3262023c047009a012403b806b05e60bb43c0805880d7006400680430092040a023c043157e0c2400c800d14ce011c07884c724c1011e03b800d00320c2402280430092011ca5182ed05e6040a023cabf098e00b407081af092e0bcca5082ec808b2afc1848019001a01dc53380430f16131c26084c901e200b411981070452258201ec1170039009602480eb008e07f2006c1b1001a001a011cea1015e0002006c0230612299c0068abf007203dc07a80b300ee00f40228a670b760a3458b81d9242601ac2f38024808b28f43288da4807b17540114025809a072c34492bb2aca2a7c61f40238362009400680f701ea01dc01e80192cce008a012c077003201bc01282f5008a03a40c8406f85e604a40c8804588c2118c17640259ebe003407a803d0032037c1838f69048e0aec074819101e2009457a806e807b006400680df00ee091417c82fb05de0bdc022808d031a21642c5849f007a0642046c0df0446024c2c580f1093e0642022c077001a03d407b801905ee0bec05b9667008a031c062808d1bb1031eb33808d1ba5031614a8dd6808b48ec02240b7809a006400680f701be03d40598077016e0634b3381cb0b820a3412282fb05f20bbc17b87210096089c0c8853d0b1a118406e80152b5a01fa05bc00d00ee03d407b802305f60bdc00392130089008e9a681751ba900360068165001a02dc03b966701920314063810b021e118c2f7802305d90316062800d016e063403b8049009a034c23082ed05e60bd408a921d2431034e05b8192819302dc06483cb0325032605b8193018e003405b966700ee118c176824700470bcc01140c5801a02dc0c680770086074406380590c4e4c7417682f3008601dc05b800d031a074402c8627018e4c7417689e72cce008e011811480b3285c1a88c3e80470bc4011400d947a2afc3278059001a456c750400d80b202dc4458a3d157e193c250800d0a9e0eb438080c5247e01f4456931480b3010c00c830900b2299a063c62303f103160e38727002102de55f83090baa299c329810c80ef01dc4d440af8dba3a9204fc3ff0a22101203bc25700ee299a006c00d0f59025e09987ac811b01d405040838316065a03fcad90f4901ee26484b5123901de51e835f00d901ce03180a2800f001c0bf4071800e05b2036c007164d0186311813c80bb0bcc1808309090a24543709346809f00443d64047845215540874009800e0022020c02100f900c6b338e9e805f00140a34013831a3a7a008c00700620022006c0410f5500265338b2306b228f2003c0470b860024039800d01c6004402380130b52002400387a3147a3484397893300fa151488d84ed0b3e36d447e89070d1a226421584fd075a00bc2ea9153172500be023801100121e8c39780071a423a9a006c011008e004c027807d001204dc3b28117005e003415c8083033e162c55a87ae809f197c017800d13d900be02787a5001a0ae40098011001200ba027c0470f4601f40088933001228f4027814f001a0e5c15c838103ea505481f95a50d7a569c0048047002600444998007227e019455f8b9518d64fcc4488188809f00440238009000e069c03087a30e5e24cc03e925d189100be09b8a85033d004651e805d008e00340048061009e0044a808a630df227b2008c04700262afc017864f0aaa00443aa806d002600441e480470aaa16a4a6391390bce00bc027806100ba13bc00680090b761a1c3dc8bf907321e7403d4011808e004c027800900c2053c2aa85a900e201dc008807100ee013c030805d008e155400985a9001a00244f3949b24ae403c7e18ad9140201fc26884312a9211d40c580ea80ff0024343802f008e155427785bb0f7201ee0e0853c80ef011c0098abf005e193c0364071805e13bc02380130b5216ec0048061029e013c87d805d0aaa279c08493532572495c0b7930103962dd2017c4ef008e004c2d485bb001201840a7804f21f601742aa89e70222044ca4d925700e23f0c56c8a01005e090403b809d0339) (ReplayFast.packedGroup 6 0x3600c89d9010a2afc00c84c7000e000479a8abf0032131c000801d001a4d1a00ec01913b2000400e801f053e2afc32684c70506001c17982f51daa3bd472c96451e7200ec9cb80a5108d007655f8019098e007417a8abf000e000479596450d0a018200ec001268e1de42378f2a8037001c017800100361eb200bc0011d3d002e0c58086801300bc3d6400780da001c0018001001237d40058ed5052206c2004c02f00322afc000843d099212d426380090f5201ec36c805a8013297c00080090b524c3455f8019098e12d451e8357187e015c01787a501ae4e4c0048037000e000c000805104661e6c07c80f313ce17ec57081cb2c55002655f800914ce001c00080171bea002c1488ed4802f0064263802f14ce00043d68155003a0282004c00700060c22003c2ab0212002c011802f2726000405c80cd002e001c01e84770c32002402c802527c5002600c89d9005e2cbc3d69161006a495a003c0b9002e00644ec800b000e00bc07380330f5a458400480358b5231e2019c9e700d201bc3ad8c3e802f00644ec800b0046000401982dd01da0ba405189d1002e27fc0164017804600bc9c9861b26d225b4ad68016806700644ec800b004600bc9c98001007a11dc30c86a9002e028c01f805912422902018c0170145008e0178019017e249c0c7400b800200644d882a713b2010a003cabf0066002c0038031004600bc3d240238032131c00085bf00be00d403a80d10db20924027802300f6161c2c58049045201343cd809d00ce2c3407884748067006400384c7000201440038047003100c605d800b803202244ec4007800e002c000801913b20a9c01c814d0f2200360078e9e801700644ec82ab054e00bc0008779268e18640078125023205a43d280d10065001e017800700ea1e92003c00b05ca000476a82dd1e16003417480070c3a27444428f2b0046095417f82f710263ce477a96390dcd001e00582e501da0b74017800d187e00046cf803100b2001c3d287ad0b5202540a5403184924e24017800100320d145c187a50f5a16b435d80b10aaa017c01a818b26a620f495c400d805e00041958ed5108e0cb430d8fc31e2d002e02086910c8e1bb446c9043001600bc03e86910e3628f2005c001003201e4018802f00820b7c9c986a90c3230fc10f803500ca16a4017801926a607b4114818b13ce01fc30184f30016003412e809d00a501e602082df00be087a020c00108ee01dc05d82ec805f045c000802f02ae001402182ed05ea005200dc22901fd000600d8041000200bc3d6407593da038a039c09b01c501c61b581d280df0dac2a4406782c6038a032c6d501c5018e1b5845280bf229c071405591b6038a029cae501c5013e97f80e2809307d40714039858a038a01ac76b01c5008e1c080e280230dfc071400d8706038a005c31d01c5001e18d80e2800300040058007157e0034357801905e60bb4184861f04c2299c03c865300c637da006c0390f56000402987ac800300d4011800b000e1abc000800d10de012431687ad0e4a0042024c61b012d008e005803900460c2408440238016001c3578abf00020bb417a80228003000401ac5d50016003400386af136a00640c6966700aa1eaa000c0070016003435782db087a3a7470880011d2200d40384007809e0124005800d0032017c04581170022054443789b519f64e2438f85cf02ce180c3d58187022a05ac57780a906120bdc1788a670c8a032c1b981d9000d014e008808b05fa014a02fc0490f59013e024804f00320124b3387ab073606a43d640498036010601c8abf14ce194c00c8079008204242ea8dd8802f005c03f8892808300e400d83730baa2afc61a8a6680370c24005c0ad003611a4005801913b2001402087a90092075408a81ab2cce242a024c18d1215010600d84690016078a00dc00b05da003c713400b808200143d2800527261184232800b01c6029422b82f52b4a14c466e83528017029408f836b08a6002c00d8059268a068a020cabf000a0102022c15b268d010e03b824c80330064032817d130d00660b88018807b15d42c18474805b437402c40258c6e19a200ec0751bea12d41b1835d1a350056022801d00320c2401e804905e600b40aa819700ee0034533801505da02d402f8822802b007400c8309008600f402482f3008a00b40aa8abf004a12d40488077002a299c06e81970b761aa403f8067104501ae1468a6680cf02e407281490cee1d62012c30914ce007400c8043007a01241798045005a03740cb822900ee00542dd802505da1aa403380b90292073c4f3807f0cee0722033c01d00ee0124179830914ce009417686a9003200f417e802d01ba03cc00a800d0f1653142e5872b043e01fc60687a1268a053a012c045003a0064184803d00920bf4179802d02aa03740cb8077002a16ec55f800d05d202d402f816101c25314a6087a500fe1e842c2802480bf017c613822b0255018e02f80a6805b2afc07d83ad14ce131c35187e500f2194c439809e803b011402482f30086003403b801d0d6e042c31186270d760bb40a19500803b011402482f3007a010c1848019001a01dc03182290b762afc533802d00ce1e2c02f80a3003a0504176954b0d76169c289822b017a04aa033c2290b761874a1984ef0d76169c33486372c8e019c10d812b016a))) (q (ReplayFast.packedGroup 4 0x4c00a86271fe21e92009c0110012002c000918703a22afc00c84c7005630fc0068477279e3d2a008c001001a000c021400b8022002c0044011805e1eb4001801100ee00541848a6705f6001c1468011157e00bc07e80030612299c115801301e2174c03b800d002a0bd417686a90d5e0c0417f804b0b8200c400c4011805e1eb40018001001a2afc8868007005e16a407e822b08ea162c1848a670026006c0fb80110a6e0e6c3d08301044d004e00c818f03ad00460018001001a087c23b400d80060ba455f800d00060b9417d8309001f299c003879280172afc2d4800100160062006c001000e5912001c00100322afc00680030022003c0cb80130cae007a009c011001e005a008c01d0262003400c89d90006023c04c82a50002008c9a3804505e20294311910d0026014c02a801102e60162009c001003a00644ec8003054a008c0228623221a4d1c052800d0132078403180c3005a05dc00940238002003400c89d900060a9455f800700ba04b400e811f02620494047809903c2008c48a86e1090a2e942b0807300e2128a011c001001a00644ec8003054a2afc003805d025a0074098808f01320784178815b0c4607dc469804d0002003400c89d900060a9455f800700ba007e096807a803b000400c89d900060a9455f80070155) (q (ReplayFast.packedGroup 2 0x16ec0068015007a009a007c00b0022004c0f0800e802b002c0048001230e004c0e88059002216a4058802f01ba2902009c0110006001c00081e9002a0c2417d806a802300240058001230e2afc00180190022075c0d8401180222afc00c84c7001200040059187000600bc0e880590056279c61f83490df2) (ReplayFast.packedGroup 1 0xda297c184800500fa000455f8135004100060008003001a010c0078009001600048c3801300220784003855d0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36173 : (runProg 6 (evenMask 217) (s36173,get4 s36173 0) p36173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h64 h78 h87 h88 h91 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4680 u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1861,Z5382,Z1861,Z1861⟩,⟨(R u113 Z2519 113),Z6874,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z164,Z3677,Z164,Z164⟩,⟨(R Z986 u91 91),(R Z4866 u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2006,(R Z5650 u124 124),Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z307,Z3875,Z307,Z307⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5078 u78 78) u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2178,(R Z5754 u96 96),Z2178,Z2178⟩,⟨Z2946,Z7557,Z2946,Z2946⟩⟩,⟨⟨Z466,(R (R Z4324 u27 27) u91 91),Z466,Z466⟩,⟨(R Z1516 u94 94),(R Z5198 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6270 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z773,(R Z4751 u78 78),Z773,Z773⟩,⟨Z1885,(R (R Z5449 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R (R Z6950 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z3733,Z187,Z187⟩,⟨(R u88 Z1022 88),(R Z4927 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2049,(R (R (R (R Z5668 u27 27) u91 91) u96 96) u120 120),Z2049,Z2049⟩,⟨Z2757,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4004 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1301 u91 91),(R Z5116 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2224 43),(R (R Z5776 u96 96) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2982,(R (R Z7770 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z505,(R (R (R Z4474 u27 27) u91 91) u96 96),Z505,Z505⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5251 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2337 45),(R (R Z6580 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4781 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1955,(R (R Z5503 u120 120) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2616 113),(R (R Z7044 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1077,(R (R (R Z4999 u27 27) u91 91) u124 124),Z1077,Z1077⟩,⟨Z2065,(R (R (R Z5684 u27 27) u91 91) u124 124),Z2065,Z2065⟩,⟨Z2790,Z7398,Z2790,Z2790⟩⟩,⟨⟨Z380,(R Z4108 u120 120),Z380,Z380⟩,⟨Z1341,(R (R Z5145 u78 78) u124 124),Z1341,Z1341⟩,⟨(R u43 Z2243 43),(R Z5803 u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3016 43),(R (R Z7789 u30 30) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4498 u27 27) u91 91) u120 120),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1770,(R (R Z5274 u96 96) u124 124),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6634,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z928,(R (R Z4841 u27 27) u91 91),Z928,Z928⟩,⟨Z1981,Z5602,Z1981,Z1981⟩,⟨Z2654,(R (R Z7143 u30 30) u94 94),Z2654,Z2654⟩⟩,⟨⟨Z270,Z3831,Z270,Z270⟩,⟨Z1127,(R Z5038 u120 120),Z1127,Z1127⟩,⟨Z2093,(R (R Z5700 u27 27) u91 91),Z2093,Z2093⟩,⟨Z2846,Z7474,Z2846,Z2846⟩⟩,⟨⟨Z397,(R (R Z4176 u78 78) u120 120),Z397,Z397⟩,⟨(R u28 Z1432 28),(R Z5167 u78 78),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u45 Z2299 45),Z6022,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z616 u92 92),(R Z4562 u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1818 107),(R (R (R Z5353 u27 27) u91 91) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2499 49),Z6786,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4708,Z724,Z724⟩,⟨Z1866,(R Z5387 u124 124),Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R Z6901 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z174,Z3684,Z174,Z174⟩,⟨Z993,Z4876,Z993,Z993⟩,⟨Z2021,(R (R Z5656 u27 27) u91 91),Z2021,Z2021⟩,⟨(R u113 Z2719 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3879,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5084 u78 78) u120 120),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2203,(R Z5761 u96 96),Z2203,Z2203⟩,⟨Z2959,(R (R Z7598 u30 30) u94 94),Z2959,Z2959⟩⟩,⟨⟨Z477,(R (R Z4424 u27 27) u91 91),Z477,Z477⟩,⟨Z1575,(R (R Z5210 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R (R Z6314 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,(R Z4757 u78 78),Z808,Z808⟩,⟨Z1889,(R (R Z5453 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u113 Z2557 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z192,Z3758,Z192,Z192⟩,⟨Z1031,(R (R Z4954 u27 27) u91 91),Z1031,Z1031⟩,⟨Z2053,(R (R Z5672 u27 27) u91 91),Z2053,Z2053⟩,⟨Z2770,(R Z7371 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z346 87),(R Z4036 u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1306 u91 91),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2228 107),(R (R (R Z5783 u96 96) u120 120) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2992,(R (R Z7774 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4480 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5255 u27 27) u91 91) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z6585 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4801 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1964,(R (R (R Z5588 u27 27) u91 91) u96 96),Z1964,Z1964⟩,⟨Z2633,(R Z7065 u16 16),Z2633,Z2633⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨Z1095,(R Z5009 u124 124),Z1095,Z1095⟩,⟨Z2069,(R (R Z5688 u27 27) u91 91),Z2069,Z2069⟩,⟨(R Z2809 u23 23),Z7408,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z384,(R Z4124 u78 78),Z384,Z384⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5151 u78 78) u96 96),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2247 43),Z5818,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u28 Z3061 28),Z7819,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4502 u27 27) u91 91) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1774,(R Z5282 u124 124),Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),Z6682,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z932,(R (R (R Z4845 u27 27) u91 91) u120 120),Z932,Z932⟩,⟨Z1985,(R Z5609 u96 96),Z1985,Z1985⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7193 u30 30) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z286,Z3847,Z286,Z286⟩,⟨(R u88 Z1137 88),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z2100 u120 120),(R (R (R Z5704 u27 27) u91 91) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7480,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z406,(R (R Z4206 u27 27) u91 91),Z406,Z406⟩,⟨(R u28 (R Z1437 u27 27) 28),(R Z5171 u78 78),(R u28 (R Z1437 u27 27) 28),(R u28 (R Z1437 u27 27) 28)⟩,⟨(R u45 Z2307 45),Z6074,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z625 45),(R (R Z4578 u96 96) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1830 107),(R (R Z5357 u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2507 113),Z6801,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z748 u16 16),(R Z4733 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1875,(R Z5414 u120 120),Z1875,Z1875⟩,⟨(R u49 Z2529 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z178,Z3707,Z178,Z178⟩,⟨(R u28 Z1003 28),(R Z4902 u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2034,(R (R (R Z5660 u27 27) u91 91) u124 124),Z2034,Z2034⟩,⟨Z2734,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z330,Z3883,Z330,Z330⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R Z5091 u78 78),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R u43 Z2212 43),(R (R Z5765 u96 96) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2965,(R (R Z7602 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z484,(R Z4454 u120 120),Z484,Z484⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5235 u27 27) u91 91),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨Z2329,(R (R Z6368 u30 30) u94 94),Z2329,Z2329⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4761 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u109 Z1918 109),(R Z5485 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),(R (R Z7004 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1051,(R (R Z4991 u27 27) u91 91),Z1051,Z1051⟩,⟨Z2057,(R (R (R Z5676 u27 27) u91 91) u120 120),Z2057,Z2057⟩,⟨Z2780,(R Z7379 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z357,Z4064,Z357,Z357⟩,⟨(R u28 Z1311 28),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u107 Z2233 107),Z5789,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2996 u124 124),(R (R Z7779 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4488 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1745,(R Z5265 u124 124),Z1745,Z1745⟩,⟨(R u109 Z2363 109),(R (R Z6590 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩⟩,⟨⟨⟨Z87,Z3611,Z87,Z87⟩,⟨Z906,Z4811,Z906,Z906⟩,⟨Z1968,(R (R Z5592 u27 27) u91 91),Z1968,Z1968⟩,⟨Z2646,Z7089,Z2646,Z2646⟩⟩,⟨⟨Z258,Z3817,Z258,Z258⟩,⟨Z1114,(R Z5015 u96 96),Z1114,Z1114⟩,⟨Z2077,(R (R Z5692 u27 27) u91 91),Z2077,Z2077⟩,⟨(R u87 Z2828 87),(R (R Z7453 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u88 Z389 88),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5156 u78 78) u96 96),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2251 43),(R Z5843 u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨Z602,(R (R Z4508 u27 27) u91 91),Z602,Z602⟩,⟨Z1779,Z5301,Z1779,Z1779⟩,⟨(R u128 Z2477 128),(R (R Z6755 u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4849 u96 96),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1989,(R (R Z5614 u96 96) u124 124),Z1989,Z1989⟩,⟨Z2681,(R (R Z7239 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u78 78),Z3860,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5066 u78 78),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5708 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2898 49),(R (R Z7531 u30 30) u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4240 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1490 u30 30),(R (R Z5179 u78 78) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z6134 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3158⟩,⟨⟨(R u109 Z659 109),Z4604,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1849,(R (R Z5361 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z753,Z4743,Z753,Z753⟩,⟨Z1879,(R (R Z5445 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2549 113),(R Z6930 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z183,Z3713,Z183,Z183⟩,⟨(R u88 Z1016 88),(R Z4914 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2044,(R (R (R Z5664 u27 27) u91 91) u96 96),Z2044,Z2044⟩,⟨Z2749,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2749,Z2749⟩⟩,⟨⟨Z335,(R Z3980 u78 78),Z335,Z335⟩,⟨(R Z1278 u27 27),(R (R Z5099 u78 78) u124 124),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2217 43),(R (R Z5770 u96 96) u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2971,(R (R Z7700 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z495,(R (R Z4470 u27 27) u91 91),Z495,Z495⟩,⟨Z1614,(R (R Z5247 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u45 Z2333 45),Z6514,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4767 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u109 Z1931 109),(R Z5491 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),Z7010,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1070 87),(R (R Z4995 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2061,(R (R Z5680 u27 27) u91 91),Z2061,Z2061⟩,⟨(R Z2784 u120 120),(R Z7388 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4076 u27 27) u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1321 28),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2239 107),Z5797,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3002 43),(R (R Z7784 u30 30) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4492 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1755,(R Z5270 u96 96),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6610,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z923,(R Z4828 u96 96),Z923,Z923⟩,⟨Z1973,(R (R Z5596 u27 27) u91 91),Z1973,Z1973⟩,⟨Z2650,(R (R Z7139 u30 30) u94 94),Z2650,Z2650⟩⟩,⟨⟨Z265,Z3827,Z265,Z265⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5019 u96 96),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2084,(R (R Z5696 u27 27) u91 91),Z2084,Z2084⟩,⟨(R u87 Z2833 87),(R (R Z7457 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4168 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u28 Z1428 28),(R Z5160 u78 78),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u107 Z2272 107),Z5974,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z612 u92 92),(R Z4541 u124 124),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1784,(R (R Z5315 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2490 49),(R Z6774 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩⟩,⟨⟨⟨Z160,Z3665,Z160,Z160⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4861 u96 96),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1993,(R Z5629 u124 124),Z1993,Z1993⟩,⟨(R u49 Z2693 49),(R (R Z7261 u30 30) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3866,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5070 u78 78) u124 124),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2172,(R Z5735 u124 124),Z2172,Z2172⟩,⟨(R u113 Z2928 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R (R Z4266 u27 27) u91 91),Z455,Z455⟩,⟨Z1510,(R Z5186 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2316 109),(R (R Z6198 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z665 u78 78),(R Z4636 u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1856,(R Z5375 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4692,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,Z5383,Z1862,Z1862⟩,⟨(R u113 Z2521 113),Z6875,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z165,Z3680,Z165,Z165⟩,⟨Z989,Z4868,Z989,Z989⟩,⟨Z2017,(R (R (R Z5653 u27 27) u91 91) u96 96),Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R Z7301 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z309,Z3876,Z309,Z309⟩,⟨(R u87 Z1186 87),(R Z5079 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2180,(R Z5756 u96 96),Z2180,Z2180⟩,⟨Z2949,Z7558,Z2949,Z2949⟩⟩,⟨⟨Z470,(R Z4357 u124 124),Z470,Z470⟩,⟨(R Z1517 u94 94),Z5199,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6272 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,(R Z4752 u78 78),Z774,Z774⟩,⟨Z1886,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2554 113),Z6953,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,Z3735,Z188,Z188⟩,⟨Z1025,(R Z4934 u124 124),Z1025,Z1025⟩,⟨Z2050,(R (R (R (R Z5669 u27 27) u91 91) u96 96) u124 124),Z2050,Z2050⟩,⟨Z2759,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u87 Z343 87),(R Z4010 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1302 u91 91),(R (R Z5117 u78 78) u96 96),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2225 43),(R Z5777 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,(R (R Z7771 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4475 u27 27) u91 91) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5252 u27 27) u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2338 45),(R (R Z6581 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4787 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1956,(R Z5504 u120 120),Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1082 87),(R (R Z5000 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2066,(R (R Z5685 u27 27) u91 91),Z2066,Z2066⟩,⟨Z2792,(R (R Z7402 u30 30) u94 94),Z2792,Z2792⟩⟩,⟨⟨Z381,(R Z4112 u124 124),Z381,Z381⟩,⟨Z1342,(R (R Z5148 u78 78) u96 96),Z1342,Z1342⟩,⟨(R u43 Z2244 43),(R Z5807 u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),(R (R Z7791 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z565,(R (R (R Z4499 u27 27) u91 91) u120 120),Z565,Z565⟩,⟨Z1771,(R Z5275 u96 96),Z1771,Z1771⟩,⟨Z2435,Z6638,Z2435,Z2435⟩,Z3345⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z929,(R (R Z4842 u27 27) u91 91),Z929,Z929⟩,⟨Z1982,Z5603,Z1982,Z1982⟩,⟨Z2664,Z7158,Z2664,Z2664⟩⟩,⟨⟨Z272,Z3832,Z272,Z272⟩,⟨Z1128,(R (R Z5051 u120 120) u124 124),Z1128,Z1128⟩,⟨(R Z2096 u120 120),(R (R Z5701 u27 27) u91 91),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2852,Z7475,Z2852,Z2852⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4178 u78 78) u124 124),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u28 Z1433 28),(R (R Z5168 u78 78) u120 120),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2300 45),(R Z6038 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z617 u92 92),(R Z4563 u96 96),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u107 Z1819 107),(R (R Z5354 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2500 49),Z6788,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z741,(R (R Z4712 u120 120) u124 124),Z741,Z741⟩,⟨Z1867,Z5389,Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z6902,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z175,Z3686,Z175,Z175⟩,⟨(R u28 Z997 28),(R Z4879 u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2022,(R (R Z5657 u27 27) u91 91),Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z7313 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3880,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5085 u78 78) u124 124),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2204,(R Z5762 u96 96),Z2204,Z2204⟩,⟨Z2960,(R (R Z7599 u30 30) u94 94),Z2960,Z2960⟩⟩,⟨⟨Z478,Z4426,Z478,Z478⟩,⟨Z1576,Z5214,Z1576,Z1576⟩,⟨(R u109 Z2326 109),(R (R Z6315 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,(R (R Z4758 u78 78) u96 96),Z810,Z810⟩,⟨Z1890,Z5456,Z1890,Z1890⟩,⟨(R u113 Z2558 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z193,Z3759,Z193,Z193⟩,⟨(R u88 Z1034 88),(R (R Z4979 u27 27) u91 91),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2054,(R (R Z5673 u27 27) u91 91),Z2054,Z2054⟩,⟨Z2777,(R Z7375 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z348,Z4044,Z348,Z348⟩,⟨Z1307,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1307,Z1307⟩,⟨(R u107 Z2229 107),(R (R Z5784 u96 96) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2993 u124 124),(R (R Z7776 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4482 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5256 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2358 109),(R (R Z6586 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z4802,Z883,Z883⟩,⟨Z1965,(R (R Z5589 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2639,(R (R Z7073 u30 30) u94 94),Z2639,Z2639⟩⟩,⟨⟨Z249,Z3810,Z249,Z249⟩,⟨Z1101,(R Z5012 u96 96),Z1101,Z1101⟩,⟨Z2071,(R (R (R Z5689 u27 27) u91 91) u120 120),Z2071,Z2071⟩,⟨(R Z2810 u23 23),(R (R Z7414 u30 30) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z386,(R Z4126 u78 78),Z386,Z386⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5152 u78 78) u96 96),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2248 43),(R Z5819 u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u28 Z3067 28),Z7834,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z592,(R (R (R Z4503 u27 27) u91 91) u124 124),Z592,Z592⟩,⟨Z1775,(R Z5289 u124 124),Z1775,Z1775⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6722 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z933,(R (R (R Z4846 u27 27) u91 91) u124 124),Z933,Z933⟩,⟨Z1986,(R Z5610 u96 96),Z1986,Z1986⟩,⟨(R Z2677 u120 120),Z7195,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨Z1140,(R (R Z5063 u78 78) u96 96),Z1140,Z1140⟩,⟨(R Z2101 u120 120),(R (R (R Z5705 u27 27) u91 91) u124 124),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7483,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4208 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1466,(R Z5173 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2308 45),Z6078,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z628 45),(R Z4588 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1833,(R (R Z5358 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z6803,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z749 u16 16),(R (R Z4739 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1876,(R (R Z5431 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u49 Z2530 49),(R Z6925 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z179,Z3708,Z179,Z179⟩,⟨(R u28 Z1004 28),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2035,(R (R Z5661 u27 27) u91 91),Z2035,Z2035⟩,⟨Z2736,(R Z7327 u16 16),Z2736,Z2736⟩⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,⟨Z1254,(R Z5094 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z5766 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2966,(R (R Z7603 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z485,(R Z4456 u120 120),Z485,Z485⟩,⟨(R (R Z1598 u23 23) u27 27),Z5236,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2330 45),(R (R Z6414 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4763 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u109 Z1924 109),Z5486,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R (R Z7005 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3763,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1063 u23 23),(R (R (R Z4992 u27 27) u91 91) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2058,(R (R (R Z5677 u27 27) u91 91) u124 124),Z2058,Z2058⟩,⟨(R Z2781 u120 120),(R Z7383 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z360,Z4072,Z360,Z360⟩,⟨Z1315,(R (R (R (R Z5134 u27 27) u78 78) u91 91) u120 120),Z1315,Z1315⟩,⟨(R u107 Z2234 107),Z5791,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2997,(R (R Z7780 u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4489 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1748,Z5267,Z1748,Z1748⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6594 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3319⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z907,Z4812,Z907,Z907⟩,⟨Z1969,(R (R Z5593 u27 27) u91 91),Z1969,Z1969⟩,⟨Z2647,(R (R Z7098 u30 30) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z261,Z3823,Z261,Z261⟩,⟨(R (R Z1116 u24 24) u30 30),(R Z5016 u96 96),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2079,(R (R Z5693 u27 27) u91 91),Z2079,Z2079⟩,⟨Z2830,(R (R Z7454 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z390,(R Z4158 u78 78),Z390,Z390⟩,⟨(R u28 Z1424 28),(R Z5157 u78 78),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u43 Z2252 43),(R Z5849 u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z604,(R (R Z4510 u27 27) u91 91),Z604,Z604⟩,⟨Z1780,(R (R Z5307 u120 120) u124 124),Z1780,Z1780⟩,⟨(R u128 Z2480 128),(R Z6764 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3375⟩⟩,⟨⟨⟨Z148,Z3654,Z148,Z148⟩,⟨(R (R Z958 u23 23) u27 27),Z4852,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1990,(R Z5615 u96 96),Z1990,Z1990⟩,⟨(R u49 Z2682 49),(R (R Z7258 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z3861,Z296,Z296⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5067 u78 78),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5709 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7532 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4241 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,(R (R Z5180 u78 78) u124 124),Z1492,Z1492⟩,⟨(R u45 Z2312 45),(R (R Z6136 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u109 Z660 109),(R Z4608 u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1850,(R (R Z5362 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z755,Z4744,Z755,Z755⟩,⟨Z1882,(R (R Z5446 u27 27) u91 91),Z1882,Z1882⟩,⟨(R u113 Z2550 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z184,Z3715,Z184,Z184⟩,⟨Z1018,(R Z4915 u78 78),Z1018,Z1018⟩,⟨Z2046,(R (R (R Z5665 u27 27) u91 91) u96 96),Z2046,Z2046⟩,⟨Z2750,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4001 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1286,(R Z5100 u78 78),Z1286,Z1286⟩,⟨(R u43 Z2218 43),(R (R Z5771 u96 96) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2972,(R (R Z7701 u30 30) u94 94),Z2972,Z2972⟩⟩,⟨⟨Z499,(R (R Z4471 u27 27) u91 91),Z499,Z499⟩,⟨(R u87 Z1618 87),(R (R (R Z5248 u27 27) u91 91) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),(R (R Z6570 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4769,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1939,Z5492,Z1939,Z1939⟩,⟨(R u113 Z2605 113),Z7022,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1071 87),(R (R Z4996 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2062,(R (R Z5681 u27 27) u91 91),Z2062,Z2062⟩,⟨(R Z2786 u120 120),(R Z7389 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4088,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u28 Z1322 28),(R (R Z5138 u78 78) u96 96),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2240 107),(R Z5798 u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3005 43),(R (R Z7785 u30 30) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4494 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,(R Z5271 u96 96),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6614,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,(R (R Z4838 u27 27) u91 91),Z924,Z924⟩,⟨Z1975,(R (R Z5597 u27 27) u91 91),Z1975,Z1975⟩,⟨Z2651,(R (R Z7140 u30 30) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z267,Z3828,Z267,Z267⟩,⟨(R u88 Z1122 88),Z5022,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2086,(R (R Z5697 u27 27) u91 91),Z2086,Z2086⟩,⟨(R Z2834 u120 120),(R (R Z7458 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z394,(R Z4170 u78 78),Z394,Z394⟩,⟨(R u28 Z1429 28),(R (R Z5161 u78 78) u120 120),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u107 Z2273 107),(R (R Z5994 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3124 45)⟩,⟨⟨Z613,(R Z4553 u96 96),Z613,Z613⟩,⟨(R u43 Z1789 43),(R (R Z5340 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),(R Z6775 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3385⟩⟩,⟨⟨⟨Z161,Z3671,Z161,Z161⟩,⟨(R u87 Z968 87),(R Z4863 u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1994,(R Z5634 u120 120),Z1994,Z1994⟩,⟨(R u49 Z2694 49),(R (R Z7263 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5071 u78 78),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2175,(R (R Z5747 u120 120) u124 124),Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,(R (R Z4268 u27 27) u91 91),Z459,Z459⟩,⟨(R Z1513 u94 94),(R (R (R Z5187 u78 78) u120 120) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2317 109),(R (R Z6200 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3185 128)⟩,⟨⟨Z676,Z4644,Z676,Z676⟩,⟨Z1858,(R Z5377 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z696 u30 30),(R Z4696 u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1863,Z5384,Z1863,Z1863⟩,⟨Z2522,(R Z6885 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z172,Z3682,Z172,Z172⟩,⟨(R u28 Z991 28),Z4869,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2018,(R (R Z5654 u27 27) u91 91),Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R Z7302 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z3877,Z315,Z315⟩,⟨(R u87 Z1190 87),(R Z5081 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2201,(R (R Z5757 u96 96) u120 120),Z2201,Z2201⟩,⟨Z2952,(R (R Z7579 u30 30) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z471,Z4366,Z471,Z471⟩,⟨Z1518,(R Z5204 u120 120),Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R Z6274 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z775,(R Z4753 u78 78),Z775,Z775⟩,⟨Z1887,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3739,Z189,Z189⟩,⟨(R u88 Z1027 88),(R (R Z4940 u27 27) u91 91),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2051,(R (R (R Z5670 u27 27) u91 91) u96 96),Z2051,Z2051⟩,⟨Z2768,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z344,(R Z4012 u96 96),Z344,Z344⟩,⟨(R Z1304 u91 91),(R (R (R Z5127 u27 27) u78 78) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2226 107),(R (R Z5779 u96 96) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2990,(R (R Z7772 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4476 u27 27) u91 91) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5253 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2339 45),(R (R Z6582 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4789 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1959,(R Z5506 u124 124),Z1959,Z1959⟩,⟨Z2626,(R Z7062 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1083 87),(R (R Z5001 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2067,(R (R Z5686 u27 27) u91 91),Z2067,Z2067⟩,⟨Z2793,Z7405,Z2793,Z2793⟩⟩,⟨⟨(R u88 Z382 88),Z4116,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,(R (R Z5149 u78 78) u96 96),Z1343,Z1343⟩,⟨(R u43 Z2245 43),(R Z5813 u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),(R (R Z7792 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u28 Z573 28),(R (R (R Z4500 u27 27) u91 91) u120 120),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1772,(R Z5276 u96 96),Z1772,Z1772⟩,⟨(R Z2456 u64 64),Z6646,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z930,(R (R Z4843 u27 27) u91 91),Z930,Z930⟩,⟨Z1983,(R Z5605 u124 124),Z1983,Z1983⟩,⟨Z2670,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z277,Z3842,Z277,Z277⟩,⟨(R u88 Z1133 88),(R Z5055 u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2098 u120 120),(R (R (R (R Z5702 u27 27) u91 91) u120 120) u124 124),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2861 u64 64),Z7476,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z4180 u78 78) u124 124),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u28 (R Z1434 u27 27) 28),(R (R Z5169 u78 78) u124 124),(R u28 (R Z1434 u27 27) 28),(R u28 (R Z1434 u27 27) 28)⟩,⟨(R u45 Z2301 45),(R (R Z6066 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z618,(R Z4570 u96 96),Z618,Z618⟩,⟨(R u107 Z1827 107),(R (R Z5355 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2505 49),Z6790,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),(R Z4718 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1873,(R Z5393 u120 120),Z1873,Z1873⟩,⟨(R u49 Z2527 49),(R (R Z6908 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3691,Z176,Z176⟩,⟨(R u28 Z998 28),(R Z4880 u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2023,(R (R Z5658 u27 27) u91 91),Z2023,Z2023⟩,⟨(R u113 Z2726 113),(R Z7315 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z328,Z3881,Z328,Z328⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z5087 u78 78),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2205,(R Z5763 u96 96),Z2205,Z2205⟩,⟨Z2962,(R (R Z7600 u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨Z480,(R Z4429 u96 96),Z480,Z480⟩,⟨Z1582,(R Z5218 u120 120),Z1582,Z1582⟩,⟨(R u109 Z2327 109),(R (R Z6316 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z812,(R Z4759 u78 78),Z812,Z812⟩,⟨(R u45 Z1892 45),(R Z5461 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2574,(R (R Z7002 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1039 u92 92),(R Z4981 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2055,(R (R Z5674 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2778,(R Z7377 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,⟨(R u28 Z1309 28),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u107 Z2230 107),(R (R Z5786 u96 96) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2994 u124 124),(R (R Z7777 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4484 u27 27) u91 91),Z512,Z512⟩,⟨Z1731,(R (R Z5257 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u109 Z2360 109),(R (R Z6587 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,(R Z4809 u120 120),Z904,Z904⟩,⟨Z1966,(R (R Z5590 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2640,Z7076,Z2640,Z2640⟩⟩,⟨⟨Z250,Z3811,Z250,Z250⟩,⟨Z1102,(R Z5013 u96 96),Z1102,Z1102⟩,⟨Z2072,(R (R (R Z5690 u27 27) u91 91) u124 124),Z2072,Z2072⟩,⟨(R Z2813 u23 23),Z7417,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u88 Z387 88),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5153 u78 78) u96 96) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),(R Z5828 u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u28 Z3072 28),Z7835,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨Z593,(R (R (R Z4504 u27 27) u91 91) u124 124),Z593,Z593⟩,⟨Z1776,(R Z5295 u124 124),Z1776,Z1776⟩,⟨(R (R Z2460 u16 16) u64 64),Z6724,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,(R (R Z4847 u27 27) u91 91),Z934,Z934⟩,⟨Z1987,(R Z5611 u96 96),Z1987,Z1987⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7206 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z292,Z3858,Z292,Z292⟩,⟨(R Z1146 u94 94),(R Z5064 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5706 u27 27) u91 91) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7492 u30 30) u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4222,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1477,(R (R Z5175 u78 78) u124 124),Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z6085,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z634 45),Z4592,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1837,(R (R (R Z5359 u27 27) u91 91) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z751,(R Z4741 u96 96),Z751,Z751⟩,⟨Z1877,(R (R Z5443 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u49 Z2531 49),(R Z6926 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,Z3710,Z181,Z181⟩,⟨Z1005,(R (R Z4911 u78 78) u96 96),Z1005,Z1005⟩,⟨Z2038,(R (R Z5662 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2747,(R Z7328 u16 16),Z2747,Z2747⟩⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,⟨Z1273,(R Z5095 u78 78),Z1273,Z1273⟩,⟨(R u43 Z2214 43),(R Z5767 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2968,(R (R Z7698 u30 30) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z488,(R Z4460 u124 124),Z488,Z488⟩,⟨(R u87 Z1612 87),(R Z5237 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2331 45),(R (R Z6416 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4764 u78 78) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u109 Z1925 109),Z5487,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1065 u23 23),(R (R Z4993 u27 27) u91 91),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2059,(R (R Z5678 u27 27) u91 91),Z2059,Z2059⟩,⟨(R Z2782 u120 120),(R Z7384 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z366,(R (R Z4074 u27 27) u91 91),Z366,Z366⟩,⟨Z1316,(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),Z1316,Z1316⟩,⟨(R u107 Z2237 107),(R Z5792 u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2998 u124 124),(R (R Z7782 u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4490 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1753,(R Z5268 u96 96),Z1753,Z1753⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6595 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,(R (R Z4826 u27 27) u91 91),Z908,Z908⟩,⟨Z1970,(R (R (R Z5594 u27 27) u91 91) u120 120),Z1970,Z1970⟩,⟨Z2648,(R (R Z7119 u30 30) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z262,Z3825,Z262,Z262⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z5017 u96 96) u120 120),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2080,(R (R (R Z5694 u27 27) u91 91) u120 120),Z2080,Z2080⟩,⟨(R u87 Z2831 87),(R (R Z7455 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4162 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u28 Z1425 28),(R Z5158 u78 78),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u107 Z2269 107),(R Z5851 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3113 45)⟩,⟨⟨Z606,(R (R Z4512 u27 27) u91 91),Z606,Z606⟩,⟨Z1781,(R Z5310 u124 124),Z1781,Z1781⟩,⟨(R u128 Z2481 128),(R Z6765 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3378⟩⟩,⟨⟨⟨Z158,Z3656,Z158,Z158⟩,⟨(R Z959 u23 23),(R Z4859 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1991,(R Z5616 u96 96),Z1991,Z1991⟩,⟨(R u49 Z2687 49),(R (R Z7259 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3862,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5068 u78 78),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5714 u96 96) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7533 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4243 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R Z5181 u78 78),Z1504,Z1504⟩,⟨(R u109 Z2314 109),(R Z6170 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u109 Z663 109),(R Z4612 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1852,(R Z5373 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2513 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z756,(R Z4747 u120 120),Z756,Z756⟩,⟨Z1883,(R (R Z5447 u27 27) u91 91),Z1883,Z1883⟩,⟨(R u113 Z2551 113),Z6939,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z3716,Z185,Z185⟩,⟨Z1019,(R (R Z4918 u78 78) u124 124),Z1019,Z1019⟩,⟨Z2047,(R (R (R Z5666 u27 27) u91 91) u96 96),Z2047,Z2047⟩,⟨Z2754,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4002 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1287,(R Z5101 u78 78),Z1287,Z1287⟩,⟨(R u43 Z2222 43),(R Z5772 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2978,(R (R Z7703 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z500,(R (R Z4472 u27 27) u91 91),Z500,Z500⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5249 u27 27) u91 91),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u45 Z2335 45),(R (R Z6574 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4772 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,Z5493,Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z7023,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3771,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1072 87),(R (R Z4997 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2063,(R (R Z5682 u27 27) u91 91),Z2063,Z2063⟩,⟨Z2787,(R Z7390 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4100,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 Z1323 28),(R Z5141 u78 78),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u107 Z2241 107),Z5801,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3007 43),(R (R Z7787 u30 30) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4496 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,(R Z5272 u96 96),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6618,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3327⟩⟩,⟨⟨⟨Z113,Z3619,Z113,Z113⟩,⟨Z926,(R (R (R Z4839 u27 27) u91 91) u96 96),Z926,Z926⟩,⟨Z1976,(R Z5598 u96 96),Z1976,Z1976⟩,⟨Z2652,(R (R Z7141 u30 30) u94 94),Z2652,Z2652⟩⟩,⟨⟨Z268,Z3829,Z268,Z268⟩,⟨(R u88 Z1124 88),Z5023,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2088,(R (R (R Z5698 u27 27) u91 91) u120 120),Z2088,Z2088⟩,⟨Z2841,(R (R Z7459 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u88 Z395 88),(R Z4172 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u28 Z1430 28),(R (R Z5162 u78 78) u124 124),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2275 107),(R (R Z5996 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z614 u92 92),(R Z4558 u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1807,(R Z5342 u96 96),Z1807,Z1807⟩,⟨(R u49 Z2495 49),Z6779,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3388⟩⟩,⟨⟨⟨Z162,Z3672,Z162,Z162⟩,⟨(R u87 Z969 87),(R (R Z4864 u96 96) u120 120),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1995,(R Z5635 u124 124),Z1995,Z1995⟩,⟨(R u49 Z2700 49),Z7278,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z302,Z3873,Z302,Z302⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5072 u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2176,(R Z5750 u124 124),Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R (R Z7537 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z460,(R Z4274 u96 96),Z460,Z460⟩,⟨(R Z1514 u94 94),(R (R Z5188 u78 78) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2318 109),Z6206,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3186 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4656,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1859,(R (R Z5378 u96 96) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4700 u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1864,(R Z5386 u120 120),Z1864,Z1864⟩,⟨(R u49 Z2523 49),(R (R Z6892 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z173,Z3683,Z173,Z173⟩,⟨Z992,(R Z4872 u120 120),Z992,Z992⟩,⟨Z2020,(R (R Z5655 u27 27) u91 91),Z2020,Z2020⟩,⟨(R u113 Z2718 113),(R Z7303 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3878,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1200 87),(R Z5083 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2202,(R (R Z5758 u96 96) u124 124),Z2202,Z2202⟩,⟨Z2958,(R (R Z7597 u30 30) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z472,(R (R Z4422 u27 27) u91 91),Z472,Z472⟩,⟨Z1572,(R Z5205 u124 124),Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R (R Z6313 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z776,(R (R (R Z4756 u27 27) u78 78) u91 91),Z776,Z776⟩,⟨Z1888,(R (R Z5452 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u113 Z2556 113),Z6965,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,Z3756,Z190,Z190⟩,⟨(R u88 Z1028 88),(R Z4942 u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2052,(R (R (R Z5671 u27 27) u91 91) u96 96),Z2052,Z2052⟩,⟨Z2769,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z345 87),Z4016,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1305,(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),Z1305,Z1305⟩,⟨(R u107 Z2227 107),(R (R Z5780 u96 96) u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2991,(R (R Z7773 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4478 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5254 u27 27) u91 91) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2356 109),(R (R Z6584 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4792,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,(R (R Z5587 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2628,(R Z7063 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨Z1093,(R Z5002 u96 96),Z1093,Z1093⟩,⟨Z2068,(R (R Z5687 u27 27) u91 91),Z2068,Z2068⟩,⟨Z2795,Z7406,Z2795,Z2795⟩⟩,⟨⟨Z383,Z4120,Z383,Z383⟩,⟨Z1353,(R (R Z5150 u78 78) u96 96),Z1353,Z1353⟩,⟨(R u43 Z2246 43),(R Z5814 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7818,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u28 Z579 28),(R (R (R Z4501 u27 27) u91 91) u124 124),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1773,(R Z5281 u120 120),Z1773,Z1773⟩,⟨(R Z2457 u16 16),Z6658,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z931,(R (R Z4844 u27 27) u91 91),Z931,Z931⟩,⟨Z1984,(R Z5608 u96 96),Z1984,Z1984⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7184 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z283,Z3843,Z283,Z283⟩,⟨(R u88 Z1134 88),(R Z5057 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2099 u120 120),(R (R (R Z5703 u27 27) u91 91) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7479,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z401,(R Z4188 u78 78),Z401,Z401⟩,⟨(R u28 (R Z1435 u27 27) 28),(R Z5170 u78 78),(R u28 (R Z1435 u27 27) 28),(R u28 (R Z1435 u27 27) 28)⟩,⟨(R u45 Z2306 45),(R (R Z6068 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z622 45),(R (R Z4574 u96 96) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1828 107),(R (R Z5356 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2506 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z747 u16 16),(R Z4720 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1874,(R Z5394 u124 124),Z1874,Z1874⟩,⟨(R u49 Z2528 49),Z6910,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,Z3696,Z177,Z177⟩,⟨Z999,(R Z4885 u120 120),Z999,Z999⟩,⟨Z2032,(R (R (R Z5659 u27 27) u91 91) u120 120),Z2032,Z2032⟩,⟨Z2731,(R Z7316 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z329 87),Z3882,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 Z1239 88),(R (R (R Z5090 u27 27) u78 78) u91 91),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2206,(R (R Z5764 u96 96) u120 120),Z2206,Z2206⟩,⟨Z2963,(R (R Z7601 u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨Z483,(R Z4431 u96 96),Z483,Z483⟩,⟨Z1588,Z5220,Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R (R Z6366 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z821,(R Z4760 u78 78),Z821,Z821⟩,⟨Z1913,(R Z5484 u120 120),Z1913,Z1913⟩,⟨(R u49 Z2576 49),(R (R Z7003 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R Z4988 u124 124),Z1042,Z1042⟩,⟨Z2056,(R (R Z5675 u27 27) u91 91),Z2056,Z2056⟩,⟨Z2779,(R Z7378 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z354,(R Z4052 u78 78),Z354,Z354⟩,⟨(R u28 Z1310 28),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u107 Z2232 107),(R (R Z5787 u96 96) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2995 u124 124),(R (R Z7778 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4486 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1742,(R Z5258 u96 96),Z1742,Z1742⟩,⟨(R u109 Z2361 109),(R (R Z6588 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3609,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,(R Z4810 u124 124),Z905,Z905⟩,⟨Z1967,(R (R Z5591 u27 27) u91 91),Z1967,Z1967⟩,⟨Z2645,(R (R Z7086 u30 30) u94 94),Z2645,Z2645⟩⟩,⟨⟨Z255,Z3813,Z255,Z255⟩,⟨Z1105,(R Z5014 u96 96),Z1105,Z1105⟩,⟨Z2076,(R (R Z5691 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2827,(R (R Z7435 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z388,(R (R (R Z4143 u27 27) u78 78) u91 91),Z388,Z388⟩,⟨(R Z1358 u94 94),(R (R (R Z5154 u78 78) u96 96) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2250 43),(R Z5839 u120 120),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z596,(R (R Z4506 u27 27) u91 91),Z596,Z596⟩,⟨Z1778,(R Z5300 u124 124),Z1778,Z1778⟩,⟨(R u128 Z2475 128),(R (R Z6739 u30 30) u94 94),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3372⟩⟩,⟨⟨⟨Z139,Z3652,Z139,Z139⟩,⟨Z936,(R (R Z4848 u27 27) u91 91),Z936,Z936⟩,⟨Z1988,(R (R Z5613 u96 96) u120 120),Z1988,Z1988⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7218 u30 30) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3859,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5065 u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5707 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,(R (R Z7513 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1489 u30 30),(R Z5176 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2310 45),Z6086,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z657 109),Z4600,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1841,(R (R (R Z5360 u27 27) u91 91) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2510 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z752,Z4742,Z752,Z752⟩,⟨Z1878,(R (R (R Z5444 u27 27) u91 91) u96 96),Z1878,Z1878⟩,⟨(R u49 Z2532 49),(R Z6928 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,Z3712,Z182,Z182⟩,⟨(R u28 Z1009 28),(R Z4913 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2043,(R (R (R Z5663 u27 27) u91 91) u96 96),Z2043,Z2043⟩,⟨Z2748,(R Z7330 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z334 87),Z3886,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1276 u27 27),(R (R Z5098 u78 78) u120 120),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2216 43),(R Z5769 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2970,(R (R Z7699 u30 30) u94 94),Z2970,Z2970⟩⟩,⟨⟨Z489,(R (R Z4469 u27 27) u91 91),Z489,Z489⟩,⟨(R u87 Z1613 87),(R Z5244 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2332 45),(R (R Z6498 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3530,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z828 u96 96),(R (R Z4765 u78 78) u124 124),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u109 Z1930 109),(R Z5490 u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1068 u23 23),(R (R Z4994 u27 27) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2060,(R (R Z5679 u27 27) u91 91),Z2060,Z2060⟩,⟨(R Z2783 u120 120),(R Z7386 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4075 u27 27) u91 91),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1317,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1317,Z1317⟩,⟨(R u107 Z2238 107),Z5796,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,(R (R Z7783 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4491 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,(R Z5269 u96 96),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6606,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,Z4827,Z920,Z920⟩,⟨Z1972,(R (R (R Z5595 u27 27) u91 91) u124 124),Z1972,Z1972⟩,⟨Z2649,(R (R Z7138 u30 30) u94 94),Z2649,Z2649⟩⟩,⟨⟨Z263,Z3826,Z263,Z263⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z5018 u96 96) u124 124),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2082,(R (R (R Z5695 u27 27) u91 91) u124 124),Z2082,Z2082⟩,⟨(R u87 Z2832 87),(R (R Z7456 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z392,(R Z4166 u78 78),Z392,Z392⟩,⟨(R u28 Z1426 28),(R Z5159 u78 78),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u107 Z2270 107),(R Z5858 u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z609,Z4536,Z609,Z609⟩,⟨Z1782,(R Z5311 u124 124),Z1782,Z1782⟩,⟨Z2483,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2483,Z2483⟩,Z3382⟩⟩,⟨⟨⟨Z159,Z3658,Z159,Z159⟩,⟨(R Z960 u27 27),(R Z4860 u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1992,(R Z5628 u120 120),Z1992,Z1992⟩,⟨(R u49 Z2688 49),(R (R Z7260 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3863,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5069 u78 78) u120 120),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2155,(R Z5729 u124 124),Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R (R Z7534 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4252,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1509,(R (R Z5183 u78 78) u120 120),Z1509,Z1509⟩,⟨(R u109 Z2315 109),Z6178,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u109 Z664 109),Z4620,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1853,(R Z5374 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z772,(R Z4748 u124 124),Z772,Z772⟩,⟨Z1884,(R (R Z5448 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u113 Z2552 113),Z6940,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z186,Z3719,Z186,Z186⟩,⟨(R u88 Z1021 88),(R (R Z4925 u27 27) u91 91),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2048,(R (R (R Z5667 u27 27) u91 91) u96 96),Z2048,Z2048⟩,⟨Z2755,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2755,Z2755⟩⟩,⟨⟨Z341,(R (R Z4003 u27 27) u91 91),Z341,Z341⟩,⟨Z1299,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1299,Z1299⟩,⟨(R u43 Z2223 43),(R (R Z5775 u96 96) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2979,(R (R Z7769 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z501,(R (R (R Z4473 u27 27) u91 91) u96 96),Z501,Z501⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5250 u27 27) u91 91),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R (R Z6578 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4774 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1949,(R Z5495 u120 120),Z1949,Z1949⟩,⟨(R u113 Z2613 113),Z7024,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1076,(R (R (R Z4998 u27 27) u91 91) u120 120),Z1076,Z1076⟩,⟨Z2064,(R (R (R Z5683 u27 27) u91 91) u120 120),Z2064,Z2064⟩,⟨Z2789,(R Z7393 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4104,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R Z5142 u78 78),Z1327,Z1327⟩,⟨Z2242,Z5802,Z2242,Z2242⟩,⟨(R u43 Z3011 43),(R (R Z7788 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4497 u27 27) u91 91) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1769,(R (R Z5273 u96 96) u120 120),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6630,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R (R Z4840 u27 27) u91 91),Z927,Z927⟩,⟨Z1979,Z5601,Z1979,Z1979⟩,⟨Z2653,(R (R Z7142 u30 30) u94 94),Z2653,Z2653⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨(R u88 Z1125 88),(R Z5025 u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2090,(R (R (R Z5699 u27 27) u91 91) u124 124),Z2090,Z2090⟩,⟨Z2843,Z7468,Z2843,Z2843⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4174 u78 78) u120 120),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u28 Z1431 28),(R Z5165 u78 78),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u107 Z2277 107),Z6010,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z615 u92 92),(R Z4561 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z5352 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2496 49),(R (R Z6784 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3390⟩⟩,⟨⟨⟨Z163,Z3675,Z163,Z163⟩,⟨(R u87 Z981 87),(R (R Z4865 u96 96) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1996,(R (R Z5647 u120 120) u124 124),Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R Z7293 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,Z3874,Z305,Z305⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2177,(R Z5753 u96 96),Z2177,Z2177⟩,⟨Z2942,Z7552,Z2942,Z2942⟩⟩,⟨⟨Z463,(R (R Z4322 u27 27) u91 91),Z463,Z463⟩,⟨(R Z1515 u94 94),(R (R Z5196 u27 27) u91 91),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2320 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3189⟩,⟨⟨(R Z693 u16 16),Z4676,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1860,(R (R Z5379 u96 96) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36173 ok36173)
