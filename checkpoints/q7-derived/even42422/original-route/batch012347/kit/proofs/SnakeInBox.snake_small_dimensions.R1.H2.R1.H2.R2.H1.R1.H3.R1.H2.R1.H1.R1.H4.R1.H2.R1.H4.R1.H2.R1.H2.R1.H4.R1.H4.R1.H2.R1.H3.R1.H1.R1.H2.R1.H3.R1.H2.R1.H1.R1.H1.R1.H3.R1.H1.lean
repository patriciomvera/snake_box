import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s36851 : Store4 := (N (N (N (N (N (L 3589 202035 7330049980126216 3589) (L 8174891678910600 28505333844 16243346167864 8174891678910600) (L 10891859469 17342305170462 10891859469 10891859469) (L 28628523 14044572457024 28628523 28628523)) (N (L 9293625257364484 199017 23906509836 9293625257364484) (L 8527424342803602 28491950126 17623379136592 8527424342803602) (L 108115 25008586810 108115 108115) (L 15195230769 15349175054344 15195230769 15195230769)) (N (L 14317311564936 51191920 8177087061991438 14317311564936) (L 95803 20430470168 95803 95803) (L 47643 17068245184576 47643 47643) (L 34559355625 34418280484 34559355625 34559355625)) (N (L 38394410006 27693980739 17615852953642 38394410006) (L 28642218693 14039199553560 28642218693 28642218693) (L 8530729332999330 33317511214 8530729332999330 8530729332999330) (L 207763 34418290744 207763 207763))) (N (N (L 99975 209815 14319188221960 99975) (L 16105366963338 20438866968 17624178154552 16105366963338) (L 31863445189 27405621278 31863445189 31863445189) (L 15195231821 14045642004552 15195231821 15195231821)) (N (L 7048438653193348 219505 67206156 7048438653193348) (L 93751 14043775539258 93751 93751) (L 8600134121530564 27424514124 8600134121530564 8600134121530564) (L 125557 28366627852 125557 125557)) (N (L 40184467 21917384728 8388194101403668 40184467) (L 17205419664538 14591654406168 17205419664538 17205419664538) (L 108187 28499304532 108187 108187) (L 32831035 14524550246442 32831035 32831035)) (N (L 84517 33337176110 13081442807856 84517) (L 27041351 17337741795352 27041351 27041351) (L 64346853 8879680366084150 64346853 64346853) (L 206093 32002374766 206093 206093))) (N (N (L 18106885 211277 17624165571592 18106885) (L 14911036943 27418204190 16248963387452 14911036943) (L 11759150178274318 24472801334 11759150178274318 11759150178274318) (L 17349179197612 17344184246344 17349179197612 17349179197612)) (N (L 35973764100 211325 6203738553337870 35973764100) (L 33201942195 26881351752 33201942195 33201942195) (L 126681 24472742958 126681 126681) (L 34022484709 32807643148 34022484709 34022484709)) (N (L 14433815 26222821406 34402760740 14433815) (L 98881 6556820569615384 98881 98881) (L 113357 24989692974 113357 113357) (L 13378667731269692 29980450864 13378667731269692 13378667731269692)) (N (L 10351220965000198 17068651507770 7331842055243824 10351220965000198) (L 14112033289 25009615902 14112033289 14112033289) (L 61198023 17066889371702 61198023 61198023) (L 210207 34422236782 210207 210207))) (N (N (L 37556871 210267 22295890956 37556871) (L 25816291496 33330110584 34421701740 25816291496) (L 15192072783 27692932142 15192072783 15192072783) (L 29150767 17070110597198 29150767 29150767)) (N (L 27821153927 37783070 17615845613582 27821153927) (L 48590505 33323806816 48590505 48590505) (L 23374361 14593001826358 23374361 23374361) (L 31247927 14522665423892 31247927 31247927)) (N (L 56963733 25008571962 7330466323521574 56963733) (L 99907 8879264022688792 99907 99907) (L 58947 17344184225838 58947 58947) (L 34560406209 16795918985266 34560406209 34560406209)) (N (L 23800925833 26894721096 17624981366832 23800925833) (L 8177645701663940 25189406 8177645701663940 8177645701663940) (L 33481412297 14043762956346 33481412297 33481412297) (L 208167 9776435043336 208167 208167)))) (N (N (N (L 17927 214327 8385993467518984 17927) (L 10488934797427722 29409315 7331843128985656 10488934797427722) (L 12503521805 14594320924702 12503521805 12503521805) (L 62773995 8880643780942912 62773995 62773995)) (N (L 27015844487 207209 14318368223244 27015844487) (L 47008405 33860679726 8390129521055848 47008405) (L 109267 14044587137088 109267 109267) (L 12955629021876272 14311926571016 12955629021876272 12955629021876272)) (N (L 13381139 20410285080 17623361835022 13381139) (L 16524801579 22588447768 16524801579 16524801579) (L 63003 26888691784 63003 63003) (L 33484550841 14523743888422 33484550841 33484550841)) (N (L 78481 45146179 34404333610 78481) (L 28641168005 7473263518194712 28641168005 28641168005) (L 27576901 7190418176373814 27576901 27576901) (L 220075 31193878588 220075 220075))) (N (N (L 99987 219457 8176261622958088 99987) (L 31856089765 14588967954456 31725246524 31856089765) (L 31867640517 17070110579742 31867640517 31867640517) (L 12815647716463716 14183080959048 12815647716463716 12815647716463716)) (N (L 71179 202101 34411153420 71179) (L 10911011033336854 17067432538170 10911011033336854 10911011033336854) (L 8600133718083732 27692949582 8600133718083732 8600133718083732) (L 16808995413 55343116 16808995413 16808995413)) (N (L 55915157 26212360216 6907566392101924 55915157) (L 42429610554 17340433496088 42429610554 42429610554) (L 8811378329097370 33868019808 8811378329097370 8811378329097370) (L 66451187 14526160865322 66451187 66451187)) (N (L 20079518696452 13426115510326 17616928272432 20079518696452) (L 52792967 24471694366 52792967 52792967) (L 64342693 8880230121902134 64342693 64342693) (L 203023 14527778299972 203023 203023))) (N (N (L 43330181 215375 14312731057164 43330181) (L 14910508559 33323806750 16799258171452 14910508559) (L 32132404879 27425591372 32132404879 32132404879) (L 17349177612460 14595938887756 17349177612460 17349177612460)) (N (L 18427023725572 221565 8385169639098382 18427023725572) (L 8668436978558102 14595947276364 8668436978558102 8668436978558102) (L 108183 27425544238 108183 108183) (L 65399509 14522663851022 65399509 65399509)) (N (L 48049811 28505319454 8387371615160356 48049811) (L 42966743088 12527371054104 42966743088 42966743088) (L 24202299093072 14044563013678 24202299093072 24202299093072) (L 34560404205 16246162642992 34560404205 34560404205)) (N (L 31052354215 25812582464 17618538891312 31052354215) (L 5912387943877872648 27693980702 5912387943877872648 5912387943877872648) (L 64868007 7190831030108218 64868007 64868007) (L 218399 9776422983688 218399 218399))) (N (N (L 39657095 211297 16240104983564 39657095) (L 91699 25009659962 8317831799152708 91699) (L 15192072777 33330098222 15192072777 15192072777) (L 62772454 17070915903572 62772454 62772454)) (N (L 27686674054 24465409590 17616919359502 27686674054) (L 24878338713 17350631946360 24878338713 24878338713) (L 31765065 17341780916278 31765065 31765065) (L 64874167 14522669618212 64874167 64874167)) (N (L 8140307 51204208 15965226039334 8140307) (L 101059 7472301445513240 101059 101059) (L 124645 14596199980078 124645 124645) (L 67500224 29980454968 67500224 67500224)) (N (L 24876765861 27431583820 34409636914 24876765861) (L 8177645701663880 13218583964702 8177645701663880 8177645701663880) (L 33481411241 8881055292500026 33481411241 33481411241) (L 204075 8383657005292552 204075 204075)))) (N (N (N (L 4650039322884967428 205113 17616917786632 4650039322884967428) (L 25144153739 33855422499 8177092699136056 25144153739) (L 14649952781 17343110479902 14649952781 14649952781) (L 65920747 8881056097806400 65920747 65920747)) (N (L 27015844485 204141 49838092 27015844485) (L 64320165 14043238668342 17624191786092 64320165) (L 109141 25813901376 109141 109141) (L 124531 29969360908 124531 124531)) (N (L 47003283 12802241360920 6203739358644244 47003283) (L 25684698795 22588473368 25684698795 25684698795) (L 113355 27425554508 113355 113355) (L 9024343486091448 29974100006 9024343486091448 9024343486091448)) (N (L 18979 26222821422 7331841249937450 18979) (L 7473132551373956 14588955371544 7473132551373956 7473132551373956) (L 28625445 8879268049220662 28625445 28625445) (L 200969 32002333756 200969 200969))) (N (N (L 5509637 200005 8317823746088968 5509637) (L 31721609898 17337747044376 15969252575292 31721609898) (L 16247378252996 17345794844702 16247378252996 16247378252996) (L 34019333837 14595397822536 34019333837 34019333837)) (N (L 19667467 211321 34414305292 19667467) (L 10915271776422934 25807601728 10915271776422934 10915271776422934) (L 42519 17070928490580 42519 42519) (L 13096848487663700 29981968396 13096848487663700 13096848487663700)) (N (L 55913093 44123678 8174890991509540 55913093) (L 42445340733 13764315339800 42445340733 42445340733) (L 32817757 13768341875758 32817757 32817757) (L 65918651 16383600024618 65918651 65918651)) (N (L 60117669 24457014307 16241447172144 60117669) (L 102985 27424495646 102985 102985) (L 31248999 7473267544726582 31248999 31248999) (L 202005 15971293122640 202005 202005))) (N (N (L 69127 201041 13488899500044 69127) (L 40818991662 24471740470 14320007684164 40818991662) (L 8389164252630158 45174896 8389164252630158 8389164252630158) (L 15195754063 17344721109068 15195754063 15195754063)) (N (L 10611334667 215423 17614503431182 10611334667) (L 8739122713 17344726366284 8739122713 8739122713) (L 126663 45146158 126663 126663) (L 8883537143515348 15349176627214 8883537143515348 8883537143515348)) (N (L 7656974857 51175454 8599302482993188 7656974857) (L 50691761 6768201681630232 50691761 50691761) (L 52837 25799196718 52837 52837) (L 17626208790748 34415140912 17626208790748 17626208790748)) (N (L 15828072088710 25799198272 8599304093605936 15828072088710) (L 31327621829 33331146782 31327621829 31327621829) (L 15194181193 13219133423674 15194181193 15194181193) (L 202021 14311925749768 202021 202021))) (N (N (L 52252295 218465 12668020744204 52252295) (L 10774259677545490 27694014542 8600956045414468 10774259677545490) (L 28105874121 14593000777782 28105874121 28105874121) (L 32139496654 33855430752 32139496654 32139496654)) (N (L 28089589385 27700043854 16374323247118 28089589385) (L 50688665 12527360031768 50688665 50688665) (L 65385173 25009643578 65385173 65385173) (L 16271600185 15349182394404 16271600185 16271600185)) (N (L 79499 24472742947 17618536269862 79499) (L 11428729413 8879676339552280 11428729413 11428729413) (L 124647 17344989535278 124647 124647) (L 199555 15971286831160 199555 199555)) (N (L 31321313957 27700019278 17624981891122 31321313957) (L 20223499 17341768297502 20223499 20223499) (L 17073763371176 17067426242618 17073763371176 17073763371176) (L 220463 5851894024521736 220463 220463)))) (N (N (N (L 83589 199997 15961199507464 83589) (L 12804953031818 33874049136 17620151607352 12804953031818) (L 5984586550283113484 26872942622 5984586550283113484 5984586550283113484) (L 61707947 17068231548992 61707947 61707947)) (N (L 27022140041 209263 31972685836 27022140041) (L 32797451428 17066895667254 32797451428 32797451428) (L 6128138514200037396 26887635016 6128138514200037396 6128138514200037396) (L 6669628066400871474 28364526604 6669628066400871474 6669628066400871474)) (N (L 11415071237 14182424550424 14313536387092 11415071237) (L 33738815147 12804947997720 33738815147 33738815147) (L 128735 27693989966 128735 128735) (L 9024343214502072 16246160021542 9024343214502072 9024343214502072)) (N (L 84643 28496930862 17624174484522 84643) (L 101959 20430503960 101959 101959) (L 62247653 7472305472045110 62247653 62247653) (L 198925 67216956 198925 198925))) (N (N (L 9705989 209221 8319473013542920 9705989) (L 6589011471 24465402910 15970863194172 6589011471) (L 10622897679 33317511198 10622897679 10622897679) (L 34019330733 26872954952 34019330733 34019330733)) (N (L 53288587 219513 34422184972 53288587) (L 25684176551 14045654587464 25684176551 25684176551) (L 12041175985327126 33866971232 12041175985327126 12041175985327126) (L 33484564181 31197024268 33484564181 33484564181)) (N (L 6565383 24470383646 13081439662116 6565383) (L 25819968694 20426284056 25819968694 25819968694) (L 58043085 24452820014 58043085 58043085) (L 16807934525 15348380230704 16807934525 16807934525)) (N (L 85543 14182433463354 14319198707760 85543) (L 14112034313 44097566 14112034313 14112034313) (L 31247911 8740317266225206 31247911 31247911) (L 213273 16386966215788 213273 213273))) (N (N (L 10231303 217429 14315683858444 10231303) (L 40831582257 27692965966 16245763659856 40831582257) (L 13040393805 25008567342 13040393805 13040393805) (L 15195741743 8881057976854606 15195741743 15195741743)) (N (L 9502945590383622 33337176099 6908250634084366 9502945590383622) (L 21449081646104 28491964500 21449081646104 21449081646104) (L 111193 13218612281398 111193 111193) (L 61043 14312731877390 61043 61043)) (N (L 5047131659050690568 45174947 17623904475172 5047131659050690568) (L 34544644785 7471889128649752 34544644785 34544644785) (L 54887 14595394670638 54887 54887) (L 51303214190 29980451890 51303214190 51303214190)) (N (L 24874667685 14045667956808 17623370747952 24874667685) (L 31325522569 26862443550 31325522569 31325522569) (L 12674084653025352 13768885047354 12674084653025352 12674084653025352) (L 197927 34395396104 197927 197927))) (N (N (L 9804452357 202083 15966568210444 9804452357) (L 49112723 33331159160 17624986609732 49112723) (L 28105611464 13219148103738 28105611464 28105611464) (L 15195755089 15346490689544 15195755089 15195755089)) (N (L 46473865 42803296 34409618446 46473865) (L 65368729 14039194287128 65368729 65368729) (L 65385113 14182027140160 65385113 65385113) (L 13237654827085880 15352403632164 13237654827085880 13237654827085880)) (N (L 79509 25814926912 6486041923969066 79509) (L 11428727301 13764325838872 11428727301 11428727301) (L 120515 17345794844718 120515 120515) (L 203659 16795920558136 203659 203659)) (N (L 31319216777 28479367203 16242520913976 31319216777) (L 61710027 14593515615262 61710027 61710027) (L 17073762832552 13769690353728 17073762832552 17073762832552) (L 207153 8385168833792008 207153 207153))))) (N (N (N (N (L 5637 205107 6908249828777992 5637) (L 8175442375036040 17070927179860 16380785122360 8175442375036040) (L 10354461197 13769684058142 10354461197 10354461197) (L 29152811 8880506341988416 29152811 29152811)) (N (L 18151611830790 201065 15966836646924 18151611830790) (L 48588453 37797934 8390126299830352 48588453) (L 43603 25008595002 43603 43603) (L 15195218481 28355622920 15195218481 15195218481)) (N (L 75283 33323806787 8599299530203150 75283) (L 8202774059 17062862797848 8202774059 8202774059) (L 42523 17343123093568 42523 42523) (L 34559355577 14522670142502 34559355577 34559355577)) (N (L 38394409998 27700058190 17616926699562 38394409998) (L 30789702341 14039203747864 30789702341 30789702341) (L 117349 17350626701358 117349 117349) (L 209815 58555452 209815 209815))) (N (N (L 75403 211265 15968455675912 75403) (L 23801976485 12527383637016 17624983463992 23801976485) (L 29717011141 17069842143262 29717011141 29717011141) (L 16805844557 14045646198856 16805844557 16805844557)) (N (L 7048439726935172 214387 14319978842124 7048439726935172) (L 7664854567 14593531357242 7664854567 7664854567) (L 7755433910044820 17069854748748 7755433910044820 7755433910044820) (L 16808995443 29977240588 16808995443 16808995443)) (N (L 76435 20426294808 8599300335509524 76435) (L 17205419660442 23125344280 17205419660442 17205419660442) (L 128715 17070929539156 128715 128715) (L 63091 28364535850 63091 63091)) (N (L 39201293316 12806265531427 7331017421516848 39201293316) (L 5876288089845695494 8883524630278168 5876288089845695494 5876288089845695494) (L 62245573 7261748993757238 62245573 62245573) (L 208141 32807681140 208141 208141))) (N (N (L 39129733 212301 11426502024204 39129733) (L 6319525391 28491950110 16386402865212 6319525391) (L 11759150042745870 25009672250 11759150042745870 11759150042745870) (L 16317982808236 8883531072729160 16317982808236 16317982808236)) (N (L 18427023725572 212349 6907426000357390 18427023725572) (L 25683644055 17069311586376 25683644055 25683644055) (L 111255 25009615918 111255 111255) (L 34022484693 67216908 34022484693 34022484693)) (N (L 40185491 26894700574 14319195562020 40185491) (L 8740172337 6767926803721240 8740172337 8740172337) (L 129757 17067426214958 129757 129757) (L 13378666925963324 14526162438192 13378666925963324 13378666925963324)) (N (L 10351222038742022 13770118172736 8176266991667248 10351222038742022) (L 14114132489 25814925342 14114132489 14114132489) (L 61197991 17341768327222 61197991 61197991) (L 213279 34422242926 213279 213279))) (N (N (L 39654023 212315 25544903692 39654023) (L 23801712784 33866981500 34422226030 23801712784) (L 13040392777 28498241582 13040392777 13040392777) (L 29138479 28483567700 29138479 29138479)) (N (L 19364910214 51191838 7330600541250574 19364910214) (L 48590489 33860679776 48590489 48590489) (L 25473609 24472764470 25473609 25473609) (L 65400563 28358768660 65400563 65400563)) (N (L 48575113 25813876771 8385997494050854 48575113) (L 35395 7050088977301528 35395 35395) (L 6381115388755739682 14595931543598 6381115388755739682 6381115388755739682) (L 67500280 34418287666 67500280 67500280)) (N (L 31319216807 17069324955720 17616928796722 31319216807) (L 7614145052117128 33317477406 7614145052117128 7614145052117128) (L 33481412265 14181206105146 33481412265 33481412265) (L 197931 6905913366551560 197931 197931)))) (N (N (N (L 34311 219447 17615844040712 34311) (L 10492234943714850 29409347 8317005554812984 10492234943714850) (L 14651005453 25795002398 14651005453 14651005453) (L 65919723 14594324080704 65919723 65919723)) (N (L 22722974343 209257 16242520911884 22722974343) (L 64317093 12806288077878 17623922301032 64317093) (L 108227 14182026091584 108227 108227) (L 12955629021863984 14527762571272 12955629021863984 12955629021863984)) (N (L 13383187 20418673688 8390117441460238 13383187) (L 11056284680610842 12529533217816 11056284680610842 11056284680610842) (L 12182188888462362 17069318926408 12182188888462362 12182188888462362) (L 34559349465 14524549197862 34559349465 34559349465)) (N (L 98969 33337202808 14319197134890 98969) (L 30791801541 14176638508056 30791801541 30791801541) (L 27576869 7471893155181622 27576869 27576869) (L 222127 31730751548 222127 222127))) (N (N (L 6836920372497540 220481 8387367857063944 6836920372497540) (L 23667758244 20438892568 31993683004 23667758244) (L 15146256012484 17344989535262 15146256012484 15146256012484) (L 12814822679300172 14183085153352 12814822679300172 12814822679300172)) (N (L 3938827 205173 15970863194124 3938827) (L 10915271776429094 17342310447162 10915271776429094 10915271776429094) (L 45639 17345001093198 45639 45639) (L 16271067733 58488844 16271067733 16271067733)) (N (L 40184453 17068642594840 7329778860313636 40184453) (L 21732014455354 12527360039960 21732014455354 21732014455354) (L 113245 33331146864 113245 113245) (L 66451179 14527771484202 66451179 66451179)) (N (L 45437605 14180660309027 25547536432 45437605) (L 60661447 25008567326 60661447 60661447) (L 60132005 14043226085430 60132005 60132005) (L 206095 15971289976900 206095 206095))) (N (N (L 51718789 216399 16374323223564 51718789) (L 10633245968061454 33860679710 34421659708 10633245968061454) (L 8389164252632262 27694026830 8389164252632262 8389164252632262) (L 122479 8881057708419148 122479 122479)) (N (L 35990280708 210303 6203875992292366 35990280708) (L 8668024526163094 27418214476 8668024526163094 8668024526163094) (L 114375 27693980718 114375 114375) (L 34021427925 15348102881294 34021427925 34021427925)) (N (L 48049799 42778654 8177090014781476 48049799) (L 42966741040 12527375248408 42966741040 42966741040) (L 47270115416 14182002491438 47270115416 47270115416) (L 34560400093 16385212210224 34560400093 34560400093)) (N (L 31052353159 25795003968 8177091625394224 31052353159) (L 5912387943877871624 28499290142 5912387943877871624 5912387943877871624) (L 60657319 7261199774810170 60657319 60657319) (L 220447 11288257239048 220447 220447))) (N (N (L 43851399 213345 34403273740 43851399) (L 10770410849977362 25814966336 8388200543854660 10770410849977362) (L 11829656495364168 33866971182 11829656495364168 11829656495364168) (L 32139496654 17345794859092 32139496654 32139496654)) (N (L 27686409350 25002280506 25538623502 27686409350) (L 33468804777 22588439576 33468804777 33468804777) (L 23368217 13219149152314 23368217 23368217) (L 64868023 14523474927652 64868023 64868023)) (N (L 8140299 33337200760 16240104994854 8140299) (L 102083 13214565826584 102083 102083) (L 117443 27674057774 117443 117443) (L 67498176 14526164535352 67498176 67498176)) (N (L 23800924809 27431592012 17620150034482 23800924809) (L 8177645701662856 13768341875742 8177645701662856 8177645701662856) (L 31332864681 24993906746 31332864681 31332864681) (L 207147 8594763239398408 207147 207147)))) (N (N (N (L 69253 210235 25537050632 69253) (L 31590275755 33855422531 8317830188539960 31590275755) (L 5984586550283113540 14183076237342 5984586550283113540 5984586550283113540) (L 62772939 25799213120 62772939 62772939)) (N (L 22722974341 207213 26324531212 22722974341) (L 64320149 14592994486326 17624997095532 64320149) (L 15727897157 17068244136000 15727897157 15727897157) (L 31255155 29973563404 31255155 31255155)) (N (L 7400970914441363 13425302336536 7329776712829972 7400970914441363) (L 25684698779 17065018716184 25684698779 25684698779) (L 128733 27425562700 128733 128733) (L 9024343486083256 29980445734 9024343486083256 9024343486083256)) (N (L 20003 26894700590 17618537318442 20003) (L 8036082504795268 14588959565848 8036082504795268 8036082504795268) (L 30722629 7050093003833398 30722629 30722629) (L 201993 32804497468 201993 201993))) (N (N (L 9703941 202053 8388192490790920 9703941) (L 31720821924 44113950 16244131530812 31720821924) (L 16247379040964 29409310 16247379040964 16247379040964) (L 34019333805 14595402016840 34019333805 34019333805)) (N (L 11279883 213369 34420609036 11279883) (L 10915271640894486 25807609920 10915271640894486 10915271640894486) (L 60999 17345806399572 60999 60999) (L 13097123365570644 28374507532 13097123365570644 13097123365570644)) (N (L 109205 45172254 8385997225615396 109205) (L 25954186935 14039194295320 25954186935 25954186935) (L 24422989 14043220831278 24422989 24422989) (L 129661 16795916888106 129661 129661)) (N (L 45435525 13219146793018 16378886649904 45435525) (L 14112034373 27692932126 14112034373 14112034373) (L 27577927 14180669234230 27577927 27577927) (L 205077 16385220598864 205077 205077))) (N (N (L 3936775 206161 34398545932 3936775) (L 20905770115630 25008611386 15969275138116 20905770115630) (L 8389164117101710 33331171448 8389164117101710 8389164117101710) (L 15195754031 17069842161740 15195754031 15195754031)) (N (L 6316367367 217471 6204150870201358 6316367367) (L 16257413687 27686649934 16257413687 16257413687) (L 102039 33331146798 102039 102039) (L 126583 28357195790 126583 126583)) (N (L 11960332809 33337176094 17620146364452 11960332809) (L 34544647857 7049676660438040 34544647857 34544647857) (L 54885 17068231524398 54885 54885) (L 17626208786652 34418286640 17626208786652 17626208786652)) (N (L 8104935117636742 17068231524387 17620149510192 8104935117636742) (L 28104297097 33868019742 28104297097 28104297097) (L 15194180169 8738943413551162 15194180169 15194180169) (L 204069 15961199482888 204069 204069))) (N (N (L 6977933276680327 220075 25547530252 6977933276680327) (L 49114803 28499320916 17623375990852 49114803) (L 28105874065 24471715894 28105874065 28105874065) (L 15195757161 17350626701408 15195757161 15195757161)) (N (L 46473871 28496961620 34396993550 46473871) (L 65372857 12802238987288 65372857 65372857) (L 56994457 17067439878202 56994457 56994457) (L 16271069753 29973575716 16271069753 16271069753)) (N (L 95899 24472749622 17620146888742 95899) (L 10353936901 7261744967225368 10353936901 10353936901) (L 118467 28479367214 118467 118467) (L 199939 16246164740152 199939 199939)) (N (L 31317117577 27700027470 25549633592 31317117577) (L 54368971 13219120837662 54368971 54368971) (L 16042568028328 17342305198138 16042568028328 16042568028328) (L 198961 6203737748031496 198961 198961)))) (N (N (N (L 99973 203069 16236078462984 99973) (L 16105367230114 17350645315704 8389848200695864 16105367230114) (L 5984586550283110412 17069305270302 5984586550283110412 5984586550283110412) (L 8812479994762410 17343110504512 8812479994762410 8812479994762410)) (N (L 27022144137 211313 32779565068 27022144137) (L 32797451412 17341773576246 32797451412 32797451412) (L 6128983214411523092 26887643208 6128983214411523092 6128983214411523092) (L 64349875 29975139340 64349875 64349875)) (N (L 18969802318852 14590446446616 16237689075732 18969802318852) (L 25145726619 13217264861208 25145726619 25145726619) (L 114331 27693998158 114331 114331) (L 128635 14523476500522 128635 128635)) (N (L 85667 28505319470 7330605104653360 85667) (L 20746823 17062862831640 20746823 20746823) (L 64344805 13218592358454 64344805 64344805) (L 199949 67223100 199949 199949))) (N (N (L 18094597 197959 8389841758244872 18094597) (L 14911036971 25002275870 16245742149692 14911036971) (L 11759150178276422 33855430686 11759150178276422 11759150178276422) (L 31869737645 17069305282632 31869737645 31869737645)) (N (L 44906123 221561 34423760908 44906123) (L 33201943223 14183093541960 33201943223 33201943223) (L 111315 33330098288 111315 111315) (L 65399539 31733897228 65399539 65399539)) (N (L 14430743 26220194846 17616925126692 14430743) (L 50429626 20430478360 50429626 50429626) (L 66435797 13219120837678 66435797 66435797) (L 13378667733375068 14524551819312 13378667733375068 13378667733375068)) (N (L 13838868007 24989692963 15968466161712 13838868007) (L 14114132549 33866971166 14114132549 14114132549) (L 27037223 24457035830 27037223 27037223) (L 214297 16799283079276 214297 214297))) (N (N (L 18619911 218453 16239836547084 18619911) (L 25950509737 28498272340 16383202614352 25950509737) (L 15187877453 25813876782 15187877453 15187877453) (L 29152847 27678261326 29152847 29152847)) (N (L 9505144613639174 21917409304 7330463102296078 9505144613639174) (L 21456599675446 17070922199124 21456599675446 21456599675446) (L 25473621 13768368099382 25473621 25473621) (L 31254071 16246153730062 31254071 31254071)) (N (L 9857679021583368 51206312 17624172911652 9857679021583368) (L 67470009 12802248963096 67470009 67470009) (L 58983 26868748334 58983 58983) (L 100201590 14526162962482 100201590 100201590)) (N (L 22726658697 14595423774792 8390122004863024 22726658697) (L 29180138121 27400363038 29180138121 29180138121) (L 12674634408839240 13768889241658 12674634408839240 12674634408839240) (L 200999 5780013451320328 200999 200999))) (N (N (L 18145165446148 204131 16241447165964 18145165446148) (L 63796915 33868030076 8319482677219408 63796915) (L 28105611408 14043781830714 28105611408 28105611408) (L 15195755057 14522662278152 15195755057 15195755057)) (N (L 54862473 37797955 7331837491841038 54862473) (L 33470902953 14176633764888 33470902953 33470902953) (L 47699 14594344003648 47699 47699) (L 13237654558650424 15972892200996 13237654558650424 13237654558650424)) (N (L 113301 26222876736 6908254392180778 113301) (L 5840188786643076100 8739488605966360 5840188786643076100 5840188786643076100) (L 120483 29409326 120483 120483) (L 204035 16797531170872 204035 204035)) (N (L 31321313929 28479367235 34408003640 31321313929) (L 54367883 24989692958 54367883 54367883) (L 120427 13769694548032 120427 120427) (L 208177 6203875186985992 208177 208177))))) (N (N (N (N (L 5639 207155 7330462296989704 5639) (L 8175442375035016 17070935568468 16793101985848 8175442375035016) (L 14651005509 14044563013662 14651005509 14651005509) (L 32298539 14182007217216 32298539 32298539)) (N (L 18151611830788 202089 25549631500 18151611830788) (L 48588437 37806126 17623916009552 48588437) (L 58963 17067438829626 58963 58963) (L 15194169905 29966235656 15194169905 15194169905)) (N (L 7088659 33337188472 17620140597262 7088659) (L 8202774043 17337741753368 8202774043 8202774043) (L 63051 14595417745480 63051 63051) (L 33484559065 14523475451942 33484559065 33484559065)) (N (L 38394407950 45172320 14316489177130 38394407950) (L 27567426181 8739763483875352 27567426181 27567426181) (L 28627557 6768205708162102 28627557 28627557) (L 213919 28371355708 213919 213919))) (N (N (L 83595 213313 34409615368 83595) (L 31856089771 12802261546008 26356516924 31856089771) (L 31864494789 17344721098782 31864494789 31864494789) (L 16806894157 8880507415730248 16806894157 16806894157)) (N (L 7048439728771718 199029 16381571008524 7048439728771718) (L 7664848407 25002295354 7664848407 7664848407) (L 8600134121530516 17344732657740 8600134121530516 8600134121530516) (L 16271074901 28368203788 16271074901 16271074901)) (N (L 55913107 26212352024 17620142170132 55913107) (L 17205014647962 23125352472 17205014647962 17205014647962) (L 104091 45146208 104091 104091) (L 63083 28369835050 63083 63083)) (N (L 39217809954 12806267892790 8175442357940272 39217809954) (L 54366919 45174814 54366919 54366919) (L 62245541 13768348176438 62245541 62245541) (L 197903 67217086 197903 197903))) (N (N (L 43324037 216397 12113699413004 43324037) (L 14910510631 37797918 34420609084 14910510631) (L 32132931275 25814978624 32132931275 32132931275) (L 17349179185324 14183622024268 17349179185324 17349179185324)) (N (L 18427023725572 213919 7329638468569102 18427023725572) (L 6697699689188502 17344189495368 6697699689188502 6697699689188502) (L 108231 25814925358 108231 108231) (L 66450165 67223052 66450165 66450165)) (N (L 40185479 27431573534 34409629732 40185479) (L 21998972465200 7190139271932952 21998972465200 21998972465200) (L 114383 17342305170478 114383 114383) (L 34560407277 14527773057072 34560407277 34560407277)) (N (L 5299825684776764422 14182435036224 8317004481071152 5299825684776764422) (L 5912387943877872708 26888671262 5912387943877872708 5912387943877872708) (L 64872167 8883528656810038 64872167 64872167) (L 215327 34423809652 215327 215327))) (N (N (L 43848327 215387 13491315428364 43848327) (L 25816291472 45162542 34423798900 25816291472) (L 15187876425 44089390 15187876425 15187876425) (L 6597218146260130862 17070915895380 6597218146260130862 6597218146260130862)) (N (L 14175577117830 37783086 8386131711779854 14175577117830) (L 65368759 33323806832 65368759 65368759) (L 31769177 24472772662 31769177 31769177) (L 65400551 14313537183764 65400551 65400551)) (N (L 7612489329617032 26887622691 17615851905062 7612489329617032) (L 36419 7190826466705432 36419 36419) (L 118501 27405621294 118501 118501) (L 34560143552 28368205880 34560143552 34560143552)) (N (L 31321313959 17344202864712 34406430770 31321313959) (L 8177095005538440 33855396894 8177095005538440 8177095005538440) (L 31333388969 14593518774330 31333388969 31333388969) (L 199979 7328125834763272 199979 199979)))) (N (N (N (L 9739 198969 7330599735944200 9739) (L 10492233332311050 51175520 8387374299514936 10492233332311050) (L 14654151237 25799196702 14654151237 14654151237) (L 62248651 14594328275008 62248651 62248651)) (N (L 27017941639 199021 16379960389644 27017941639) (L 64317077 13218604941366 17624190737512 64317077) (L 124627 14594342955072 124627 124627) (L 12955629020815408 15352396292104 12955629020815408 12955629020815408)) (N (L 39660179 26212318232 17623898707982 39660179) (L 11056284680606746 12804411126808 11056284680606746 11056284680606746) (L 114397 14183637752908 114397 114397) (L 34559349433 15349182918694 34559349433 34559349433)) (N (L 98961 24982090798 16380781452330 98961) (L 28642216581 14176642702360 28642216581 28642216581) (L 30726757 12806275494966 30726757 30726757) (L 211867 31733897276 211867 211867))) (N (N (L 68101 222127 17618528405512 68101) (L 16241464267940 20438900760 67206204 16241464267940) (L 16245767640260 28479367198 16245767640260 16245767640260) (L 12815647313021004 8739907365280840 12815647313021004 12815647313021004)) (N (L 7084555 207221 16383181627404 7084555) (L 10915271776429078 13769702936640 10915271776429078 10915271776429078) (L 61017 28498247764 61017 61017) (L 16807938645 55409676 16807938645 16807938645)) (N (L 55915157 17337741755928 6908253586874404 55915157) (L 21732014455354 12802238995480 21732014455354 21732014455354) (L 25475669 33868019824 25475669 25475669) (L 66451131 15971283161130 66451131 66451131)) (N (L 23264053893 24452820003 14317294483504 23264053893) (L 54365831 25813876766 54365831 54365831) (L 118375 14043230279734 118375 118375) (L 198933 16795923703876 198933 198933))) (N (N (L 51726981 218447 12114504722444 51726981) (L 90673 45174928 34422185020 90673) (L 7825252091006094 28499333204 7825252091006094 7825252091006094) (L 29679211 27409825868 29679211 29679211)) (N (L 73231 211867 7329775907523598 73231) (L 8668436978551958 27418222668 8668436978551958 8668436978551958) (L 126687 28499290158 126687 126687) (L 66448101 14523737596942 66448101 66448101)) (N (L 78361 51167262 8317827504185380 78361) (L 50691769 8738251655375896 50691769 50691769) (L 47270115408 14594320924718 47270115408 47270115408) (L 34021432029 16795918460976 34021432029 34021432029)) (N (L 12529537205382 26222837824 8317829114798128 12529537205382) (L 31325523653 45137950 31325523653 31325523653) (L 8671741968485542 7472306008916026 8671741968485542 8671741968485542) (L 198949 12112894105608 198949 198949))) (N (N (L 52240007 215393 12117457523724 52240007) (L 10774259678340642 26888708168 17620154753092 10774259678340642) (L 11829658509417544 12806294369334 11829658509417544 11829658509417544) (L 62772430 8883532683341908 62772430 62772430)) (N (L 38084233 26221289530 13488094214158 38084233) (L 33468804761 23125310488 33468804761 33468804761) (L 31765017 14593538697274 31765017 31765017) (L 127609 15348108648484 127609 127609)) (N (L 15482395 45112355 34403285030 15482395) (L 104131 13214570020888 104131 104131) (L 117411 27678252078 117411 117411) (L 34560143552 15350798256184 34560143552 34560143552)) (N (L 31319216805 17069861826636 17623371272242 31319216805) (L 104011 14043220831262 104011 104011) (L 33481396905 17067426234426 33481396905 33481396905) (L 208171 17611280620552 208171 208171)))) (N (N (N (L 71301 212283 13487288907784 71301) (L 31586604683 33874049120 8388198933241912 31586604683) (L 5984022775292528652 14595394670622 5984022775292528652 5984022775292528652) (L 62772907 17068231540800 62772907 62772907)) (N (L 27017941637 209261 27938289676 27017941637) (L 64309909 24465424438 64309909 64309909) (L 15725791765 17343122044992 15725791765 15725791765) (L 32303731 28363475980 32303731 32303731)) (N (L 76309 13426107645976 7330463907602452 76309) (L 33738815155 17339896625176 33738815155 33738815155) (L 113307 17069855797324 113307 113307) (L 8777846451450040 14526159816742 8777846451450040 8777846451450040)) (N (L 22051 27431573550 17620147937322 22051) (L 8036632260609156 8740313239693336 8036632260609156 8036632260609156) (L 30722597 7190830493237302 30722597 30722597) (L 206089 32807643196 206089 206089))) (N (N (L 18092549 204101 8599298724896776 18092549) (L 31721609892 45162526 16381571008572 31721609892) (L 106063 33317503006 106063 106063) (L 31871310509 8740319682144328 31871310509 31871310509)) (N (L 19682827 214393 16386939738124 19682827) (L 25684176563 17068237844544 25684176563 25684176563) (L 36375 44097632 36375 36375) (L 13097123769010260 29985120268 13097123769010260 13097123769010260)) (N (L 55913093 51206174 8597103459721252 55913093) (L 25819968694 14176633773080 25819968694 25819968694) (L 32815701 14180660309038 32815701 32815701) (L 16809519677 34415137834 16809519677 16809519677)) (N (L 60119717 13426116558906 34405906480 60119717) (L 9816541705 28498241566 9816541705 9816541705) (L 27577895 14592981903414 27577895 27577895) (L 206101 34418303056 206101 206101))) (N (N (L 10228231 211285 12116652214284 10228231) (L 40831574574 25813917760 34411215940 40831574574) (L 107089 33868042364 107089 107089) (L 29679183 14596207323214 29679183 29679183)) (N (L 10611334663 219519 8385581955961870 10611334663) (L 16255315481 27686658126 16255315481 16255315481) (L 126615 33868019758 126615 126615) (L 62071 29967808526 62071 62071)) (N (L 9857674860046344 33865660446 17623367602212 9857674860046344) (L 67470015 7190414149841944 67470015 67470015) (L 58981 17343110479918 58981 58981) (L 17419646130396 14524552343602 17419646130396 17419646130396)) (N (L 15829951136902 17068231525952 8319478382252080 15829951136902) (L 31329718981 24979725342 31329718981 31329718981) (L 16270021193 7261749530628154 16270021193 16270021193) (L 207141 16236078438408 207141 207141))) (N (N (L 70153 221537 13492657610764 70153) (L 48064147 45162592 17623912863812 48064147) (L 28105872017 24471724086 28105872017 28105872017) (L 15195757137 17350626701424 15195757137 15195757137)) (N (L 54862479 28505350228 14319189794830 54862479) (L 48583321 13214557420568 48583321 48583321) (L 65385161 13769710276672 65385161 65385161) (L 13237654830239832 29980444708 13237654830239832 13237654830239832)) (N (L 49100435 25814925347 17623904999462 49100435) (L 13578310213 7472851201331224 13578310213 13578310213) (L 118435 28483561518 118435 118435) (L 201607 16383603694648 201607 201607)) (N (L 24876765833 17070130262094 13493731358776 24876765833) (L 61709003 13768878748702 61709003 61709003) (L 8741766846058664 8883529193680954 8741766846058664 8741766846058664) (L 201009 7329637663262728 201009 201009)))) (N (N (N (L 71303 205117 34395420680 71303) (L 16103487915146 20438858776 17623372845112 16103487915146) (L 28105348805 17344184225822 28105348805 28105348805) (L 121453 8883529998987328 121453 121453)) (N (L 5921439234722948 216433 67139596 5921439234722948) (L 32795871380 13219141812282 32795871380 32795871380) (L 32940337861 17069317877832 32940337861 32940337861) (L 65922739 28366102540 65922739 65922739)) (N (L 18977855382532 14594741413912 34398566420 18977855382532) (L 13081846043802 13767020679192 13081846043802 13081846043802) (L 108235 17070124232782 108235 108235) (L 64123 14523744937002 64123 64123)) (N (L 87715 51167278 8386136275182640 87715) (L 27038279 17337741787160 27038279 27038279) (L 61196997 13218596552758 61196997 61196997) (L 203021 29985176656 203021 203021))) (N (N (L 9710085 214345 8390116636153864 9710085) (L 6589009423 25807585310 16383181627452 6589009423) (L 11757088458443790 17350626701342 11757088458443790 11757088458443790) (L 34019318445 17344184238152 34019318445 34019318445)) (N (L 53302923 199555 7328538956933134 53302923) (L 25683650215 14595410405448 25683650215 25683650215) (L 114393 33866971248 114393 114393) (L 34021435093 32002333708 34021435093 34021435093)) (N (L 8138259 26221245470 14315683870756 8138259) (L 50429622 17062862806040 50429622 50429622) (L 113365 13768878748718 113365 113365) (L 13378667733375036 15349185540144 13378667733375036 13378667733375036)) (N (L 10347922430116870 25007276090 16380783025200 10347922430116870) (L 10890807817 45112350 10890807817 10890807817) (L 62771943 17066889363510 62771943 62771943) (L 218393 34421712492 218393 218393))) (N (N (L 10235399 210263 16377276024844 10235399) (L 23801975441 44114016 34414361680 23801975441) (L 13040393801 26887622702 13040393801 13040393801) (L 29152815 17070110589006 29152815 29152815)) (N (L 9505146761122822 20438877720 8174888038719502 9505146761122822) (L 21456597838872 17345800108116 21456597838872 21456597838872) (L 23374409 14043246008374 23374409 23374409) (L 61031 16385203297294 61031 61031)) (N (L 20574972553 25008567331 17615046595622 20574972553) (L 67470001 12802253157400 67470001 67470001) (L 52803 26872942638 52803 52803) (L 100201582 16246163167282 100201582 100201582)) (N (L 31317118629 26886324296 17623907620912 31317118629) (L 31327621769 27669322782 31327621769 31327621769) (L 12674635349150792 8739493169369146 12674635349150792 12674635349150792) (L 202023 5850382196022280 202023 202023))) (N (N (L 9293625257364484 207203 16378886643724 9293625257364484) (L 63792787 24465402926 8389851421921360 63792787) (L 28105609360 14181220785210 28105609360 28105609360) (L 15195742769 14523736024072 15195742769 15195742769)) (N (L 28097979017 51191904 8387368662370318 28097979017) (L 33468797593 14588952198168 33468797593 33468797593) (L 47691 25814941760 47691 47691) (L 34559356661 16385209064484 34559356661 34559356661)) (N (L 57750676 27425588812 7330466860392490 57750676) (L 5840189336398889988 8880226095370264 5840189336398889988 5840189336398889988) (L 124611 33317503022 124611 124611) (L 205711 34408015416 205711 205711)) (N (L 6486041818646664 28505325652 13494567077944 6486041818646664) (L 8247326714725514 24993887262 8247326714725514 8247326714725514) (L 29153899 7473131447949376 29153899 29153899) (L 197939 7329775102217224 197939 197939))))) (N (N (N (N (L 9735 210231 8174887233413128 9735) (L 87595 17345813477460 34409639992 87595) (L 10891856397 14182002491422 10891856397 10891856397) (L 28087851 14182011411520 28087851 28087851)) (N (L 22720877191 204137 13493731356684 22720877191) (L 64320179 33323806766 17624184446032 64320179) (L 42515 17342316738618 42515 42515) (L 12955629021876304 29980430344 12955629021876304 12955629021876304)) (N (L 13380115 33874059388 8389842563551246 13380115) (L 8202769947 23129567256 8202769947 8202769947) (L 38427 26888683592 38427 38427) (L 33484559033 15348109172774 33484559033 33484559033)) (N (L 19657937923086 51206240 16240641865770 19657937923086) (L 30791799493 8880500973279256 30791799493 30791799493) (L 30724709 7049680686969910 30724709 30724709) (L 215971 28374507580 215971 215971))) (N (N (L 99979 215361 7331836686534664 99979) (L 31855040165 14039212136472 27967135804 31855040165) (L 31867642573 27674057758 31867642573 31867642573) (L 16805841485 7473269960645704 16805841485 16805841485)) (N (L 7048439728771716 200053 16793889441804 7048439728771716) (L 15986880039 25002303546 15986880039 15986880039) (L 8599858840176788 27692941390 8599858840176788 8599858840176788) (L 16807945813 29978816524 16807945813 16807945813)) (N (L 78485 21917392920 17623363407892 78485) (L 16794286651 17065555587096 16794286651 16794286651) (L 128667 33331146848 128667 128667) (L 63035 29980447786 63035 63035)) (N (L 20079518696452 13218609922102 8386548592046128 20079518696452) (L 60658375 44063774 60658375 60658375) (L 64342725 13768352370742 64342725 64342725) (L 200975 67223230 200975 200975))) (N (N (L 51712645 210255 13488094190604 51712645) (L 14910510607 37806110 16386939738172 14910510607) (L 32132931215 26888720456 32132931215 32132931215) (L 8882779749193900 14595934693452 8882779749193900 8882779749193900)) (N (L 35990280714 219517 8314800894396430 35990280714) (L 8668436978558118 14183630412876 8668436978558118 8668436978558118) (L 126675 26888671278 126675 126675) (L 65399525 15346492262414 65399525 65399525)) (N (L 48050839 27700010014 7331840444631076 48050839) (L 42966743096 7471614250740760 42966743096 42966743096) (L 24202299093072 13769684058158 24202299093072 24202299093072) (L 34023009005 15352406777904 34023009005 34023009005)) (N (L 24606232199 25795002403 8387373225773104 24606232199) (L 5911824443228325896 27425544222 5911824443228325896 5911824443228325896) (L 62770855 7050093540704314 62770855 62770855) (L 217375 34423815796 217375 217375))) (N (N (L 52236935 207763 14315952294924 52236935) (L 25816289424 24472789046 8177094309748804 25816289424) (L 15192072781 44097582 15192072781 15192072781) (L 32139496654 17345794850900 32139496654 32139496654)) (N (L 27686674058 51191854 6908800389902350 27686674058) (L 33470902967 33860679792 33470902967 33470902967) (L 25473561 17066903007286 25473561 25473561) (L 65400503 15346766466084 65400503 65400503)) (N (L 79387 44089379 25544914982 79387) (L 38467 7261195211407384 38467 38467) (L 120549 17344721098798 120549 120549) (L 34560143552 28369842232 34560143552 34560143552)) (N (L 31317118601 14183643782220 14319199232050 31317118601) (L 8177644761352328 12806265531422 8177644761352328 8177644761352328) (L 33481411273 14593522968634 33481411273 33481411273) (L 203051 8313288260590600 203051 203051)))) (N (N (N (L 34315 201017 7331012052807688 34315) (L 10492234942923786 33337176160 17618540988472 10492234942923786) (L 12502469133 17068231524382 12502469133 12502469133) (L 62248619 8740318608402496 62248619 62248619)) (N (L 22720877189 203117 34408001548 22720877189) (L 48581269 13768360759350 17624996046952 48581269) (L 108179 25813893184 108179 108179) (L 12955628752379952 29967784972 12955628752379952 12955628752379952)) (N (L 47000211 12802238989848 17624167144462 47000211) (L 11056284544029722 13216727990296 11056284544029722 11056284544029722) (L 113363 14595954616396 113363 113363) (L 9024343486091480 28363487270 9024343486091480 9024343486091480)) (N (L 50409616 26221245486 34409632810 50409616) (L 8036632798268098 8880638412233752 8036632798268098 8036632798268098) (L 28625477 12806279689270 28625477 28625477) (L 198921 31999188028 198921 198921))) (N (N (L 3412485 198981 8177086256685064 3412485) (L 16241464267940 17062869135384 14319978842172 16241464267940) (L 16247379040970 28483561502 16247379040970 16247379040970) (L 12815647716460620 8880644854684744 12815647716460620 12815647716460620)) (N (L 11278859 203659 16795500060684 11278859) (L 5588619149531696150 14594336663616 5588619149531696150 5588619149531696150) (L 45591 28498255956 45591 45591) (L 13097123769017444 58555404 13097123769017444 13097123769017444)) (N (L 76421 17343520503832 7330466055086116 76421) (L 42445339194 13214557428760 42445339194 42445339194) (L 25475661 13218583964718 25475661 25475661) (L 65922747 16246161070122 65922747 65922747)) (N (L 44386949 26220216374 15966568216624 44386949) (L 60657287 26887622686 60657287 60657287) (L 29151847 8880504999811126 29151847 29151847) (L 199957 34415151172 199957 199957))) (N (N (L 13491068014725 221519 19879962636 13491068014725) (L 15183667759 44113966 34423760956 15183667759) (L 8389164252632206 45174880 8389164252632206 8389164252632206) (L 15195756111 17069842153548 15195756111 15195756111)) (N (L 6316367371 213375 8385307078052878 6316367371) (L 94777 17069848457292 94777 94777) (L 114327 45137966 114327 114327) (L 66448085 15348371317774 66448085 66448085)) (N (L 3361483273 42786846 8388196248887332 3361483273) (L 34544647865 8878989144779800 34544647865 34544647865) (L 47270113360 25795002414 47270113360 47270113360) (L 17626208790764 16797529073712 17626208790764 17626208790764)) (N (L 15829951401634 25799196707 8388197859500080 15829951401634) (L 31325523593 45146142 31325523593 31325523593) (L 119401 13219129229370 119401 119401) (L 199973 13487288883208 199973 199973))) (N (N (L 43855495 217441 22832763916 43855495) (L 10774259140674578 27425579084 8389849811308612 10774259140674578) (L 11829658509416520 13218611232822 11829658509416520 11829658509416520) (L 62770382 33317511264 62770382 62770382)) (N (L 23794622089 26222862400 16236883769358 23794622089) (L 50688681 20413168664 50688681 50688681) (L 56994505 25009635386 56994505 56994505) (L 16271600233 15348377084964 16271600233 16271600233)) (N (L 79507 45123118 16380780403750 79507) (L 100933 8738938850148376 100933 100933) (L 120551 17070110579758 120551 120551) (L 197891 14527775154232 197891 197891)) (N (L 24874666633 14596229081166 17623908145202 24874666633) (L 20748875 24457014302 20748875 20748875) (L 17073763371208 17342305189946 17073763371208 17073763371208) (L 216367 7328538151626760 216367 216367)))) (N (N (N (L 75397 198973 14311925774344 75397) (L 31590274699 33337176176 8599305167347768 31590274699) (L 5984585725245949964 26868748318 5984585725245949964 5984585725245949964) (L 65918635 17343110496320 65918635 65918635)) (N (L 27017945737 205711 31703726092 27017945737) (L 24742807700 24465432630 24742807700 24742807700) (L 6128983214411523140 14183099833416 6128983214411523140 6128983214411523140) (L 30729779 29974088716 30729779 30729779)) (N (L 11415071251 13770107686936 17616920932372 11415071251) (L 25684694683 12530070088728 25684694683 25684694683) (L 114379 14596223051854 114379 114379) (L 9024343482937528 14527770435622 9024343482937528 9024343482937528)) (N (L 26147 27700010030 17623369175082 26147) (L 8036632797480068 8881050729097240 8036632797480068 8036632797480068) (L 26511909 7261199237939254 26511909 26511909) (L 208137 67151420 208137 208137))) (N (N (L 5511685 206149 17620139024392 5511685) (L 6589011495 37772318 34411153468 6589011495) (L 14919441935 33855422494 14919441935 14919441935) (L 34019330765 8881057171548232 34019330765 34019330765)) (N (L 44899979 215971 34421659660 44899979) (L 24878343847 17343115753536 24878343847 24878343847) (L 60951 33330098272 60951 60951) (L 34022484723 31193878540 34022484723 34022484723)) (N (L 8139287 51141662 17615851380772 8139287) (L 25819968694 14588952206360 25819968694 25819968694) (L 32815693 14592978742318 32815693 32815693) (L 16807942717 14523746509872 16807942717 16807942717)) (N (L 8033879178167428 13770116599866 13494564980784 8033879178167428) (L 14114132551 44089374 14114132551 14114132551) (L 29150759 14592986097718 29150759 29150759) (L 211225 16248990390376 211225 211225))) (N (N (L 18616839 212309 13491046991884 18616839) (L 20905770115630 27424530508 15970885750864 20905770115630) (L 10892384841 24471694382 10892384841 10892384841) (L 29679151 8740320487450702 29679151 29679151)) (N (L 10615537167 221567 6486038165872654 10615537167) (L 16257413657 28491956308 16257413657 16257413657) (L 8670640303869078 12806295417910 8670640303869078 8670640303869078) (L 31780407 29980433422 31780407 31780407)) (N (L 9857679021583380 33874049054 8390120394250276 9857679021583380) (L 50688689 7260782894543896 50688689 50688689) (L 51747 14045636759598 51747 51747) (L 17626207213788 29977245746 17626207213788 17626207213788)) (N (L 23800925861 17068653080640 8389847126954032 23800925861) (L 29178038921 25786604574 29178038921 29178038921) (L 12674635349150820 7472855764734010 12674635349150820 12674635349150820) (L 208165 16373517916168 208165 208165))) (N (N (L 9804452359 197987 14317294477324 9804452359) (L 63794867 45162608 17624181300292 63794867) (L 28105347729 17066901958710 28105347729 28105347729) (L 15195757105 29966211080 15195757105 15195757105)) (N (L 28097979023 37797923 16380774112270 28097979023) (L 65368745 13764315331608 65368745 65368745) (L 56988313 14044588185664 56988313 56988313) (L 13237654830231608 14527769911332 13237654830231608 13237654830231608)) (N (L 49100427 25814976064 17624173435942 49100427) (L 13578312261 13764321644568 13578312261 13578312261) (L 124651 17070915889198 124651 124651) (L 201987 16385214307384 201987 201987)) (N (L 31321318057 17345008171086 14318368225336 31321318057) (L 53843595 14043757704222 53843595 53843595) (L 17073763356840 7191381591232576 17073763356840 17073763356840) (L 203057 8314800089090056 203057 203057)))) (N (N (N (L 75399 207165 13494554494984 75399) (L 8245948021818506 22588497944 17623909718072 8245948021818506) (L 31864494795 14595931543582 31864494795 31864494795) (L 16806894187 7262026287585352 16806894187 16806894187)) (N (L 7047339141565572 218023 27967135756 7047339141565572) (L 32797444244 13768897630266 32797444244 32797444244) (L 32939281045 27424505932 32939281045 32939281045) (L 8813030826419378 29976715276 8813030826419378 8813030826419378)) (N (L 18977856170500 20426278424 8177087867297812 18977856170500) (L 17205419664554 14041898588184 17205419664554 17205419664554) (L 128723 28499296340 128723 128723) (L 32831091 15348378657834 32831091 32831091)) (N (L 91811 51175470 17616122962992 91811) (L 19172871 17062862839832 19172871 19172871) (L 61196965 8738942876680246 61196965 61196965) (L 204045 31197068392 204045 204045))) (N (N (L 18098693 218441 17623897135112 18098693) (L 14911036967 26881331230 34414305340 14911036967) (L 11759150178276366 45174830 11759150178276366 11759150178276366) (L 17349179197644 17069305290824 17349179197644 17349179197644)) (N (L 13904191757451 201607 17612087502862 13904191757451) (L 25683650199 26881343560 25683650199 25683650199) (L 111303 17350638237816 111303 111303) (L 66448115 32804497420 66448115 66448115)) (N (L 8138247 25812566046 16239836559396 8138247) (L 50164918 17337741761560 50164918 50164918) (L 66435789 14593515615278 66435789 66435789) (L 13378667733366844 28366108720 13378667733366844 13378667733366844)) (N (L 10351222040579618 26221264954 34409635888 10351222040579618) (L 14116229701 24472742942 14116229701 14116229701) (L 64869095 17341768319030 64869095 64869095) (L 220441 34421718636 220441 220441))) (N (N (L 18632199 214359 12254360128524 18632199) (L 25950509713 44114032 34420653160 25950509713) (L 15187877449 27424495662 15187877449 15187877449) (L 29150799 17344989544526 29150799 29150799)) (N (L 27821153931 26212376600 8385994272825358 27821153931) (L 50688695 37806176 50688695 50688695) (L 31765077 14180684962870 31765077 31765077) (L 60983 34418269198 60983 60983)) (N (L 40184457 25008621114 6908253855309862 40184457) (L 17618139967664 8738526533284888 17618139967664 17618139967664) (L 58987 17069305270318 58987 58987) (L 100199534 16383602121778 100199534 100199534)) (N (L 24876765863 26894712904 17624176057392 24876765863) (L 31329718921 28476202014 31329718921 31329718921) (L 12674635349149768 8880230658773050 12674635349149768 12674635349149768) (L 207143 6202225919532040 207143 207143))) (N (N (L 18151607897092 209251 34405900300 18151607897092) (L 32664022707 25002275886 8600957656027216 32664022707) (L 28105085072 14593537648698 28105085072 28105085072) (L 15195230801 14524541333512 15195230801 15195230801)) (N (L 54878865 37806147 17618529978382 54878865) (L 8738943295639704 20426275864 8738943295639704 8738943295639704) (L 63069 25814949952 63069 63069) (L 34559356649 16797525927972 34559356649 34559356649)) (N (L 19657937923086 27693980707 8174891796815914 19657937923086) (L 5840189336935760900 7473126079240216 5840189336935760900 5840189336935760900) (L 124579 33855422510 124579 124579) (L 206083 34415145016 206083 206083)) (N (L 8175442375036068 28496945236 14319200804920 8175442375036068) (L 105037 17067426214942 105037 105037) (L 28628555 14044568262720 28628555 28628555) (L 199987 6907837511914504 199987 199987))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x2d58729324e5f6976a01e3798b0e68a9fde4418eea3cd8f5e40c914e35a892224aa04e1b4809a2d58c921cb4f6b1888cdd324e02e1ff9fa2198806e80785a208d801a06146377fe832668a9fde97da5da80786360f6a05e2c38de62da8c92248892a81386d20268b561ca87622ed91024438ee23be8fb240887d602c905e7f24c937fe86360f6a05e2daa5f6976a01e3798b0e3509a2a7f79d16324a04e1b4809a2d58f6a2ed87621ca872629c894a278a05616d901e3ba914e35a8e6681b86ba3b660571a08ed681b4f6b0c991024418ee23ba8fb23d787d6000800e08e4c9368a9fde01f86de1b186360f6a05e2daa5f6976a01e3798b0e0c98c923b88fb20df87d602c9fca417901e3ba906245386fa3da8d69417e01e16d868297f4f6b97d8e663daa06239ba02d3dacb4a3208c12307a055324c6c62c3905e440914a1bf8bae35a87fe3128e6697c463768a9fde97da5da807a5ce81386c62c9807e24a86368178de62da8c9235a8e663da8fb23b8905e44086fe2eb87fe312a5f3322a0613dac3261f580b27f281e61314f033c08f69324d14e3ba901e16d8682130463768a9fde97da5ce813892a2c9a61a8068d420cc8b3e0db802a7e8a06e6878636989a002399815e32487fe97c5a1f7e8a04e745a06221688226878a7a254662797da5ce8139a2a7f7892a2cfa61a80683320db9fa281b802a2c9832618da002057a5f21ff8c862b78bf63048be28198dda1228d6a106914a988d17a3f146373078c8210f8e9618d82f9986c32668a9fde97da5da807820e34b85461378ffa3b8905e452a61a973a04e1b18b2601f892a35886fa987cdda37987622fca05d986e5f6976a01e151832634b9a2a7f7820e1378ffe3ba8fb63fe8ee240683da8178de61f585b602c86827f2a5ff07984c968ae5f6976a01e0cc809268aa0622d2836e0eb83da144852a7fea05e80ba01a81a83262da85462c38d2e97f8e663208c12307a066800848a181837e136a6173eda61345f8ffd982c32e00380a213785420e965ff34b832e97da5da97fa01d68adfa2024a5f6976a01e144852a80ba01a81a8e6e0cb8d2e2c69a2a973a5ff0eb83da7fea05e1518de6357914a3b88fb23fe87d600384dd68ae06a8068c3a97da5da8078332813885a208a5fe0db83ae0f69ffa817854637999ba68a8dce165898638a65ff97d836262448670e8803a10e485b2198a2221665fb95d82f997de5f68138b56114a06280b9fa2111a0020d9815e300a5fa7f7a5fe806851681a8b1a81a8e6e7f7806e0578c02745a60a3168192983d1263d0d0ce3d0660b1b487fe1c9872e981c9de980ca7a25265ff01b86d2057832a181820e1078fc63b88f323d6819208e87fe248872d97ecc020ca851e144852a807a01a81a86062c68e6e34b841e3f18fce3b88ef240b914a400865635785a613665f77e88446800815e114a062300832a80b8b1e208807697ca01a181841e974e5d23f165f301d86c614485167f7a06a24a81921bfa5ef3cea5eb4579065974cee297465db0f48332973a04e976802a01680927f78506148a01a81aa02e0cb820e34b892a08e8f5a3b88ffa1388602181843280065df0578191976c3d2973a04e0cc836e14785061488ace2c18b4a7f7a01a81aa02e818820e24a832e34b8e6e359914a3b88ffa1388602181843680065cf0cc809a2d5836d5e3c15e7e852fb66492fa12284928009fca5e3816e10c578f30aa06630c9d1a10b99925e3a5da973a00a97780da331889668665e7447a5e34578fa1977c1e607165db30a8c32664978e10b8ade4be80d60eaa0420358572199a02e80799ee0718686079a0095e3dd1a7f2889e68681ae5e365d730c817a10f65d33cc819143ccef243c8ac5973dffa4be849a664a59e11e847e7f2a06605ba5cb30a8439322cc8a2b38c91971c32a02c84860e041d34668f81073c1ce00e81d181cc5a616b9615814e51a379a4417e9e05281c88227e965c302a8b6a0e065bf0d9825e14f65bb0b8a5b705e8a5196cc16e307844196bcb8e96acc1233865a71a5916a45b904d968c606661659f7fea00a11ba001815e59e122a0661dda055967e0021dd9ffd2fccbf22b28bed958ca8a958479b1ea879a26b659b30a8cd5756dd5a75789ad965c6221408aee11065932bb8435963e57e333658b192a5873988e5e2c047d72da83851f2c7d625f87c9960c6d224f8b4e1cb657f3098c22294657b27b82c995dc2de0b8805595cd0d62efd18a42b4bbb2ef8aa22ee656f46290d5426c7f62294f133c4909995ac96e3ad65672a2874a1f988e222665631d288a1957ce5a3aa4cdf30a8441336ccde2b78cd9956cf824668f6d955c2da3938306954ceb6428cf9243991a930bc43210e82e630b8c32294463f418917e428463b18f8a4e18e4ccb2d78c06332654f2cd8bdd952cc6231b8b01951cc6631c8b01950c9da16a8ded94fccf233aa48194ec9b62968a9594dc2820c06533819a06233ba00994bc9ce2a3652b0c8834d) (packedGroup 6 0x136a06e15085466879ff918ddfa2057806e060454b74584ae81a86360249fde026a04e24a854a3998c5e024809a0d9989a3228a72254463780ba06e317838a802868618d844e992a0421aa98b5687cb860e98be203780e23858dfe26b51233f18ee244a4f3f248892a3c6c72e813454b3178b4a7e8838a802a02e1a184ae81a854a3c686361138512800a64a7f7832a057806e198902e40d903a3b88ef23be8fc64548f3e10681922af87fe359892224aa04e419c6d21cb4f1b0e2a00a80b868612ba06a016809a024a04e7f786c624a866240d8ef241991521bea61e35a454b16784ae806854a18d809214d454b0cb8c5e0e2a00a80b8686113a0029928549317e66a02686d20e2a00a80b868612ba06a8188e6e687836a2c68c5e1ff872e34a89222779122144a01a34b8f1a3595123745a601317c38a802a02e1a184ae81aa06239b9a1e0da8b1a198903640e8ef23be91524488c5a3178abe99966732de8cd199bcb7a2f9666b8139fa281888220e2a00a80b8686216a04281b86aa64466673578d0294c8dda817a65b2de8be1994d06a990d12e4555a1f12ba06a973863681380927f7892a687454b181a5f215286553c6d1523bc903619846370e2a00a0cc836e2cf8b4a817a06234098a112be02e18d8b520e2a652113a6423c684ae0e2a00a148a01e1a1865240ca6373ba8fea12944af1808f1a0e28b5218da652113a642802833212b816e33784428198ade9989ffa0c98b6e1488516807a01a1a1a65a98d666303583a112bdfa20e2a00a7f2815614a85227f7a01e01b868606084ae997cf3645f8fe93c6c6360e2a00a0cc8f1a180a6627fea65e0e8803a0358cde7f2848281966630e2a00a0cc847e11ea0667f2816e337665f0e2a00a0cc8ade2e38442819816e1209fc9996c5421519ffa995c39a0e7803a2b784413c6c6369949fa20e28b52113a642802833214a85221459fde807a01a01b86860cb820e194902e40c90363b88eea3bc8ffa4418f623c684e208d85421518aaa2ad85aa7fe8bae0e78b86817665318d8b520e2a00a0cc836e14a8522145802a7f7a01e80686860cba64e194902e3b8978e3fe9ffa1518f19993c332180843118de64a800832a0e2a00a80b863697c8fc61488ee2807902e1a1865118de0021818635992e0020e2a00a967847299280d67f2664b800838a802833296784760e88b8e819512b3cc81813c1cf0644a663798d84a5991d17a3ec6643818a00a340a532817a06e98fcb7a3808be198ec7fe06466373fb837e3eecef23ee50ff2b18f0643f663331fa62f3058c1a294662b3048cd1989e59e986c57a81065ff3ec917a3f965f72c080560e58b020158dd60a5859997cdfa2976c15e1046057304a0614becfb6407d17e3f2438b97d83320e283ae219a002810901e0db80260e6857a80692fa68ac60680b52fb97d838a219a0020eba0420cc901e0db80260e88b8e8198c060e6857a8069fa205785428159a2a7f78f1a4008ef23f3841d407da2a7f78b5281aa5f60e283ae9738b3e1f2901e976a01e8178de62c18aca219a002815a04e01f86c60cc839e0e880a20359fca059a04215ea01a0838d2e0088d624be8edd219c3ae0cc978e0db8aca2b38865815c3ae97d83320ca832e800a01a5e3836e2b28ace0e784e610d578f009802a0e88ade10e52fb45e9149443d02e194505f30784393c6c20e135438b0e2a041324cefa4014ac30b986411f5dfa20578652104854b988902d0e2c54a81a838a80ba0621f5a0023009ffa0c99a2a7f7a5f6976a01e145a01a083854618184d64008ef23f3978e10747d7152a06a0e28b527fe832668a9fde97da5da8078332324836e0f68516817a01a08385463c6815205b9fca7e880b201b87d63ed8eea3b98ffe0088ac21374f1b7f7a01a0838b6a0c99d16746843a10c8af230c8c2a180862e81984d63ff8eea3ed837e1f584920289fca015822626988960754c93818833200a809a10e9fa2813885a30a88224bea065206cffa45e90190e2dffa152a06a81b8b520c9a5f6976a01e1a98e923208bf63048c1e819a0022db848a97f9fca05980b21068fca3ba8fb60e2854618dc516806454b7fea5f618da042152a05e0f6a06e1a984c1153e6223cc454b97da04280b83262da854a3998e6e818a06e2d286a63208bf63048c1e819a002122a5fe7f281669718fb63ba8fca106454b97da5da8078b6a3798b0e68a9fde3248bb61d8901e35a914a3b8a5f6976a01e3798b0e68a9fde2da8c922ed87624078d6a4558efa41a854e1528d424178d2a206a04d34ac6d20268b561c9481b68a9fde1d8901e97da5da8078de62c38d427449d161b186de01f877e1d986fe25c90ba42f8f1a3c390d2468910e34aa0622068a8e68f4d2b43b8b6a2c383262d28c862fd8ac634a8eb5443c9522538a5629d89e22a49ce5417da2a7f787fe417a04e1b1807e1bf505f8109a2a74586d20268b561ca8a7225289e281b86a63b5501f248892a8138f5f1b4809a)) (q (packedGroup 6 0x817a0662c58f0e0059fea0c8847630184163f3915e3e8834938cc6020059fea0359fca4428f9a45e8fc63bca00211c816638c5d1315a856e0cfa0562b89d120e760570cf856e140803e0e69d131778ee968ac33e2b78aee0ea803e14059a398d8f9d3dac33e00e80460ea8ae2140456b802833e7fe856a11ea59e11f9fca819a04205b8f6915ac56a45e8f9a442c0167fa8f0a143a0693ffc0167fa80727e84f0b0c88b2a0d2456b15a8f0a810a61e81b4c532fe8c513cdc1560604f0b0059fea0c89ffa1808f0a3c3cef2800456b15aa0413c2cfc63ec84161048ab200283813bcc6228104eeb19ba0413b8cfa245790361944e330c88411388c4428004a5727789ad12bc0720e2c3222c5835102ec096960401712b835602e8016800838a301a0662e38bf6334438b12b80ba0eea05e0e28b5e819a02e3baa0423bc857a1808a563b844a7388898238c438b80b84ae02e83ba81783b2807838a80286863ba851681a8b0e379a04215e8a563b886023bca06633d84a62eb8fee3bed15e4424ef302e857a0cc8b8e0ea803e9688501295c0ba005a0020e2a00a0cc8a553bac38a80284ae02e83b28078686005a00280686063b88eea8104ee312b83620e2a00a02e83b280786860eea05e005a0020ca84163f18ee23f9902e129865633d8d02399a0668188c123204eeb12b83620d780ba005a0020e2a00a0cc847611ca0667f28b8e03583aa3ba99e202e8016800838a80284768198b8e12b83ba8178d028158cd13bac6664bda58a3a7c2ee0ba8055295c47611ca0661f5dfca2e384fb03583a902ec0ba141a01a99d84fa3f38ef240080ba005838a967a5921808ef913ec0160e2a59e68a40bb005838a9679ffa800832a80780ba13ea01a151837e3ed8eea3f28ffe80b86064c48abe10544fb0e2a01e80299a202e80160e2a59e7fea00280b851681a84fa8188c0239ba68218344fb12b838a10184fa184cb7a98a44fb02e838a80780169679ffa800a00a8198c0613e8e9e183c32a3ec8fc60e0800a10644fb0e299a2802422345f8f3502ec4ae0d5a02e0e29ffa2dc8ab2005a59e800832a02e84161068166955977902ec38a802a01e1a182227fe8b6e2dc8b76005a59e800832a7448fc63f28ee23ba901a3ed85b616c837a27680ba25c90be3c391a21f586123ae42230cc84ae0e284062cf9ffa2dba0662dc8b5a2aca01e005a59e800832a8029d167468546806851680ba06a1a187d6184860e99f805213e82222c08c1295fa0622958e6e3c2841a3f1a6833b8902e1984f0b005a002744816a28590c63c2919e3af667f005838a967a01e12b84067fe8b6e8198332151a01a80b87d618085421408aee99c47d70e2a00a1a18016800832a1f565f38188e6e3165a2b005a0020ca9a2a97c667b3f38fba97165a32bb8cd13b7cede0086593005a002141a02e968a019660c68219d40170e2a00a005a01e66099a31a1a02d660e6760e2a00a0cca0426609ffa668803a05b82027f294ca53584828198c2a2e3843619983a9668e0426609ffa99d838a802833299f843210e8c2a81999fe6688666120a67a7f25983810a676005a01e0cc9982151a01a188843281080168079982151a01a188854299d8332011a592140598399d838a802998205b82027f2847a5325983810a6760e2a00a0cc843210e8c2a819847e6628666660667f12b83ba817a6760e2a00a0cc8d02417a06199ec0d610e8ade0ea66770d584ad4c4c32615184d93b9cfb23a7d17a3f984a1005ce9e30a80153a7c4ae0ec9ffa0c983e2817838a802a06633d8356148850680ba06a8068b0e34b8016307a06239b93123a7401700584ae0d586020cc8435317cee600840170058c5d401cb4a32040170058ef93fed15e40d4efb12b83b27fe8326148851e81a9fde34b820e138401712b83b27fe838a8028332005847a11f9fca819816e30a835610e4017005852281a401712b83b27fe8ffe3ba8fb60c983e28178b6a0e080b27f2816e00590063be90f63fe8ee240b83322c38d2e2b18bf610e844e80ba06299ace6e197664f2d78cf62eb664b453917e4414aaf1b18b2624a86fd152c8522108a5112bc4ae81a854a807a64a2ab80927f784ae81a809a813892a80b805a00a854a8078366141a01a0cb820e08e8f5a3b88ffa1388606993a001999d17a3fe4f7f0ad8f173c58f7d2abcaae81b664b34b8c5f141a0192abcaae317661f1a7866d687ca462174f03359823a3c091592abcaae7f7854a807a02e12ba06a0cc8b4a0db844e141a002992a01a0ca860634b820e138a5f23cfd0024578fcd3abc7fe3cf4e9f2fe8b5e3148ac6446917a43b4c5f2aba0627f7854a8078506806a042152a01e1a78c5e1808675317c20e12ba06a34b832e80b8e6e1388ffa3b8902e1974aaf152851e80746373a78a263ab454b80b84ae81a83327459d1a7e88c5e2d2854a2a98aaa2ab8b0e2c9a05e813a5ce113a002992815e1068fc63f38ee23bc8f3240086367f785128068606) (packedGroup 6 0x1898f9a45e8fc61f5a06611d8c0610547d7007a01e005a02e081a00a80086861898fa245790361958e663e6917a3f187d611591051f5c2060059fea800833e0c8841e1058166967a6261f551072fd8c0281883474418c81081c0167fa9fa201ca04208183227468602188a0020d1815e3e68fa245e915e3f18f3a1078bf63008c06818a06698e91063215d1b1898f9a45e8fb27f7a002746a06d7f7e042081833e0059fea0c8843210d804605b8aee30a85029559fca81985427fe849202c8379746e0421a986263e6917a3f180167fa82060c884ca0799fca18a860e7fea06615e9a2a34e515705d8a513fecffa3e8503b27a89ad3ffcc1e10d4fcb2cc8b860f18be11cbcc12119460f301848e0598419081c33e1839ffa1cb80d6081a0023f284ba3ffa61a0ea4fff0358fca1898f9a45e8fc62b883922e3a0663018ffe01181c53ffc33e0059fea0c88502180841e05481c53f2c33e9868399316cb860f1a6611cbc60e7fe872e081a0027f28c5a123a06634ecb8e3344c5b081a002059860e7fe80167fa8322810857a1898f9a45e8fc6106841230186028198b8e34e84b619a46270059fea0c88625183c20680080167faa0421839fca18ac0b2121832218a83822a88ab20d28eea3ab462b0c88fb23ed917a45f8f9a3f2834a2a98ead189cffe0d1460f00586a240e8206800860e8199d1a745a06e3368676224862a1898a521198e963b4460f0059fea0c88c061228b6e183837e45e8fb63e6917e3f2841a0018c5940ec6a215086793c6c0d226b4ef344b90391cbc72e7e84eaf0598486106460f1228b6e1834d3b0cf857a0e7472f2fd820680080167fa832201c815e1cba062304a0663168f9a45e8fc6107841a180848a8109ffa348c57a68a4c5b0059fea24ec3220d1472f005820630e846515fcdce0d4c9ea2f68e29081c01e0cf80167fa8322112a02e8189fa22c880720d48fa23e9915e44b911e3d98ef234e9fde1cb857e140804600b8052081853e1108cde08e8ace2fda066248893a3168c563998ce6368a06e380a05d24ec7fe2088f191cbc0167fa83222c880720d48fa644b91563e8915e3ce833e2b48aee2be8d2234d844281a802a0548e6e3598eae064457f7e880167fa8322112a0622c8807200783523e8915e3ce833e7459d1a815802a013815210a819214f87fe208a04e2d3872e1c98b0224e8dd61d389ae15fa041815dfa20059fea0c8844a8188b2201c83523e6917a3ec8fa24578f3a0cf8cde819a04215080167fa80720c8857a7fe8b6e0e18f0f002818134ec0167fa8322112a0622c89fa201ca02e0d48f9a45e8fb23bc8fa644b91563e8915e447833e087851a81a8e6e815a0429559ffa34e854213b8f0e1108cde2bca0660158b6e02883853c3c0167fa8322112a0622c89fa201c83523e8915e4478f9a45e8fb20cf804e10a8f0e2d68ab22da8b02316a05e2088b3a8134d3b087833e7459d1a140a5963488d3a05e81763578a52376a06e2a186a63b665570cf857a140a5962b8803a0ea60570059fea2c8802a025a04e2088c5a2fd8441744c16e10e4bef2a18ea11bfc3ee133456b1b188221bf401f0059fea2fb856a81880167fa850e81a8b2a00786020c883523e8915e40da66a80b4eeb9888f9915ac56a0cf80167fa8322142850e7f7a06a01e8b2a0d48fa24578f3a7e89d123ba506f433906d744c152057a002112905d441caca3344eeb0059fea01c8181314e6463e64bef01e850a7f7401f3ba9fa20078c522fb9ff9388cb7e2c04c530cf856e140803e0e64bef7e8801e1429fde3ba80167fa8322143a06a2ca807a0d48fa24578f3a3e6917a3ec833e7468c523888f0e2d68b6a2dba05e819a59a11087f6011816e22685021d285ca2fb4f0f0cf80167fa8322110804605b85027f2854202c8385388dfa2800815e0604c537e8850a7f7a02e3ba80167fa8322143a06a2ca807a0d48fa644b8f663e8915e3ce911e3e6917a3ec8c521ff81822bc8ace0059fea01e833e0c8800a006815e08ea002248892a30aa04e819872e2db802e0e185421404c532fd80167fa8b2a064815e8008c1e97c401f1429fde80b8eea0059fea0c8850e81a8b2a01e83523e9912e3d98fa24578f3a3e7917e4418f9a45e90ee15a833e0fb83be170a05e7fe85022da802e014820608e892224aa04e3148ace2fd872e1ca87fe1d881922ed801e3528ac5314c92a81389220059fea0c88b2a01e83523e8915e3ce8e2206487fe1cb8aca2d1a06239b8c513bacf0e17784ee3ba4e23054815e3884c530059fea0c8807a0d48fa2457911e3148cd28194c533398c513c3c56a1429fde80b850e81a8f0e37684ee0059fea0c88b2a01e83523e8915e3e9912e81b86b217f829a3d98f3a7e88236442c01a0604f0f3488aee2b480167fa83222ca807a0d48fa644b91563e8915e3ce8d5e3998e6e8188c7e32087fe1129fa2977a00138cc6c624a86f915ae00a15a9d12180856e0cf80167fa8e320e683aa0f28b8e))) (q (q (packedGroup 6 0x1348559964d19a3e09196623d88e94d58ab9ac8695626d16245a919a45b8f8243698979cfa535624c912980588f284a695621c912620c25227989494add16e4368a954accf82193a689415d05a41550e3469909744f909542bcd9e29d8ea13e4ceb62a3e6a62a549b32ea8df1130d89e26c84c26288ec262a8e3a42b8a629bb90d246691969b0987d250c9c62348a8d130c9b23b484c2278989a94e90d64629086434919a4658f8229689ea62389f2583897e25e90ae2a198a2234974a0c7826e99a83020c298862838a120668e5a3ae8eaa3258caa30e989622888e662486e220944c326c8ed294c960e273988a5d298a225098863e48a8a61f84c23368cae1279e95250d8a22a18e4e0b689429ae891229698993e4e73642b8f926208dce38aa5926238bc26288a8694c960e273988a4ac92b60b98e5a3aa987e12790e29cb88c262498961f9a54a9a0c91a2946593628a53258389ce62288d29a090e17f7cb862f950e36288a869cd90ae3e498823738e2a5d28b9e2a790e243991423478c3a3aa8a3e39689426214f933e49749250d0ae39382da7f7a6ba4668a5a29790d262698922a78942234870262349b3526989e42ba7361298b9e9e098869d398aa38ea74a29898829bb8dce43490da389919a45b897a25f89b227c89e227a8f82465907a583989a623974a0c7826e3ad8eba0c28966325819a6288caa23498961e288a21b8a5919e0e73642b8e4e5d28f920b698827f78dce4668e2643489e294e98999dfc25e0db677b3738e259ddce3a9a5677325a82a99d5ce3a9d5a5359dbca7625266d7411905246690e63e090e29b583019dae6be9a44f974168f959d9c55a404d16e40467630aba75f4368f7745b8f759cecdca3718b019cdd74a9cd989e3e4d0ae9cea69646591aa46690e64348f929bb8a0294d675b393a7069d5d0a29a5675309280559d3ca869d1674b42b8e3a298a6969a9a6ed815e0560c067473968ea19d0d046414919a4398f8243883029cfca022a5673b42b8a1227fa5365e3a6ed9a3e68e9a55ffb7fe9195454d15e454673717298819ccc2da2a4a6bf9af90d19cbc8ce628578f5e38f819cac9ce0b6a72795683019c8c88e33566af3e4a6ae1a4671f2448a72252671b0b9a7172a082f99c4c912252670f1c089419bbe53a2a5989a26c89ce2448a7a9bb670b2a088e61f988559c1c28299a6703298904643491821a48a9a3418e819bfcb3232066fb1f688619bdc91225066f343990e19bbd60e9bac25225266e71728e25956e55a0ab414f09ba669052c14a009814d9b8c5a21a566df2dea6db2cc8be59b5c95e2a566d335d8d8e2c066cf1278695526c31a52666cb13986399b1ce421938e7d98dc4e619050af42ba6359b0ccae3ae578f46690d142bd0ae6218d42364989a29a978e622989e26d83162a5974a58390d20b6a6bf09b919a3e083019aeca96434a6b74669fdf3e09196967578f29a864e7f7a61a461896e4628f8699a974942bcd92626a6b642b960e27c8d8a36398aa4ac824e627a6aa620828e13982ca14b808a0db50af98d90ae622974a364989a9ad8d4229aa6ba16898823738d8e5e3a626627578f139826e4ac822a14b836e0b9802a0be8a1a2888a26192989e94e987e10e978e4348c2a165919a2698f820c2819a06b88a662566bb364989a42b988a5d28e3a09b989e94e987e43490e246690e63e09196414830a3ae84821a54f7327089063dc66b7364989a36285ca62a98829aa989d9acd0e29abd0e641450af1798d92626989e29689b62418d424ac8d8a36398aa9aaa53a62090d61998dce139918a18e858e42b978e24d836e08a852d97ce5f242b66ab38ea53a9a5a6a7434a6a346691959a7c4e617285919a6d0d294e669736f8eb59a4c9ce2a5668f465a68b46690461a366874358a959a0c49e61f667f1d287d199dd18a461666b0b6830198dcd8a62a662724189b624da61f95ca539986ce3a7f78eb6461a5f3462919d3dcc9360ab90ae4628f71967e56a0c0659739f8a9695be56e46165932399891960c4e616465330c49499360cd6e3608b0181ad0e63e4605f43890e645c60571a3a01f3e09ffb46690457f7ce3a39f5d1b36499a32788e250d3c0820d3598329c8702251510716b89da0ad4fb303f8f7b3ec917a3c74b932e58b9226b47d730a8cd119bd17218ad0e63de437f2cc8be1081cb3a1e68be9007e042081a00a007837e96787d618999823e8437f18a9fca0079ffa1f586263e6917a3ec80167fa8206802833e0c8816e8108cde819847e2db91060df8682150866d18ac01e7fe86263e6917a3ec80167fa8206802832211e862a02ca0020e08b6e2daa0668178fc730aa671007c7d61898f9a45e8fc6081801e0cf80167fa8322810857a68a8f6a66884427f2a002183a0662e3839e99c8409668c0d613e840a0e651071f58206802833e05ba5b2337a53266886251f5c7d681044fb2e184f93e8cf9e45f8fea12847d718080167fa82068028322188a002) (packedGroup 6 0x17ba1ce955a10d9ccd08e13088ea27a8bda1f399fe67c87321f7a70f32a8875995c4c217ba6261028bda2ce871d989c3620d79065838d636296a52e437913a4358bbe434908e07489ce09b87fe2a088ee23999ea67c99fe03b80f21cd887a06b81a283889321b7878232aa6f9982c2d29f860e313096364bc92ea0a8822e3b785ee3cc8fe606184a283842ff0bf894a189d63667e89ce5e1826e13092f24ba99f6296a52ea0390da167907a3dd82aa08a822e08c862667b919a076811e04c872267a86e21e3a14687da5db1cfa5573cd81563bb8f39466c01e005852d189d2ee4bd87fe2a08626462c10e047a5f9189c6267e891873ea8f4206542ff67e978625282fd45ecdce38a42ff58d89ce13099f6296a52e43490d6074908e2ef917a67a82fe67b86e224c892e08a82a235085ee904917f34a853d0bfd63645e99ea03c80ee09b87fe0bf89321b7876a9c299f29c388790bfd63609b84c24bc92ea0a8822e17ba1120658f3a3bb82d605582fd45ec0ea58d826e13092f24ba876227a8bdaa0487d21f299f21cc86de21e893206881aa45bc06208b80fe3178f2145ac8aa1e5907a4368a9267e515f32588a1453c0860238945033c0ce26b51470a4805544fc3369824c2f0ce8c2d44cc2da461512f0b6a7b1445c9ce9cc50fb296a6250d3cb2e0d350f7188a55543bc33a9954fff0ce8ffd3abc3263ab456b2c78569439c32a976437b0c98379137c32e13744db0cb84d9138c32e13844d70cb84d50e0c3260e0441b0ca8419104c32a104441f0ca841d105c32a10546f71b186f51bec6c61be434b0c8834924dc90624d492f241892d41fd0e641f4eef4578eed3d8d15e3d84f274578f25317d17e31750cf45f914d418d17e418503345f90313e7d17e3e7508b44f908934cd16e34c497345b8971432d16e45a4ef74628ef5421d18a42150774669075409d19a40950434109131431d04244550734109071429d0ce4294f574338f553cad0ce3ca502344b90213d9d12e3d950c345e90c11d1d17a1d14edf45e8edd3d2d17a3d24d334518d312b1d0f62b150c343b8ac542fd0fa2b14a174328a1541dd0c22854ef74318a1525cd0be25c474741d8745008cef60084eef3bb8021a0bcdaa39382da954682b2da83870c9838594cc9de29ca531950cdae95067bb27ca7b92abc07e2ab44fb0cd84f9183c32a1835d130ce9d1115fc5d615f66630cda66196cc33a96c68272e3a599426ca8a4264cdf0ce8cdd1c7c6d21c7472b1b4872934fc91a34f422724782250dbc3320db43a70cd83a50eac3360ea44330ce84310e8c3360e8439f0cd839d0e6c3360e649532448951251c912251494f244894d1fec6da1fe47231b487211c9c6d21c9489b2a28899110c33a11044370ce843510fc33a10f443b0ce8439227ca8a22748972a28895228ca8a22848a72a288a57fac0167fa601b007a019140c33e1404c5b0cd8c59975c33a97548671118865252c9e229e89120998949a08c74e26b681f1b8878da06d9fe681a06e23b99ee3228c4a81f68172338c4a942680308aa8020ab487b0bf8a0e21e68131d288ea1f4494b3648949a03c9ce0ada75e94b680b2738f7e94e68071f9885d3dfcf7e43a672b09ba7299a2e68a37b680309b97859ffcb36368a7fb2b88be19fdca7a350826625267f309d85619e3ca7a24482669e367ef1e789ad42dd0b646367eb3258d0d9f9cb3e2f9518709b91859f8c26e0c067df3628e259f6dffa1a567d708aa7119f4d0461a44e573958e522c067cf28aa7cb2938ea941ed16e41e67c737c9162465d19a4658eb5400d15e40066e73738d8a9b967c3393a6959aee6ba9efc95e256a5519eecdce1768e2d9edcd8a17c84a59becd0e21d8c3a9be67b32728e4e9ae67af36b8df1416c9e6416493324189314add2b645a67ab28e89ad3e0cf82466916237c601f278a01d9e9c33214c67a323388d223099ee67aa56667c677f14ca77e14d679b40485613bfc0224338efd416cd9e41665cb0cea5c99dbc26e0ab6753241822a24d670f06b998942dd0e642d508f466908d9bace5a3628ea1417c33a417601f244a01d94cc9129c35983244998144ed13e44e49ab26189aa389601f361a76d416c91229da6e93f8d05a3f84fdf44f8fdd629c40e19251873908daa954458f1639185628c26e1a3a01e99a504b99d9049627c9da9e6549b9bb8ded130d49a130588b09aa751620c9a6268859161fc7e6294574b396a635583c91229e9881130c4c26274f932988e3a3e444c361f974a13098a662289ca94c960e16b826e9d0869612798a19e7ca123ad679b0ab866e37b458f4629165162c58a26a858d954e5520c067972898a2a19067932418d5224d678f36789499e2c64e1a367870c0a01e1a5678322381cd9d2dffa1a4673713985c614d672f37a8eb23398e759bbcbbe459661b36aa619965c9ca298a595981c912981502b46290299acc9061b8892d403d19a403668b9a8916142ed19a42e89714acd2b29c16603)) (q (packedGroup 6 0x3356867526893542dd0b639d67734388eb11e5c7961e4892a9dc68632828e75a17cef2008685b2a1a85709982f9a14ca46218684f0e48dd62e6684b0b98e5aa03413f030813d9fdce3a36aa7f5a11d1a209d8971a0ed0963e3681b3958a51a03cea63a88a522d08c1a3216753350a751a00c96e37b67f732a8eb19f5c7ea2c067b337484ee34f67af2828eb19e8cdaa3ac44eb2b88da10a4c29213a678f05ba5c919be3ee19ba54167fd9fe9a542ff0bf94d59ccce4e9bbcdaa3ad66871b7885995fcd429f5489395f88921fe665716aa7ad95cc74a226652f277a78d90bc7ee21563ef09d85aa0ad624b36a8f91891c08e1c851470a5914567fd1aa67ee06a0c259f70b399f308a82f967bd0662d18b4e3aa59eb07490d22a5598b38e8e754bdcd423aa52ef95c892d0bfd9fa0bf99fe9e888c267c998a23399ee1f988d267a81be0708a8a4bb92f62a0a70a1c28702015a57667d891e94e8a524348e369a8a6c188fc13227a8bdaa04623324ca2272efa68542cca8297e508b1b88932209908a42c617f0dc8401829c9322ef90d62a44f133c49141772c2663685a0736a9a0338e8eb5675c9ce2a7578727a8bda58de52e1f344eb13a82254bccb4e1c952eb9bb892d466c7e6225518b32c888145fca9295c893545acb8e0ea4c4345f89511dccefe42f401f007801614c46271dc90b90bfd6360bf9a02276978667e826e18981ea07d81fe31099f629ea7b243690de41e8f7644e918a0aa822a67f916a367a78e25489de1b799ea2ea879545ad9fa6818a6268099fe3b6a81a7f6a0167ec99ea055806e0608baa3ce8f4245aa5ea3fc856a1288482343518b58d82fe68099fa189a7b243481d231099f629e81ea5e1826e462859e0a882664668d9e9e3895227782fa14f8a4e34a884a3aa519b4bc92ea3b6a17e82980a601781566758181462d6360bf9a0267e8c4267d918a46659b3432a80ea0f86de3508951462ca7a27682669ec8d9e9e3918a436519b58d82fe68089da5e1826e67e9a062988a964368f760ab806243481d2310862607a84c24bc92ea46699b21708eda874a11e3cd80a605599d73ce8eee0b48301466c9da2988a964368f7667da8024328a7a244a542350a7f6462c95227786de67aa80e67f4c9f3b78f59310c62607f81f658d978609b99fa0bf9a022768a5a2a490d243590da074908e2ef8f7631082aa08a822e08ca73267b919a67e8a5a6809a06354892e1b899ea3b6a819310d6360bf9a0227699fa2968a92437913a4358bbe4348906189978609b92f24ba918a0a8893224d806a3788d4a3558de642e80ae1da99ea03f88ea23b8f1e67f99f267b87424308c423278d0d462d6360bf9a0227699fa2968a924368f76432978609b82ae08a918a466ca860be82e644599d5462d63668089da6818d5236a8ded1cecd52950462713092ee4bd862629ea3ee1ce826646291991cee3ee18996365e1826e67e82fe68089da130a42e0a885aa099a7b2434873a3678ece892473b0999dca29e9a02891a7123788de627790ba88fa24a67a80ae1ce8eda399a23214f86620ee90368898fba0e1642f8fb862658d99fa0bf9a0227682669eca42e3678ece90c642f436907a29ea71290b895227786de67aa6562598dde1e263ef58d978609b99fa0bf9a02276859ea0ea3ee0ab683b58d9a022768f76a0e68438178a9da0fcbaa37d683b4368a9da0dc1d24348a9da0cce5a190680f41e90ca2ea878a2598df18fbc62608aa3ee67a859e58d99fa0bf9a0227684c217099b236ba6569ecc9da2a7665743690ca37c8baa67f63ef29e99fa58d82fe68089da27799829c499ee3508a5e2a490da432a3ed976c7de21d63ef1309636170a54266c462758d978609b99fa0bf9a0227684c267d86262418a5a03a8a9243490d64368bbe4328f76976a3ee24c89360ab86de01a8d5237885aa42e99b21cc80ae1da80fe67a8f221f287c63e79032260898624e866289ea232989c5120ee85958fbc0ea67d8a5a58d89da13082a2018a3ee350892e1b7a62667a878237d66271f28b9e37d63ef08a99f690b8d5224aa4128fb853e198a62640f87fe3d0819684465db58d82fe68089da67e99f62968a924368f7643290d20748906189978609b84c216782ae17099b236b90ba02ba5da1dc8df1976d6364bc92ea45b82d694d652f2688e29838c9e2129a6f69c48bd27e9c0961c94ca332b8ebd21ec7022f687c90bfc4c258d92f24ba978667e826e27382fe07a81f607f894a67da0e2296a52ea0390d243590da16781d24238bbe41e8f760aa822e08ca73267ba65621e99ea1b89f9e7f1a5da1e3487b67b8dda4bc92ea1d888ea27a8bda1f399fe67c89a21cc87de38a887a21d8d4236281aa0688ca224b8c8a3b786ee7e991022ed67334bc92ea1ff88ee23999ea67c873621e81aa06b81a23b78f323f981861289f99955ce3a9b060e358d89ce13092f24ba99f6296a52e43490d62efa0e267ba6569cc99ea03b80f21b889320a8822e) (packedGroup 6 0xabec51e0be4e73755aaf27608e72267897a7538686abe824e0b26afb7629d5674d8a3628c899a267aaf6144864a751aae6181975658698f227386aaa1085926366af728d8a1a0be6af37559cee74d8a3628c899e25e8522145852a0b29d4e1929d4674882a21819619ab7dd360d58a3628c8a1a1149d76755aade1929d46181aaf26438e6eaba9d81abcca3628c8a1aabbceaaabac52a0be6adf7559d7673b8a322678a1a25e851214585067488eaa76082caab79d4dab9dd5674d8a3628c864a75186066406ae322c98f5ab7ce6e0a89629ab6ca3628caad9a3ac9b6a3a6adb1398649ab5c44674f501f059847240784a1ab4ca8a3366acf2e3a661ab2c07224e6ac72a2aac305b80d60756abf3319f41155c282a488565154c55625b855197bc0761bda5ee0616abb019a529aadcc1e1129d11979cb22aaba5e631569e72d7a9e5aacc15eaa969e72c5a9e6aab67233048b8e9c86aaf01ca529aaac7a634a6aa7301847612a901f4078419aa7c0b2aa76aa312aa65e0626a9f2daaa9b11e84aa97f83812a8caa22ac8c55aa5c0feaa4d0723cb6a8f057846e1066a8b3b0a7dd722ccc63ae5c577159c4622e9c89712dc4a72888ce2329c79aa1c8ce23088d270f5c5722c88c67156a833048c7da91c1e223f5c4b23388d271242bb03182baa9166f72788a76361a6f5a06ca7ea066a7f1ec8b3a023872958dc9ea58d6a7b27188ba2a46a03271aa01a9dc9c62a76a73393a6c1a9bc8c232aaa6a3ac895a2598a92a1e8875a9ad1a646a90969bc88762558a912f4cbd238a6a670238b3a1ec8725a98cc1e2d2844e3216a5f2ea9931a96c2522516a571108455a94d13a4376a4f1d88bdda92cb462d38635a91c0860516a4314f821e1406a3f0c594c9a8ec3623668531a8dd41e2ea93bda8cc2be04e6a2f0bc8a51a8ad036978a529a89c6068c76a23a88aa264f088ce4ec6a2723488c64f56a2350693be22f93e145fc9b645f6a1f30a8435a24cb8ea24544f51688ce5136a1b2728a95a85c87e27e8a91a84ca5e2a46a0f29788ce2a46a0b024809a2516a072b98af2335696f29ea6f5a4dc28236b89caa5ba843a4d8a95327c0629f8830a28182d60b480a625c823a1b28c9d95fd0ca3dda57d26cc9ca234a84226c6a032988a91a7fcf6608e69fb27682ad95fc9da95fa541a7dca0a21d657f95f82ada7ce5463a969ef1fd8055660c9de66069eb0b882de047810e0154e7f3908e7da79cbb2a78d0c63eb51973939195a77c98626987cd5e3d78e94d69db1d681c2226617f2e7a17da75cb1694a8c520e06227296a225a38e8e21bd69d329fa9cf31e8ea5a72cbb203f91133ca9111a71c88e23d69c322ca9bf1f7887d9c3c8ca1f787369c3549b35494999facc3a9fa69bb3128e423a0549b526892d956c282956a535a6de5e23ce69b3115a5b211a699f272a99d9c9c26e9c969af0259065a6accaa5ab69a727f8a95a68e6a62a4699f26f89da5c8699b2998935a65cb822df89ada64ca5a24d698f26d89c226e96eda62d72a2739cc9a4fcb36a4f69870d28ffa19851974658a91a60ca663dc697f09d82ada5ec6e224c668b38ea68a3ad697727690ca3dd8df225b82ada5cc02a10e696f28089fe954696b12d8469a59c4262c0696326f8d5229aa865a57cdbe9d9e766468501f4078fe9a56c2829d0868da55cf06315695319984e69e5519746590d1a53cf76436a539a52cd5237b677b99d8f85173c5ce9de508b26e9089a51c16e015694319986bda4fcb3218d50073079005a4ee53aa4de59243469172a1a6e953be6f294e473b1cea05e94e54cb0bf831a53294eda3ccdbe3e468eb2968a915e3d78e94e54cb0bf94caa3a68ef2f18e55532d4ca0bfa8f2a3b964229695daa46a915a3bc2fea3b94c9a4cca86a37cec29ba54cb532a8ea0bf466f354866d532c2fea3782fe94e90d29a8831a53da556532692f30c817a10e65832618982199a581a4ac2da0c16927074a535a48d016404a06aa47d1a2623691b0b68e4e9ae69175d29631a3be8eea3c4bd72f28bd62c068ef0c6a8de94e90d2074a8ee5d2c2e61999749a3ce8dea3ca699a44c50e19068efa3b814e53468f39a881d2a3b988ea3c690f3048b01a42e05e95069072198639a40d0a205350b300a90b19cbce3a36aa72da3fe5ee1bd68fb0d7809da3dcbda38b68f30c694cda3bc31a51a68eb0c694e9a39e52aa38d0723eb68df0c694e5a36cb461c968d71b8a4e9a34ccb234568cf1b78861a32cb4e1c768c71fb8861a30cf9645d68bf9bc8a95a2ec9a21f468831d28895a18cc4aa188825045c1160a2a881a2dc7de41d68b33718d3da2bca4a21768ab2d38729a29c73697668a329689b623186e2829689f0708055889e22624d689b2a0a70a1f9a8971ca8b46217689303583a9a23e8523aa688b13f8d3da21cbd22c0688327c85fa0b2687f2d59065a1ed09643754d722ca5d90bfc2fe0c494d5a1de6a24238e3a32a8eb22598881a1ccc12321686f2918ea9a1acb7a)))) (q (q (q (packedGroup 6 0x7b14ee3abf846a1158c1e21e86560cf8a3628682fa09782467b18ee2ab48ffa0fe840a43d8b322e190ee4c88b0213b84f63da84413feca8a04c810e07d8ffa015842219d90ee6a79a966a388ba7ce50ef7d0aa8a7a04ffb2a28ae64e1938a4e6932233888ba3319f653b8ca36286850b14282f921ecee27b1465743b865621e8ee32a2991662d8cc65d681ae647992233688c276e81ea7d9487b43b94aa195d0eeabf869e2a29ec612e846a1158c1e0ce8656702887a3b59ea6780aaca3e78fea12c8caa75c487b2a29c0a4e685ee14ca6d22f183fe0e48b8e6a7867aaaf465721e869eabf90ee1958e662988ed2a469f367808ee2ab2465719590eeabf869e296910a3b59f367808ffa198510b17b85323628d92708465721e869eabf9ec612e846a43ba91a1958ed617bab2614c46577cd9e021958ffb3feaac921eeafe7b184ba11a8c3a43b8a8a265897a605980e21e982231e981a6028caa2308a5e1f78a9a43490d6437908e421913a9c3882634398061b78b9e04c87cd21ece3a298887a43590da99d8f7639d8d4214c853a16785c217a822a5f495ea273a97d21eca9a2a5aa7a94e88aa22c89ca6019812602981e04c887943bca3628c9ec6442867a1909d9eabf845611aa5b243b9e827c19f4e1a18ed617b9ed143bd0ee7a09dae789847a62c98ae9d6974d767ca8a12e81fe0798cda7d09f3a76b886e6548cae630510b7679dde1728ed64429f4d77fc072acbaac9777dd9e266899e4428591767c69eabf9ddeab28faa3d08fa63bc80727b1818205481560579d9e78f81e611a8c1e77f84417b1ca36286ab0a0be5dff7ab860219781823998156767aac6ac485ca3b39ec5442c6761808542abf869e28d8a1aac885ca0be8526ace910a77f8d2e136a66640b865e3998ece780510b01caaca3e68faa9998f4244284d5acedde67caaaca34b8f9a99984d9ac8dd62abf869e266899e14b8532165aac675dab227799daaacdc072ab2ab33055ab2fac38fa9ac8eb0aabfab2211aab26acadf021a19ea5ac9ce923b46b23abf869e11281feac7dd267da9e027df9f862058cea2fea5e5ac2c24e0c76aff28d8a1aabeaafe28d8a32ac29d621916b0babf8a36286ab0aac4ab1714482f9ac4ca3628c899a26786421658679ac2ca32ac4844eabf84260d5836a0cc899aac58d3eac68ae6ac26b1b0e880422c06b1728c8a1a3aa899a25e84f213990f60e78b8638a8ece7d36b1314aaaf5ac3cf420605f237c89e961a19eedac2eafe0da83660cc8a3628c899a2678a1a0be8246147852a1448d3e1928642109842219e8b02015ab030e58595abfc35628d8a1aabf975a64798f20be8266ac19919abfeafeac06b07296a919ac0eb0228d8a1a19c9f060be851e1449ed27ac86861819e821119e4dac0c356abf86726368a3628682fa093851e58685a27b46aff28d899a2678a1a0be851e14486761646adb02aaaddaa2c48211f9daeab19e25993c3c296bc0ca760cb8e0e85d7b96b9e2575cccda7e15d4702a838574bc7862ec5d2728c8a1a3b48ed63628ea91a7c69eab49d79747c0c20755cef301841939cccf62d78bb11a9c00a03f469f1a9849a7498e7211a84567479d56265899a267897a73b834a1a78f9e3fa9d8a12886821a18ed67569d4e172862219c5d1f11f848274baac67475cef2c58b2a75c9d827628e023a48ec51a7c34a3e98fae99090c67629d4673b9d8214c8d2e9938e663578dda3b5869e757664f3b185e63b45cef3a48ec63768e029939d711a9dd2639c8996266899e25e9d3e73b8f9a991aada756aa8a74b9d8a1a9867a15e8572abbc5323b48d8a3b56a8b2a2aaee747aa8aabcc0b2124aaddabbca8a05b81ce07584be028867a336854275e8b6e0e16adb74f9d5e1a89d63ab68679748c0ca0155cef0c8834e24e834a019807a2c58b2a75c9d6273b9d22760893ea9f6ae73ee8381ab8c48e5276adf2db8381ab6eada19d6ad71aa9e01aa6cc6a2c05d2739c9d25a1ac0b2aa65d772a2a82575acc2aa1a4e7339c8602265899a267897a756aade19d5d3705b8cdd39cce720d58a8a265897a74d994e5db990210998ca33181ae75e9d1e33881ce2de81da07a9d7273b87d275a878664c5d3739caad611383562a29d3675d97665d38cc6aa2ccda75e5d7728c8a36aa2864275d9d56286aae2199aaee2a2899a267aae664598b664a81ae39b9d1e760aac61488595ab9c6867629d4e1728ecdab8c67aab7c6aa7626a8b1889d5d74ddd362a298fa5d594a607a9d1e06b98b174dca8a63e8a2e2869d6a217aae139cc35628d8a3274d8e7203a9d56abd822a14482be1929d46ab986065d5961a09b89ce0aa8f76436826694e98fd39ceade74f9d360d58a3628c899a25e9d56118aaf27608e72abf9d4e1a1aaf6144864a751aae61818d2e5d5990e19598f240daa8a400990aa4d84d9abfdd827559d360d5836a0d98a3628c8a1a25e8506147864a7519d229c4860663f990e24a8c7a4199d6139cca362868e72) (packedGroup 6 0x10c642f16fa5810d3ca8290b43230c8834d15ac07615a60a726d8a5a8296ad739690adab1ce3a9ae69ef228889e1d6a9eda96c94223490de44e8d1d295c91229549630748e4299a82da2589075224c1722246a3714f852e34d8da1a6ec6d229e89470998945a21c64ea6e66e722988f198dcd8a18d66132608595970ca827d95e2329e9e2193dcd529475f8f1b49e217d9c6d21b688617d1e4f68e58cee93e5f4323b88557caccd22295f230f5836d7bdca4e3a9522f4958baa48b5ec7a8d94197abc2da9675e9f25b830118bc62e2945e833968ea579eca861b6891679cc2e63968a51788c9e6a96412f1b486d604b89ee1f15e1b27ca6e5783c9e229e8945780c9f224586d6373828e26b5df71128c8577ac5aea7e5de70d58531773c1be1fd889942dca6a42d893576fc93e1ca5dbb361a74d76bcbc6a214e872de8c222c04e7b39e89fe3a15dab9a9a7c1768c9fe284a769767cf9646b8eb9765d9266468d5264a5a3b3319a39142c50a26682fd75dc1ae3319db9758c33e0ce8649155cdbe1555d5f30d8b01756c3269705d5708380623c0cd2e3c05d270328139740c6967fe8ebd43de7421a54ffb297a919267c3fa130499b267899a1a08ffa740aaf67a08a3628c90f61448676192aac6773867943dc50a13090f67585d037689daa1a19d953fec6827b1899e26681e676b9d0276f9d623feaaed267c99e1a0850a7d384c217b8ed568dc57219e499f1a0899d442cb860e74a1b34b84e1267c67a14285c2130499b68d910a1a08a362869d260be85261478996266899e25e9d5a7d19dea0558b2a753c07277f5d2719e85ca3b55a3768d9109743cb8615c839d68dca3628682fa1479e027628a362869a3614982f968dc0720559f667e3510b4429a3677d5d0b3c98fcd68dd10a1a09d0e7b181fe7678682142867675d8a8a7e19f6a21b999632b9a35740ca3628caaf614486761928866ac453132cf9f41442dd5e7438682142899a2679d2675583322d2910a7409d0aab49f22ac9aaf67a7851279ca77e34b83ba9899e0e19c9312abc5d031a09d02742c99a25eaaf614a8e2a3b55d0344286867439d5e7498b4a0cc8682142899a267aad27c8ab261209f2a7d09d0a029aaf6144a77e7ab83ba9898d2e7888672ab793131808fb69849311442dd5e7498b4a75386827b1850a4429de6ab49f223b59f4279e84827538156066850a0809d0202984c22a283ba2f69e1a23caade1ff9edb3ed9e270888189779c99a25e9de33b5ab2638a510b7b1850a016805e01d836e7409eda04c910a1ca5d577579d267539d5677880721a0ab267bd8b2a7895d577439d5e7499d4e755ab367795d571a08686755ab2614c857a19e5d577769e0eab28f9aab4a646abc9f21753dd4e74f86867555f430f99f3f022836d749c6827495d7728c8a361929d76ac45d5f743868228d8a327579d9e19d864aac4886614c8e927495f071398679757c6823b45d0f7579d0e7a0de827b486867c15f3b7ce8fa9743c6827b19d0e7d35f3b3ca80f5743c1fe07c9f4201ca6367ce9d0e7cf80a61e1aacaaafc0feaa2cf2a3ea663705586823b58e0201c9f467d9cb2a77f5f4307f81f21a0850a28b89962668a1a25e9d26ac98ed638a8b3277a83da97387c62158be67accade3215e971f78e3aa9b5e4f40d90021365e3f01c9e270559dffacba52977ec0763cd43a72e183a577deb2a7cd5df33b58ea13baceea94a5ddf3008419773c99a267859a1659d9f3fe9d61763ccaa6b85d7b2e3839d40fc6620608f4240f5d731ae8ea5747c0d60e65cf32fe8c55332c86e3325adb28d8a3298d595303283a1630c0ca0e650ef0328ee32e183a11a7ca8a630450b1428ee21a7831a2a281ce527946652c81ae43b58c332b8caa6304fa32a298ce33199511a7cee2142869e0d584b6177845643d8fa243bc6aa76f50e702980fd3e8c15677faad53b8c50a1a0869e439835612d85de115aad243d90ee3e88ee27769d8e1288fee3f98fea3ee8f263d28222abc9dce73c83ce77d8cf62a29ada542886e07d9df173cc1562a29cf201780a603f818a06e87621ff88ae23c9df13e8cfa27a54ee31a7aaca3e78fea3ea8f4201c90e60d5850a12d8456177aad243d90ee1a08ee143dc16e43d50e728c8a3643986427c1860214286821a78a1a1949036978aacaac59de94e1c0a603d50e714290e64e1831a52753872a2938676b9d1e5d9946633184be7d09e8275d847a7895d1f2a281ae0c694b14e1ca8a073816e12f8cde43b50e71428a8a43984be3368a8a0739e4e76baae27d050e714286821a784561189e827c19e4e4398a8a11d846e75e9f41439c4a23f9a62228d8a1a79390e6181ab167ac5323978aac93e8ddfa3e8aac9442ca36286a85543dca8aab19d1e0fe4ee33cd84a2765487b1d888f1195cc52abc450b21e8656abf8a362868ee21158ffa7a09f061a1850a7b44ffb18886753b8cee27589d9e7b14ee3abf869e2a2844a7b181fe336ab1d21ec87a3b884ba)) (q (packedGroup 6 0x2a186ba7d39f4aa03461f134840e187465baed831ab0bab66af2abceb0b82e60c68a86814a4021a0912ea6786597b4e922156465b36a826e19686aa9d18d427b3cdee45881d29a8a79e9f8465b36a8e5a18086821ff86be19186427b3a3e61349ed29d98e92a98a40a842a2721968d5601caa29b0bebca5d2abcd9d9dae66daa766a626c2b0b78501b09c32a0cb861db08cdaa3286c170d5853da90ea4214c6403900ac130b9ac1daf2e052af26403814a4023508a7ab0586b6b048ea2293ac1f099ac1b29e82f990accf690a6c171ffa402350839f29e8266310439b0e6839e0378b91900c2669006b8b05e84411a7c69e7e16ad7307843da97c10e0e383f9a30c3320ce8455900ca7a81487fe900831a571ac161adaad520dc40a2f5a54d20bc82e27e8835900e052900868244b8ddab0485de367a52ea978bf21ada51d900ca7a81487fe9006407950a8c29c16403b05abc97b4e4027b4a3422948d0633ba3feae2a405b05cd9e3106c135ceabae6f7654f10283fa2e1a54d910c2da390861d814e0529108d520c695adb03ec022d18a523988c7db02c9be9e4696b0d5a969b00cb463068c7d814c2668146bff3078c7dafdcade31f6bf33078441949c9822618591932c0c204e4aef2b38aee3686053afc831ab00a0521ad869aaffa4c9814ec021a0912e312abf229b8e661ffabf6814853eb01a52690f8d52379a5160f69959b01c45232260530c6853e814abfe94960533998dda322844e2d2835631faa822b7837e8d4998a3548de68149ae68ec84768cb6c03350a4431a0a44244b6bff35495adafeebeeaf16bf31a0912e312abf61ffabfaafc869a9306bf33998a7aafc8c7e3078c8a98186ae115660729e85229816bfb1a0912e29e87fe3108d429106b6716a9529910cc4a29b998bad9918266263538d4a44233da43925ec97a2946bf73768e663b16bf32d08b462546bef2b48aee31f6beb26f89d27186a6b1f788b2331aa6a3af6be722caa11af8c22a4596bdf5d29461163c58e37b689f06fa89daf6ce369bb6bd7272a249af4c4221916bcf0c6abb1af2c31a5716b4f29ea607981ab4daf1cb42368691f3e2a91daf0c5aa36b90ca404a5421568d421348535aefc75a2296bbb29e8a51aedc31a5156bb3552abaf09ba82daeaca7a2546603404a601ae9ca86ae8cea2ae7ca4e0be6b9b2978a950a4c2de0a46b9736aa6ee681ab5e39396c1ae4e9fe0086b8fa469449ae1c2e6139a7960be5567145a3c944beb8644b83125596b8b22288f5ae1d12e709981aad896d9ae0cb46a6b5dcf1d29dcdadfc3c2adec0ca05052ef23186e24bb8a9144bd12eadc6b7722788a61d288fdadcc31a56f512f44bab6f2728a6e2a5ab6b434ab679a89a05ad1c31a5166713a46954d310cc429c4690716f866613986be162a90614b4c432778c4144bd12e61dab460c59741ad1dce2ad690d29a8ab467386b4f34a895144bc31644b6b4b0cc852dacac8c6560512f44b986629796022768a9643490da9a88f76acaa7325fe6b2baca974a5f76b2b0b98a8609d85aa67ca9f944beb2aad3ab2a44b82e62768a86ad89b7616a99f24596b2b5d2ab2a09bab4aad8eb5aad5d0d29a8ab4736aab5dacaeb2a5cc8a5e36a89ca2a590d2074a6a259d8eb63af8a123258cc60c1971a066a56223a9459acaeb2a0c6948dacaeb46aca912f44b9bd69d69b7544bca5e44ba9366c76b2bad1ab4e39682e609b87fead59c726dd8daa16aa922156996a13485de0c6864223fab2a1aaa431ad1d74aad1826e5d2ab4a297974a44b831a5536b5f7688eb5ad6ca5e9a46b570c6ab53a4d952dad3d732a4d9695ad2e82e6f56b4736a97325bc96ba29789ca2319195ad0e76eacfe75e9a46b3b30e92f5acac8c656f6b271279511ac8ceaaac7ea6214c58a319398a13c4ccb2a6f8f123455d031278daa32b9d01a6fccb2a6f6b1b009802a071655b074a6a2ac642b30d5827636b90ca40482b2950855a08a8d421348539459c2760aba55a3db8a129a8a69518acdae09b85ae458916645c81d2403a67618aa7e21569dea28484d208a8e763508539ac6e6ee284a7e1ac5c1d29a88306284a6edac4c9da16b8df1ac2c8228e0458f1638e75abfc5c20d583f937dc9be37d5eb30df8b327ac52f378889e64bcaaf513ce41e90f8822847422713c828608964470b887f605f63d70cf8336165622f911a22e24aa41d569c75203952eb2ce906549de32a8f5860691f410b23388b6569410704180020424df74ba8df534dc53e14b8d36140527349c927601552ab4aa92ae0156af70949891abbc8ea95c6ae329b86e25266a876819535a5eca66a5e42b309d8dae27690ca3dd90128fb82b21588b9e03a83720d58401a0fc336ac64893288889167fc28267f5df7271a83d3e8cc1e77d469f1a78fa1715ea86715663f2cda63da8cc086a8c698b36f8ca145fca5a45f6657a67a9898fbc9da9954d33276a3ed242c90a34c47471b2874576fcb4e76f65832de837d10cc16e) (packedGroup 5 0x2cc8bdd4b3c5c20d584baa9751070ac96453dcc2b219696465b58dda59c8676588945612e97323b5849e8df458f16b90ca3dd90128fba54277a9106156856234b820e163462b75680aa3ec453b692849e66742b30ac853a18a85ae4e5462b18a8539327d8ca127996918ac5ae09ba82e6a09d026f5458f138a6167564557289ab9d0acc65a0c7853a3278f72180853a4b385ae09b8556b0484ba16394265089b7e6bf9cce36b82b2b0e8f8a4139dea94d830a1a3822e08c82d6069a85e197458f15583563dc84ba11a8c3ab04853a4b385ae2768a6e1639a726b98dae18aa949163ca6e15583563dc84ba11a8c3a196ac1214e92ce16b826e4d68dae0ac858eb0e8f8a3549dea441a5360c293f24fd80620b482d6069ab914d6c7fe3769b6a3548eda6ddabfa127a3c144cc53e2d0aa35155c53a4b391320c9832e15593594b3c53a1968f724dd8c9f65c92ce32753773768ece13985ae09b85c28f1832e44c8356779852e350822a36a989d44ccc9e6944f7314e826ea0b93763279bdd14ed132196853a16a9b361678f721968e5a0b984e61928a8627687fe980822a0999c1695690aaa668d42ac866030b99f072a182f967cec2e0155133196853a16a9b36647859e70b91321398a6e681919e2ef82feb048356705852e08aac0914ecf7214e93970b98a8609b89da9568f6e67c82ad4e3c64a7c186453dcc65aaeb9b9d19bca4a0be453b1969c2e9a29b3614e9b9e36b8a6e4e5938e09b89dab049c16241866e3548f72ab8a54245881d242ea53602b82d645b458f36b89da950858e4588a12a49453b36b826e19687fe9c1a4063e2a60214e668b1969c2e27687fe44c84e636aa68a14ecd423549c16099ab4e14e51331969c2e19691326e76c3b3db8f76074900e413830a158847a1a56c373bf8fbd327c5ae09b89da36a8e3a3ada55a46891aa4588f6e81a8dee44182ae3548c9db0cc8ea95869bf22d81aea6f6c2f451838e04381c21d680e50c3c8b606b830ea0ea9bdafdccdeae2abcf0b88a51af2c4ba1156bb716b98a1196c3161966b6728e88a5a8acacaafd687f2b58ae62f7680f0fe84fa1025f2b2b986d62bc86da7ca67672b68aea2f867471128c89902c0c207164031b8953d8f9e6a23af6273026a87d814c6e25ac5f4f25c8a15196c65a1779622196a0520c6abce5719f4b0b98a8639686b61a6a9129d15d732d08fa1196ebb60c6865aaf28a861ffabb20b98e5a1a886467d2844a75c5f4b39682e6))) (q (packedGroup 2 0x48fd6d659c9d025cc40b796d8c2d008cf720ac924648f865a5b58a6e591ac12a6797222418d524dd969236b85a60a08deea19949a458807e07490ba0c0830a02d82d20b580223d982354ddcd521398daa681919e4688bbe432ac0a37b822a167852e0d596214d6cdae1698ded2f7c132) (packedGroup 1 0x2319682b25b5924a4908f720b980225ce8e5a441a602097923e16785a65a49622139aa3a779864a35f84261088b024518dd60e48595))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(5,14315832778760),(7,8599305172590600),(8,10461626014239),(45,4511425704489997978),(46,32936921749),(51,4439367835568378503),(65,35452366857),(66,14175569224269),(69,17133872687239),(75,14320680120977),(79,7047339143139972),(82,13766483845257),(83,38401752601),(115,54075535),(116,211743),(129,1173420042735280538865814),(136,201485),(137,12871251863699),(164,48048275),(174,13766483585673),(191,50419776),(195,2038411894682563606),(200,76581413),(209,17349448422572),(210,76597285),(211,27971127435),(212,8777846443307177),(219,15691170269828),(222,20210785996294),(223,17074301029544),(224,20217228447238),(225,20217230544390),(226,39219120644),(230,7825802244214951),(231,32805066936),(232,30914203270),(233,16036109831814),(234,30917873286),(260,20486200776202),(261,20492646374443),(262,20492643227146),(263,20492646372874),(268,25009673871),(269,31455795371),(270,31452124810),(271,16105367230090),(272,31455794826),(297,17625670340792),(299,39219120653),(304,88232),(309,21035958691346),(310,21043475934259),(311,21043474884114),(312,21043475932690),(314,8883537140631764),(316,9023443406199352),(318,31320526479),(320,16655125669522),(322,114368),(334,23110648369),(338,4511953607518947994),(339,153357),(340,21310568424486),(341,128660),(346,22279762250253),(351,17143951617705),(354,13081444705446),(355,1989234445294581491184150),(371,9024343210295991),(387,40026002959),(388,62773993),(391,11060216605472282),(393,3811382050662549564425),(394,3699313055896068),(395,2309849960702910756523),(397,34426185964),(398,25550480554),(399,172869),(405,39354912271),(406,13279124560415),(411,57775764),(423,34422242984),(425,18151608422916),(445,11406618723912196),(446,11406619797654020),(447,16037456470672),(455,15696548434117),(456,14595962014340),(457,15695473642116),(458,15696547383940),(459,16455541544100),(462,4406374609219097),(465,13693740617076230),(476,276136600307031751799606276),(485,794378681293528072917889544),(486,4439755275991616150),(498,15970888681608),(501,62770347),(510,16108059989642),(518,160563),(523,11688643994617868),(525,307602648368844666901405713544),(534,31730014916),(537,23801450149),(542,28105611337),(548,4313266632893740175),(549,16383207118022),(550,14321487285390),(551,16383207117966),(552,16383207115918),(553,16383071587470),(578,14821020293719602),(587,11970670340647492),(588,11969020535539732),(589,11970670340647444),(590,76564996),(592,24204447889481),(593,29584632516),(594,127701),(595,16796599290004),(596,16797136160916),(600,14539747974739487),(604,14820741380344854),(606,8811240487490714),(614,114241),(615,6486042221299848),(618,17625670316183),(620,4265433113072184),(645,14785832423035930),(646,21043878585874),(661,8670639898856598),(675,51430864984),(680,25028950543948),(683,22280833894933),(688,33604335282),(689,7173748923172946978),(699,17350658479828),(740,8142874722520726),(750,24755147166280),(751,213845),(756,4494257382739767465),(757,4367733621030212258),(759,4475925569089118857),(763,34426189044),(764,33347178664),(779,7826077119501962),(784,8600133716504724),(788,151333),(790,31319215759),(791,7081983121665035268),(802,33885100204),(804,204595),(807,22573777457),(808,51302162991),(818,3377775690813640562191),(822,122574),(823,32126883466),(840,16174761469607),(842,27432946341),(844,19257708261896),(845,6556962062936210),(846,62772391),(847,17212950832818),(864,4566420599288202402),(893,2183830766005553208),(904,4458087161577702562),(908,5840788570236004868),(917,8918925657080994),(924,12674015933009969),(926,26130208839740),(927,13378666921752635),(929,4530145099213014178),(935,6838640511356036),(939,20492642438671),(951,7009925527627107332),(952,31316856454),(953,39611032110),(954,40157334020),(955,7154040715702963204),(956,204605),(957,14680279306769434),(958,203625),(959,7298155903778819076),(960,1145809341412097139716),(961,208749),(962,76605989),(963,35973762564),(964,1044189415392566861326),(965,221977),(966,4439367835580964487),(969,203529),(970,207625),(973,35974289924),(975,157483),(976,207629),(978,199439),(981,207631),(983,28506688165),(984,203541),(985,204565),(986,12806297308811),(989,215833),(990,151305),(991,12426138184068104),(992,10106245711179832),(996,16808198744),(997,221983),(999,201509),(1000,16317171196587),(1004,20281911675908),(1006,203559),(1009,62771883),(1010,17074301002407),(1015,217903),(1016,221999),(1022,13039334943),(1023,31858448555),(1024,203571),(1025,17349162915493),(1027,211767),(1028,215863),(1031,7292867335695),(1032,204601),(1033,211771),(1034,213819),(1036,201533),(1038,4494255868357217430),(1039,4367268376220676),(1040,208751),(1042,195393),(1045,222017),(1046,66431641),(1047,31854777994),(1048,201541),(1049,15696548432516),(1051,207685),(1052,208709),(1053,14539541818414106),(1054,215881),(1055,219977),(1057,213837),(1058,997784500822728020500),(1059,211791),(1061,217935),(1062,16383070510219),(1064,196383),(1065,207697),(1067,34426189013),(1068,7226149638837894),(1069,2256100293058013716),(1070,14539266403634198),(1071,7281835314229838882),(1072,7011619336587609122),(1073,208745),(1074,215929),(1075,201589),(1080,196431),(1081,18151609471492),(1083,31316856457),(1084,7155734524663464994),(1085,1750497354458349078),(1086,15594727956),(1087,7335878509758284834),(1090,31320527015),(1091,52093286970),(1092,185097),(1093,3419217037377049),(1096,40134513668),(1098,52079891460),(1099,16269744704),(1100,4548370463685953684),(1102,217969),(1103,5520509916798281223),(1105,6838365632402564),(1107,15147331818117),(1108,203637),(1109,4511425704497862283),(1111,14321486208111),(1113,3100080424628756),(1114,32125832838),(1115,402066423978864471970310),(1118,8777707397673143),(1119,7984500744212),(1121,39345723908),(1122,6020790444392734222),(1125,4158434066866235),(1126,16383207119558),(1163,4474621125498032664),(1180,3283766948358286366),(1181,9021516841263163),(1194,4544774844022061086),(1196,4402521210646047),(1197,50625558616),(1203,12598928286343),(1210,16040145816196),(1211,2093089445217868361),(1212,14664681468548),(1213,17419644024949),(1214,153383),(1220,31317904009),(1224,104090125),(1238,13237654554444343),(1249,18145167020548),(1251,17205688095898),(1299,7188076619407896),(1330,28499324992),(1333,11759152459979334),(1339,112509525),(1369,17625112672306),(1385,7083486392946823),(1411,64072345),(1421,4494186185598529672),(1490,34007774903),(1505,4494184054620508808),(1507,6677212184090),(1567,4511425704499190426),(1568,13700725567154),(1569,32806906521),(1570,7507624615810182),(1571,51346173471),(1572,32805857940),(1573,12404565787831839),(1574,25920284945951),(1576,4402521210633753),(1577,17205014639659),(1578,47395926064),(1584,24471752329),(1620,30914203273),(1632,28642218644),(1634,8606205401180),(1640,9024343486081720),(1644,1018956427990389002675982904),(1653,47270109209),(1658,38545963096),(1659,4566454062713768580),(1660,979322498721404693058692),(1661,57685525),(1662,57587543054),(1663,16388996622),(1664,100203126),(1665,100203129),(1671,17280321822925),(1674,16174089332391),(1677,25819968167),(1678,8739903607201327),(1718,29980456631),(1810,8880507415749201),(1813,14183645102673),(1826,51303194159),(1851,20493314315786),(1852,12814822948522060),(1856,8330240356399),(1858,153353),(1859,16037322248359),(1860,31452124815),(1862,17625670855352),(1863,24471752335),(1864,3500680253165605508),(1865,5922471102452356),(1867,6489131342348984841),(1869,32126883471),(1873,20217230544393),(1875,13431478794),(1877,2237908869945502217),(1878,20217631100425),(1879,605607921918219961953244322),(1880,33603536538),(1882,32139222187),(1884,16868134970027),(1885,8389224080104991),(1886,32125833383),(1888,32122162822),(1891,8880634651270702),(1893,4548368743010462272),(1895,75297902),(1896,16534224409),(1898,92567095),(1899,4494115958587740834),(1902,17626208512699),(1903,16863167064708),(1906,8883537143515285),(1907,14321486996107),(1911,20493045880330),(1912,4638372090181943480),(1913,16792295135913),(1914,9859947972275220),(1916,8918859357731008),(1917,6777679135239344696),(1918,35988446733),(1919,6876917142532),(1920,17140997254809),(1923,33476151444),(1926,17626208497305),(1928,55937177),(1929,27016958317572),(1935,13431479821),(1939,21799390178355),(1948,8916931445363899),(1950,34015381179),(1952,17626205108411),(1957,4405824855252557),(1959,38417481242),(1963,26289258395167),(1964,8742042120313000),(1969,17069324948064),(1971,2183901958838959641),(1972,4155611592277526),(1974,20282449597444),(1981,17626205108379),(1985,66401428),(1992,8034223312409220),(1994,54363790),(1998,20138030271492),(1999,15691170269833),(2000,7754676517046417),(2001,2199422119911302156368),(2002,34007774905),(2003,577218729236978143343638),(2009,31733160643),(2019,29583836825),(2025,15695473642133),(2039,16042292236455),(2042,14311925762056),(2046,196417),(2054,14311925769224),(2055,34022468244),(2068,1958710903261749343256),(2069,2291114878710806),(2071,193377),(2074,219935),(2076,6415121025106489),(2089,6677218756628),(2104,1211226842520268868513961),(2143,6204085126615591),(2185,7984501533204),(2187,4620284498969406008),(2188,3419218117953556),(2191,17138985554577),(2193,14595962014345),(2194,16808985176),(2204,28507736741),(2260,4620075866645389880),(2293,16929735394966),(2297,108325998),(2299,25854790888985),(2304,3609433902138296890),(2305,4265288415329817),(2306,19364910217),(2314,2198916021365287972913),(2315,29175936695),(2320,11056490702459935),(2321,27827707019),(2354,5921439236297348),(2365,4620286964944654421),(2377,14937676148402),(2378,39217809924),(2379,66431689),(2380,32805067465),(2381,38400704026),(2382,92324437),(2383,8319469927309884),(2384,25854794034713),(2385,4566173758381447842),(2386,4566173758384342178),(2387,2291816842317275678856),(2388,8399621993494),(2389,51303997999),(2390,55463656985),(2391,17418838718651),(2392,16383207117454),(2393,27836912270),(2394,100201495),(2395,195425),(2396,14321487286926),(2397,13353362459780),(2398,7084723748284552),(2399,1990149329748900575982102),(2400,17074570515112),(2401,8847113526539938),(2402,2125489689979423114394),(2403,4313548934653516954),(2404,108293663),(2405,4406446558069308),(2406,32138435755),(2407,26289258380826),(2408,63823590),(2409,50617151536),(2410,32140283086),(2411,32122162825),(2412,31858448015),(2414,8811378329081483),(2415,32797448837),(2416,61971139),(2417,20217227660815),(2418,32123213450),(2419,26486067365),(2420,20557327504388),(2421,27295045803),(2422,11759150178277958),(2423,18427031591428),(2424,203557),(2425,3948154343934477),(2426,203589),(2427,3523669570886154),(2428,196437),(2429,300148345282963164646997562500),(2430,7753915220167812),(2431,156455),(2432,66418324),(2433,14664677542548),(2434,38394409491),(2435,187149),(2436,7647677735586966),(2437,157479),(2438,8606205392956),(2439,89440853),(2440,199467),(2441,2273153362441838865557),(2442,62773990),(2443,8354875116201114),(2444,2328567203056293877914),(2445,34426188524),(2446,18444337812484),(2447,17693851636392),(2448,204661),(2449,199463),(2450,191337),(2451,32124522121),(2452,191301),(2453,17070924280404),(2454,17074569463976),(2455,156429),(2456,30914203279),(2457,199475),(2458,38401752598),(2459,16455287541928),(2460,62772457),(2461,213885),(2462,20560825044495),(2463,8177645703238280),(2464,8812821709165722),(2465,31730014789),(2467,8392516071479),(2468,47270115353),(2469,100201527),(2470,108053077),(2471,8777839191879318),(2472,211839),(2473,196449),(2474,16802687543),(2475,38537558064),(2476,6128983214411520585),(2477,55463919130),(2478,8396819414554),(2479,47386997785),(2480,51303211567),(2481,13378666921755195),(2482,25550483114),(2483,22005416226863),(2484,8777776389260450),(2485,22071995285018),(2486,16317849112744),(2487,16455825723560),(2488,21998971150361),(2489,4294794424961043598),(2490,17626208516283),(2491,100201593),(2492,220001),(2493,34022468292),(2494,456370537719474817843784097350),(2495,17349179200172),(2496,7426338631385907772),(2497,38401764895),(2498,27836909713),(2499,22967492581961),(2500,6554203871033375),(2501,53818516),(2502,53835412),(2503,16796599294612),(2504,16455819415183),(2505,3100077202092564),(2506,3416946066076180),(2507,1807455655650426018379864),(2508,100201019),(2509,16792699089556),(2510,8777913827689634),(2511,47270113307),(2512,22071994236438),(2513,17349171307179),(2514,51422459952),(2515,34426185915),(2516,11979542804607061),(2517,16791649818),(2518,15494687),(2519,181017),(2520,12426138184068116),(2521,33347162275),(2522,6678145414169),(2523,9857679023157780),(2524,44994980974),(2525,100203063),(2526,195359),(2527,4403547941469507746),(2528,32132898959),(2529,2290838927062038),(2530,22007026841144),(2531,32123213455),(2532,6129301867162806804),(2533,29712021170),(2534,14820737078283286),(2535,100199451),(2536,51303215726),(2537,32797451427),(2538,8670640302034070),(2539,51302161483),(2540,33618519735),(2541,17626208522393),(2542,17625667169945),(2543,16397909530),(2544,100169271),(2545,4300824316522552),(2546,17418838718619),(2547,34021169307),(2548,55314774064),(2549,4367592540483716258),(2550,51422457904),(2551,9024618767167672),(2552,38394410009),(2553,16042560671909),(2554,12964304722907216),(2555,2273154701721233337481),(2556,10915271776422937),(2557,26267649106511),(2558,17075106334888),(2559,8883537141147816),(2560,13237654554439703),(2561,16247379041997),(2562,3418732770896904),(2563,3321064998818619016),(2564,8177645567419016),(2565,4620003840698401357),(2566,612804715951486085588665498),(2567,3026854291336740506632),(2568,4439684908055106198),(2569,32132126375),(2570,20217633197574),(2571,16255827478),(2572,17411578094746),(2573,38545961040),(2574,171807),(2575,8530729332986023),(2576,6678160371231),(2577,6903672443376266777),(2578,2365748710334849447596),(2579,8389854532038313),(2580,17280321821380),(2581,57780890),(2582,66431642),(2584,1797563678895679484238404),(2586,7710284467727),(2587,17418838718667),(2588,16455824414892),(2589,14539750794894862),(2590,181071),(2591,33347178691),(2592,16383207118025),(2593,6849877257783378491),(2594,8813030826407607),(2595,8918445423958724),(2596,32125832847),(2597,2032968233056112577156),(2598,3826385085903479428),(2599,3735817411837107844),(2600,6677217972756),(2601,11759150178277961),(2602,16864778488452),(2603,16247379040923),(2604,17213353486002),(2605,7444245411029359130),(2606,8706511870202504),(2607,57604880472),(2608,46226083),(2609,16247378249867),(2610,16864779538629),(2611,16247378252869),(2612,6633281917997047855),(2613,4620003013775628873),(2614,16313948932740),(2615,17419505599163),(2616,10315903189158404),(2617,43646994948),(2618,47270111824),(2619,2338043516301079040674),(2620,16802689079),(2621,4620463861112598697),(2622,13491739103365),(2623,9471478259026436),(2624,51420872217),(2625,17618139180692),(2626,24274246069785),(2627,4367909821669803170),(2628,8812954844492442),(2629,34426188475),(2630,13043267103),(2631,110128671),(2632,81554975),(2634,38401752590),(2635,53303467),(2636,34022458043),(2637,16265801247),(2638,13041430047),(2639,34426180325),(2640,9020487260794544),(2641,3500820990655270020),(2642,6777820216993819192),(2643,73712213),(2644,29712807607),(2645,14327750679119948),(2646,1750497354997329439),(2647,26327090226198),(2648,4406377427791892),(2649,2236207379969595496098),(2650,31726066345),(2651,32805857988),(2652,31452124805),(2653,14820949679419924),(2654,11968745252885012),(2655,9857679029449236),(2656,2092666197649927188),(2657,8534653696549),(2658,51300822575),(2659,26883437141),(2660,11970671011736084),(2661,8213862748890262),(2662,11970669802986004),(2663,28494066265),(2664,26332602871888),(2665,47276933720),(2666,3717520846718006296),(2667,15696548432533),(2668,12805490428047),(2669,150285),(2670,56732355),(2671,11759356201950751),(2672,11759152459979278),(2673,16452059996303),(2674,1034912775658797272068),(2675,9024618894564013),(2676,17626208770733),(2677,1895103815788792836),(2678,14321487258247),(2679,15969947823752),(2680,185125),(2681,3948291647621645),(2682,6837403560780425),(2683,2198916836179791387780),(2684,1211263844870033907473058),(2685,11760047558270534),(2686,9859946764315668),(2687,27430351021060),(2688,24206058496073),(2689,62758083),(2690,15147331832453),(2691,24204447887437),(2692,24202298040397),(2693,3252647643033599254030),(2694,47276409436),(2695,32126884011),(2696,14183645152849),(2697,9020278788355635),(2698,33885114060),(2699,8811378329097365),(2700,11564908352134),(2703,28504840256),(2704,8601641915870372),(2705,14389803556489),(2706,34426178245),(2707,17073763371081),(2708,189281),(2709,8245948559214730),(2710,2039434103625912880),(2712,31863166629),(2713,31326309001),(2714,4158434064505391),(2715,4300271738986058),(2716,51300824623),(2717,47270109257),(2718,24202299088457),(2719,31328406153),(2720,17349448419532),(2721,13457771911508534),(2722,150281),(2723,10492233734966797),(2724,166665),(2725,22343495977988),(2726,2236333553466789681826),(2727,7710687120911),(2728,2020290018772521988),(2729,7711492429322),(2730,14389802781321),(2731,39217809933),(2732,7711492429325),(2733,31856088719),(2734,39217809929),(2735,20144472722436),(2736,27693764239),(2737,8602977844762),(2738,76565005),(2739,32122162831),(2740,122591),(2741,16311525660298),(2742,20218436406793),(2743,20218436406790),(2745,27295334551046),(2746,32941099674),(2747,14252096430734),(2748,39489129999),(2749,32805857945),(2750,29576481434),(2751,6450857984216200),(2752,4439682292277390471),(2753,13041432095),(2754,1921998405724320063501),(2755,54361592836),(2756,13237654827074073),(2757,55463656974),(2758,37822085),(2759,8601300734403755),(2761,8876374043689521),(2762,7046785080271437),(2763,39329207300),(2764,39329733124),(2765,9707021),(2766,17419639777901),(2767,37740656665),(2768,1750639672490209812),(2769,25943924760),(2770,24742807188),(2772,6413467594572319),(2773,24274241076761),(2774,47270107673),(2775,26266703248921),(2776,8328096005657),(2777,16383609769102),(2778,92600953),(2779,16808985165),(2780,50651232),(2781,8388132922269838),(2782,7048441742037636),(2783,7049060217328260),(2784,16315023723157),(2785,25550483092),(2786,31460258987),(2787,3356036055969054232),(2789,6890379494644040223),(2790,47270113357),(2791,65910932),(2792,17626207205524),(2793,34426185876),(2794,32805062804),(2795,16255827481),(2796,6554205078699545),(2797,4406370307423769),(2798,8811377389573274),(2799,16383071558791),(2800,7590545883693593110),(2801,8883537143519956),(2802,11911330875537),(2803,8811378329097355),(2804,8809174866932875),(2805,32830049),(2806,100267641),(2807,3483370986013784088),(2808,5248526285815321),(2809,24202298039885),(2810,14595404382297),(2811,33886689996),(2812,31858448010),(2813,2310156698885835814059),(2814,8883537142196428),(2815,17349177612459),(2816,17349171320517),(2817,17349171307173),(2818,11971292709300756),(2819,1192226299807374662530714),(2820,109243),(2821,16792293823124),(2822,55915668),(2823,109210),(2824,51302949423),(2825,21594305742362),(2826,16655125669531),(2828,16383071298190),(2829,5316572067735800836)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s36851,get4 s36851 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s36851 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (packedGroup 6 0x2a790d243590da0748bbe4328302a00859e14b8356af7a82141ac6f608d8f6641a6bdf296892dae5c91e2468501ad5c39e0c7a72e54695362589515ad4db1e2589b85a41d516ac19525a17c39e546682f434a85e436679335189caa1990d62ef8a6225896824dd93f608aac0a5a3672f093a719985e5369859b21725e6f22a75c4ba4d951561fca8a61f544f08a93750e7c3160c6839e516839e0c6ab52272aca20e7831a573826ea0b974a5534d571f988e2b224bff2728baab1388d24368bfe66c439f0c5831a2728dda0e78d565138e66298a8663b190d2435a6a22efac9ea41822a099a792955966d513c39e0c58d560c6abdeb274d5735582660e782e6b064d57355831ab26a936549544b08aa601355c39e0b983160c689ca37686665d2a952139a42e16f8ec6190863a1629882a4186be2918e5e219822a09985323508da22d08b4e2cd88623558a62a1990d243590da9a8a676432a72d355c26e72590da3dd82aa03a87ce712917e56e439f0c5831a2728d56ad5944ea4d839e36a968a297ac750e7c9ca0c68d560c5ab565138a9e434a6a2ae58d560e7831a0c58d56ad589ca5138a9e434a6a2512439f367839dad5c26e355831ab2988cead56ca7a0b9541ad5c9caad58a9d355c3160c68d56298ab8e35589cab28eb56a194d570c5831a9cf8d56b27e9365114d579cf8d55512eb9e2969449ae7e7325ac544b2728a9e434a6a2b1e4d570c5831a5129462a468a5a3559451a33ca82a3367cb2a08c7a9f2a715355cd9e35568cf2928861378ca029544d572a08266254a71e261898216f85360cf853e355859a1aaab9e42b4d572a08d56293a715355c6d23aaac3e31e8392973476b31ea7162a0822aa33a0a502bcd56241826e272a76e0aaa0a6378806a42e876a02baa961bd6c9bad5a53940cd0323ed6c973078861b24ca824fd429309182910e7c5be0e76c8f1f988e2a206c571f98a8631e8ea618d885e2388a4e291ac560be4fdf0c184963f78f8d9a0cb02961a681b22ca821c08855a85cf8e0749096434aa15b21ca8224b89361b7822ab20c66e2156c7f09990ae293ac19b1ec9ca36a8ebe4658cae5966c774659681725ca9e233970e7258a5a9a46c6bb1a919da9aca5ea9a6c7333087715a4d6923a86c6f31ea5f16e5e82e6e55b8fa0b9b8db1ad02a1866c672d1906544bd12e7006c630b99d61b17e9365a16c5b58785aa6376c572189dbf0259dbdb12c8d2b126c539b58691b13c8d22a7517337b82eb45882ea45c6c4b434aa759c9e7269db8a02acf65ff12aa5fe0de6c4730eaa59a2fc02264f67c7a2f90514adcdaa9f18df227f92b59f1cdaa9f16c4329f8c7aab86c3f9eca54a3aa689b239a899814e0525aa4243066ac31089c2420896c3b06fa565ae4c9caae4685f074900e432a85db0bc2820c26b9341190520bae6a29bc82e9ad3ea523466b4369e849e6ed6b270d98455569c38e5696b239a881d29bb8a120c06af70cf833a18e6a4ba929065a52c49e59865f30d584ba11a5bc797c88d222e9bc597cdbaa2309bb5462da0697ca9593c6c73646240db0368f199daca629da691f298ab41a25c26ea0b9b9126fc9bea52686329ba8610bae9a69bb42270ba8225992e896215597b65e849e6354d67359a64a2ec66170b6a536053969d351c962272a86643a905643690ca434900e0748dae1698282625989a94d856237c86960c28d460b480b22da847a138a6160e04963a4789caa1990ea41590d699d90d240981d229882da19389613cfdb166608f3e6c36ae31f988e62174f3f23499b12ffc22aa5d4963390a6c6258a66a18683061a486163a08d462ff827a05984723cf84dda97c4221926a3b0668305a8dcb2e94a68a703581c59abe6ae0c048af22ba8a59cfc9ca36a826e9569da2434a73e9546983272a865a56ca6ab025e231c09e21a49ca6a9b1691f16992b1625cdae0a0855a405a6f281a9895626d89a4d668672988a959e1c49e9e16803257a8013cfcf3e106685f36b85a60a0856237c8696aa78309a15c9ca169a959a08c5a663867379cc9b8d9a2c6e2969661b17aac1596dc6868e065a726f8a6624b63c329e82520be5f8b093a7357b3cdd6a085bdf02ea74d6dfceda7e245d329e89e609492f245385d1412cb461c745d30a385d20b2465b4128689008c0221968a866f7824e7b39b7e9d6952a66294b97b3c65a6f7802241695ae299824e2a1957e1b89b7e26fa7329d6919e54a8bbe171892e350853e53a835652e598b0a38136174a579196c65a6f795c656b95be29b8d526625bdf0c48021662cc4a6625b370c4957d196c65a0089b3629e89e6094aaf635083125718a6e986864e6dfd3765525b6b0a385c60b25b370c49561627cfba3ce56933508de9526c22a14f54279698ded508cc321fe53f70b9a8554fcc4e6779478b41e87894e5c4e64e5458f163a91d4e5c5c214d53770b982f9491c22aa6052430888f2148feb26573510741386953dcc5ae2768daa7b342b33bd8f85) (packedGroup 6 0x6fe48070c0819e02b839e0c78d6649689ca2978a96434a6a2293a85a62590d62ef855608a89321bca8a2674890638d8e66376912e3b588ce20188ea6c387dea9b480791fa16220190760b5903d359c39e0c783020678a8602b8dda58e8d664578122376963a09789ca4968a5e2a590d29a898964358bbe3b58bee350abde1b7809e0d79899457c9ca4968a5e2a590d29a8989637696fa6744d670e789ca02b83024968a5e2a590d29a88dda067963a625936a4d990d62ef831e2a196fa6748d66044a5fa08a96cea664d670e7830237689ca0678a8602b925a2978a96434a6a258e989667b96fa674936a4d990da432915e0c7912e3b588ce2fb8d4245f822a359a5fa07a829656998994dae7324da4d671f28b9e35956fb29792ee5b3cd4277c563b3b5ac7d496e8965b2515f6caab62b1743030679df60c045d327ba9de0b243030e780ae0c78302099822a1749d565b2965e94ea8a236aaa6a43496c65b3a6a2ac588ea1d28ebe352c19a45745d3ad8ac9a6fe4303980819f0e780ae174abd65be822a272824e0999b8e58e8a5a43490d643681d29a88bbe3dda99224c9dea2c98d4a1b1925a5c386f236aab163afa6ee2848e4a0c0827e09e967e067ac715bec9ca5be90d2093a55a5b85d5709382665b445d3af585d20c480ae272a73e5c3967e2978daa2a590d29a88ebe32b9741725c5c2701c35614b598b1708409311cc463138771174c0ae0e7831e701abd627295a22978a9653190d62ef85ea1db9536662958a17495ba9a28d42b0594f5701d56e272ab6a5be5baf16986956cae9366ca56fba198a962979c0555ec7ee05f506b31e8465366ec3e35f8b02366ac3d1c5c6868df40af75596fa1c5831202b839e41a54b772591a941acdda3b58a820939df641a8d42ae8506b1ff89ca41aa53a56c94b6b13998a55e506b36a89ca43490d643681d29a88bbe432a6ee9cc8dea284830209e906a2ea954d41ac29a6eb90faaf7807e2c490696ebdbae66298fd77dc24e9805d575be87160c489ca36a8f926e590d29a8a7329cb95556e6c24e4dd5b9794e95b95bec7160c4905a5838d4278889ca36a8f925be958ab1395cd5bec9ca36a8f9243490da9a890ca3af8dea5be8baa57356fb7208cae6b0471b171852d1c5c39e376831e3b587161c6a73e27296fa6e5a53ab1397256e5ca8243490d6436a6a22ef90ca9bba73227f8e366e596ba234ac796e5c9ca5c78d662ea97255becdaa27296fa2a5a53a2a78a0227f97265ba88c23ad971246a87e6abba06aa8e56fb36a89ca43490d69a8ab162efa7323af819a5be971e5a996ba959a9a95c7e6029d3822a350a9915bed7265ba8caa959971158ec9caa19a53a6e34d5708aa7191c6c9ca9cf8daa3e49b8e5d0a53a6e5a3e643447170e78dda3b58d56244839e0c789ca9cf8daa5be8a962a78a0227f88aa3ad91aa81a8306066963ab1388ba494924e5c68a8a9c287e6a7687161c6889a95d8756a06563b27296fa2a7a73e94b96f223096e6b1596395bed0d29a8a6ee38d90ad355c9ca9cf8daa3e497426e58ebe46aa6f22a7ac4e23096fa355971d6e5ccae59f5b8f9cf972d5a3c9ca9cf968eae756fb9cf96f96c3d6ce09b9b95674d6c609b9b8d660c86221687e623e53679cc9365166c676166589b9cc98f1625e7326e65693a3382f95a3ceaa350abdd4d3d0d29a8a7313e0c33ead24f3f046a579359cdda36a8ed65a449f71f9889d258cc7a3aa476f1db85a627282829d08696a158d4636ba6ce2588a962a78a023428f8294d496336b828243490da074900e432a7060c2856237c865e02c8b6aab990351dbc9ca62685a66258d2e0a0a7423518daea0b8a9694e8a9e28089f694d8f8a432897237c876e2c38b6635940afa4d80ad24fe53a755476b216885e24fa86d02be8220c48a820e789ca674896208a82f209980aea53a85e9e190d64368bbe3dd9dea5a7968e31e876a29688aa9a18931258d9d2a0883122a089ca4dda7160b3934e660a802ad4a78643490d64368f3e0748bbe4328a5a985a7922588d5216bac8677d88ee6c359839c582ce2a089ca24899824d4ab523cfa866b139b513cfd0d243681d23cf89629855353367a7c94d3d9d29c582cea0883120e796864d39b329afa5394d3d6864d393526cea7162a08dda6609b262ff859eb16a9ea12e8356953853d674e8220c4839e674822a09980aea17ab569e1c9ca2a5a53a280968e09b85ae9e19a6dad5c0ae4368f7658b9deb09b9de9a53c9ca9e485aea47685f5a59b6e09ba94e77a40af1ff89ca6ce96866cc8a5a94e90d243590da2ef8f7624d893202b86de230a70a6cb59d3a0883122a0839e272937667499caa17a53ab1399b694b99c1a17e8220c48a824dd99ae43481d2053962d3cfc9ca5a085ae3cf59d30bf962e674abb666b52f7298a86695b8e811dacc7a2a0876a45f8a464bd68230e7831e093a72ead5905aa1794cea00ca822728c7a9f2a716a338d4235f82ce29282de1b7850221788aa)) (q (packedGroup 6 0x4dd825e4fd93324ff940623987e6a26885e27aac8e304a672a045407139850a0b98a8233694063969e7a362a55e4e39d629ecac3e3188c7a31b80b69df9dae262a84d501daf25a19cb14ffca824dd825e09193f60b99aee5029cda50199625a18e5a72b938ea2699f205ba5654ccd3326389b7288fa8994e9c9ce168a7254ccdb6e5c79b623ae88c252d4e4721c86820c78e663b496fa4cc8e662a09376097824608a93f64e9a53a43e90d235081d29a88e46139936717293654e9d66e48d923a5a3971223987e6a76a89ab0e80554ccc6823998ed209b89ce2a0937608a8a629a490da3dd82aa03a90d699d8bbe434a6a2074a91e168859e38eaac63e48eba0c282d60b48dba36c80a64cc90fa24c8d4235686c61b7806a9c293a613993654e9d36269aa5566d9533338e8a622a093f64dd978613993663508d7614a8e7630ea5c24ffa55663193324e999994ffd3fe6579a424e9c46610993a55e1da6e9559b6d4d8ccaa32d93621dc571f6db8caa6d856fb2a088721a0831e4dd822a4fd81a25be973e5ca967a94ea6a695556fb298a6924358bbe434a6a22738e3a3ae96fa24c86de9c2971e955968e730571f6c08caa6b756fb734a5566bb56cf06b83095a3ce3a722968646a895e5a2e6f2a19568772291aa06b99f958dce3a3ae4de33db8f7607490da37855a703a978553ec756226544314a836238a835276b872ab2553ab0c682fd4e9ddae12e84094daca622969cd9496ccae7688eba46a8eb79bca06a378e692280a7e132fc9ce09b8dbea109da2378487321c81a2496831a1429e7a98082e63969d622a08cbe75596de26d8a5a362a842957968631b8c7a13985ca373ac3e9df864a0e480b6264859532fe602097822a1429e7ab2482e63969d622a089ce32f84e6192a7261678eb63628dce957a7b214c8c6e3188c7a0db80b676b922325d8e293addda2273826e4e993aa6a99c1e296a53a9ae90d243590da0b582d2074a6a22ef8f760c28eb63aea99224c82aa0698dba36c8cba2c9806a1dc4cbf09ba60208aac922a09222362a55e30e936a28089fe2968cbe6cc536b273826e9a4a84243590da4379b326ce8bbe3dd913a24ca76e0aa86de16780ea9c29b2e2308caa3438b9e1e096366c95223273826e6cf9222a10525b21cac922a081a20c7974aa37945e09b89ce488a84254c522328089fe2969b7232fcdbe954487321c8cbd476c9e29c748730c68a82068937608a887247692225b89d56597a53a434a6a295596d9488c4e62a093764fd831a06889ce48890d2435a6a22ef8ed208a925a4d98d42a649a9a706a556708536737385321298e262cf898627a85969899fdd496dc3a6a9a55670c51db16785ca5b79c3a273a91d21cca824dd822a4fd831a06891da49689ce48890da3dda76e1678ed248890de44e90d62ef90d29a8908e0748a826239b426cc9b3a2988e3aa64893235086de129a70a2e79b2e230a87632aaa6e21ca6f9496d6e2755a6aa5a1522394ea86670851db6cf9c3a9aa9c1d32fc31e0b981a232f8666139864238d91da510945a517a6c225291aa53b9451476c31e19982e6139864238d81a227391da252912e434a6a2488831e1999ada90b85be13998820b9864228f8dce26b8296252863aabd82929c6825e01584225325223480a6c247351db572950e574a8669a9a6c132fc1a232f894a4769462514a6aa51151db0688cbe25289ce44b90d2074a6a2476521f03c82320aa51db623952e54d915f95594f944be8666e54e4762396965a7a5565954d6709b830932fd45e57485d317495311bcc9cea1945d329889cea10430304d85d10bac9ca0ba427f09782f9068d12e0678a8602b83020688312093905a0a385c63e086f295e811a04a827e297a91a476a5f91bcd05a09f89ca2978a964358bbe42190d2a4695461bc88c654f46f39a8a6ee38d8a0a900936509fd592296a91a55041a344b819e02b839e2728dda58e8d662978a96434a6a2af6912e376839e02b819e0c7963a2728d662978a96434a6a2496915e2a189ca2978a964358bbe42190d29a8a73e36aa91a9bb8ebeac58e46392ab2248792222828c96066827e09eac325ab88b24d986f21bb81a232f87714d9e5a6ace8825496c9ca02b912e376839e067963a3598a5e2a590d29a8abda35989ca2978a96434a6a245790d62ef90862a1a73ea46a6ee5a98a0a23186e22098c3a5a3515f9cfab9d359d25a296a73ea4696a90c0d12e0c0819e02b8d660c4905a1dba905359c9ca1db8d662978a96434a6a2956a7325a0512f0679df60e7819e0c080ae2728dda457a60208a912e2978a9643490d6436a6a22ef8f7677a8ed65c7966eb08972544bd15e2728dda496a53a4358bbe44b525b9cf96fd457c2e6a16512f3b5971d359e73e5a2480723a9dcd0c0c3020e7819e02b880609385564168d66297915e171828e2728a96434a6a24da93660938a8644ba57a046812a97e515fa4da91a6c2512f62589ca37696fa9cd4d676e4ab06) (packedGroup 6 0x1098b4231f6837399894a6e0819e5f747fb30987f9441cf76441682f54b83125a597de9c19b75a08c31a54b681b29f8c7aa23681327a87d16b7c33e0cd85892adcb126b744df006800a15184de2ad83857b4cb6e301848a7b46803991a6229718ab23ab67bf0fb8be57f2dfca880620f883a1fa1e09fd19eee082946878293b632336a8ebd7f2dfca1e0a1f5800e3221e0a0019ebc7828a3559332b95929b3679f06880219e4cb3231f6787926a312122a2d99dfc64e1a465d79758c1e455843d9dccc02985454f15384199cdc78297b66fb0a280cd94fc82297b64d32c89dfd841cb2aaae5d472dfa9961e6872a2788bf140ecbe62f88dce40e55bb56ea53e91c8ce691d55bb91ea48633fa48d56de49e379a48956cc0563a7abd156bca7e31ea55d17ec9f217ea8f5206cb022f8a58635d84f6a2c45bb16e881a841555f0199d46549cc5294a55032c8aaad521d4868a68b1e8a354872cb8b229344eb3423a6a297689663ac494336a8941514c28e16451e752180ae56d81a256b512f108805502bd12e479955e5498666a54a67aa37828e56e945202b90d29a89501549d5269be95b2514671f2338a9956cd5ae32f9485551d68a463550356ca55654040af02b95ad44bd54656b40af273ab5a02b912d551d5469be945252182daa46a76a29780ae56e670b3ad91aaa9c67070b6a7699bed1e60c5955d479e6fa47995b19afc966221669f17b835676b83fd564d23641140af02b959199ecdce9a75e9f03883a1539ca62273a7c67a74693127869147ae706390864e074a701479d5ba47991e921fc87e43451e756b9486479819e56d51eb56b8a6238e95269dd8dbe46aa6a29bc8f929c08a9a273864e2339452551a72e56451e737386823b495ba47a91e699e95460b9a6be0a385da9ee9b2e2cd84e616594e62e1a58a109a6d19afd5ba38e95ae51489ce44b90d29a8a6bd99ed5ae38e864e99ea7012a3c9ca2a3a7319bed5ae521a6fa56c522341192229b5a6a2256a79d9bec0ae5648a5e2338a9a434923632b950102bc0ae53966bf9b095019a3c9c62348d1e450a6f2b13668b09d85aa0ab6687168a68d02bd5ae9a195b602b94859a1e68636289619a1d5ae31e8a862918e5a217954622a99f2521667b9a8aa7254059f367c971243466530a6831d989cd8e2cc84a5985e67a3ab65a72e1a661757c9162468a3a28f9d5d954cb26954657f2ce872995ec80a1de86f5954c92a38ca65235a5ecf0a389ee7b3654f1ec8be9195c65694a65372dba86992dc44e4c464b333b9cf190bccea73c64032c9a52a24aa3e7a7f8fa5841cd2e1375c3301a9c3203f60bf059860e06e8f563f55bfb1519bf9817cfc23f69ed30e0800a1065e9f168a789788c5a2a5f4beb2ce8be9773cdbe7b442370838235755e03a1e0a46d744c7f22295cc333d8d029485cafa8a837d70cea8a0c85bfb991a6667518ab61375b97aa486f5250c9ca2ea89428178de96e3db8e8ec8cf28e95b8f33e8cf69405b730299b6701780fd6d8cb0a2da878633f8bb11e4c95e25a87914d3d34e6d0c9ca2a7487f423a6a221f5b3f38e8eba428a7e16cec9da16b8ded6ccc03a0e85b2f27c8e256cac1560625b2702c847a0e05b0f36f856127eca867a0495744d9142423a6f22a68a9e27e895621d5b0b297a8b521fc88221f89669eb5b030c2830625a896e2838a129dc88856b7c7821bd5a6b1888cdd68acc1e74459fb0a38dce67e49632a0896167ec5da8f559f30b68e4e9ef8a9d4d8e6a2074936167bcf8ea8590962558881674e8360534893292889166cc9b6af75963374a889638c9caafa58c7210ac01626c9baa5e4c3330cab893dac57a1888f6a68a8441625c5aa95f47972758795620c9d266c57872a1a8495caca62ab1571f29ba885173c9e23b08d8617357130b6a6a20748e4e96756fb06894f15a6ccaa48d54b794e8cc648e544332a9331501e4b692c8ce692b53ff2e387d54fdc16ea294253094a01d456e59245653a70f184cd4d8c3060c28a1295a40b79cb80b54d5e7622a7533394e923b4349237074a6a23ae8ebe2849e9d488d046414a7429a8a6f2a69a569456d0d22a6514b76b8409391cbc238b4d9b9d782a931bce3a3a0487332f9b8902dc8721a0831e0688e464528a824dd825e08a93f61a0850a0b99222139915a43e8d4248d8e5a79ea74e9578c6231e938e758a7b23668ed631b80b637285ca25d8a3a14c94429df52373b493665d1515b139850a0b98a8248d972e48e972a3968d8a9578c7ab0f85ca3739159488d222a4e8a824fd972e5ca8d8a9578c7a59052232a0969a5a78d8a9578c7a58b515b4e38c6e9df80b62f19221452ca824dd822a4e989ce09b868218087fe9c99da2378859e0aa80ea4cc8a5a94e90fa9ae90d24358d420b582d2074a6a22ef830aad78eba24c80a636e8db21b186de2c9806a357a70a452915a991a6663b78f4241baaf213581861bd87621e09356139853282fa1062cf83ba7f753574d893554ccca82))) (q (q (packedGroup 6 0x4bb90d2436a4ce3778de641e90ba904878e4b4829e17a92512becad6a8888f2253812ea1f82ea2be8cb24c986d22eaa4ce4ca86e24cd4afb04baa2223ca87e2be8baaa81a4f92beea224ef93b64eca8ea434908e0ba9326a6f92852b5c6922538ad6068a5c231e92692b5c6929708c7a4c3494f04b82ea1b0d41e50b940a230a8ea43481d24a9a92a06b93411a4c12ea1f938a0ba86c23b6894e48b869250791b24f1936a50d940a230aa02390864e435a6769b18e823568d4e30f93164f88ba233992d643083563e6834aa81a2b51a4cafa2b5812e4e28eda2538da2a1f86927b1942a93d93f91a4cafa2b582ea04b938a3b6894e48b8da2a1f86d223086924f2940e2eaa8ea939a51e436892a893824e49785aea5d46930ba812e4e28eda253922e23098e21938a622a490d643aa676415a6c6354869148bd3c250b941a50c940222ea8ea354a8b2435494f04b82ea1b4922e4f0942e506943222e8a62a8090d643aa676415a6c6350894e49485ae9e2522f04b82ea48b941e4f19436230aa02390864e29890d699d971e3a093da30e8a727d9522f29e93de04ba87e7e3922e49793e3193a4894f7c92204ba87e1b485ae29e93e2390864e099895235093e64f7a4394f9e5967b153e316b942a2ff93c94f7d3de1b4a4e62be8ad6772850e148a24e8f6a2aa01f820e8f9a5294f7c6d29398b262cba51e148a2a94f3c266aea538b4e6812e4e253af277a9b94e2d3ae06892814c1c9b64bb52ab09b91df5a193390eac6d21b68a827d0412f04b83aa477928148ad0d2af951df477812e0ea922a4aa93990eac3aa0c691cd4aac2da9daa7e20748f9643491ae0ba928e94e93050ead2aa2b98af2338860201384420ba8cc601081d60ea938a87ba1aa1a8a1e286f860611ba1ca15ea19d4e2caf2180804e11081ae4e2a31a1aaa3314e2c48611c926a12fa37a8b1857a4dce366181a3390eacaf201384422b980420ea867e87ba2de121a3194aad1c647e91de46fa70a48051df0c5831204b91dd4a4c8c256052331b48036014804e01092929bd92a904bc12e48c924a4cbc31247e412f0ba932e04b86d24dc92ae9bd929294e90d29a8928e4a853730ba932e04b99f2a4688c2296930504bce42298812e0b6a6b904bc036014804e010812e434a6a29f0a89649c412f298aa7a2a6928622a812e471532f48c921a67c82ea23092514c1c6d2500a6f650c52330ba9232390930609b82da5a1a76a4ce5307390929a2739306a19523348c92ae39392320ba86d29bd92924a6a53a4c1d0d29a89c8a49b52330ba814e3e591ae48c928f3938caa3ae523305381d2434894a506a53a50046931a49335478e762a194def4609b3e33b8c6d0bad32e0ba93ee47892324f889cea1990d29a8a5564f942eba3793724f882ea4f78a5aa46928d0bae88e4e2a8de4dc91e248c93e227386d29bd93ea16b8daa2a382ea37b8a5e35093064f382669f268dfa23938aa2dc99a79e46730b98671a2ce676a4951e30c491e1a25c99a7805b6f2729b6d253c9e6253688f0c691e1a22ca3e28c89ad7bdca2a7bd50434108fd938ccb0e1e08e319e8c4467c86227300aa8d696c5223875a53a19895a68059ab273a8f143fc3262db90fd3acccaa3ac487f2308caa21f54ef53b91a9163cdae0a0a75a163510744182b55e9c73622f8caaa7da7a1594cd7e88954f769497a653d9652696925a66a462709d8dae8fb862634c54f70c494f5253c25a25358930a0a9226c354df2789891536d4de23194d9a21cdce26b68770f390ed2adc06a2ad4f830938f81a1bc8ee217685f15c9d799d7e75e78841030a88062040685b2d78bb2440a6461229d5938cc07e38c5bfb0839bf9a15c3c67f74a1b0838a197c8c08a7c8684f023a8d9a12c9a23876837017880e2ad682f20395713c0c20e3c0419f399819d625c276625682381987829355eaf4678f863939ead9f4c9ea37385d6a3d66bf5c4864e9f466373938eb921fc87ea3a509f282a6bd3f8cfe24275e0b79d9e6e1519e09989de7e39b9e99889ce529ec5b87a42aa196e0ca7e31e9e816ddc0a609c82a96dbcd5288950e3438a5d9476cd924765b5b951a6356c7cc3a31b59cb27c85f20b258eb3699b2d5f7cc963ae56973649885569e9962f9552f35099b1094c2525f74bef36286362fba626a3b84a5094db760949b6e54b96969cf95a66e0552f54b905a6e142530949b760689b82296952e6e1a916a469b1d094db76a08952e6e18ed656996960949b6e296a91a6c78e5a0b98a86362824e17ca55e14f80b6a98938d569db76378894a6dba53a29690d6a468bbe6c798ea67295a602d9b59672d52e9809b8554bd9ca54b5b4f0999891569c5ee08a824e5a5826e56959cb6729b75569c9ce56959cba0d9b6e0c49696273a8664368f764358bbe29898eaa0b9b1e5f7826e06880b66e09b5a17b99ca08a95a724da8a224c82aa3509b4e1b795a5672d8ea5f781a26e085eea0b9b1e39980b6672835612e845611a853e) (packedGroup 6 0x37987621e187827999e56794a8ca76f884a77082ca11982a2592535f1ff880e795935307d88fd4d3c78264e499f0f090ed137c9124ce8faa3ca84de2cb8b2a2c59e527999e5aa9f9d3273d807202a80fe03d87620a89dbe77048d72cd9dc9137dd324ce88d679480823e990223e6a64679283422679e464d49e6613785424d3891216d85b2379829a7969e6a53286aa11581f20fc84cd137c99e4ce8faa3e6a6469998fa62359e520209e461679352247891a3d084de78e85021808ef22638976194865e1a086863999e3679a81f213383f23b2ce2a3b253534ce8f9a991a6663ea8f422359e5202084de78e8a42287851a0be534f1a0868678d804a07c9d9202c8656132838679884662d6a629137c4de060499f4ce88d679480823ea8f2a3d09e4a0dc859e73d80aa03f9cf61de9e560208342244899e07f804a4799d921b89b29267c45626748d73eb90c63ea8f2a3d083422449d3201c88d64d39cf602a80fe1d887221ff81954d3c91a244aa7e7968b6a4d39e564cf87622ec8bb633f8dda3799e6a7979e663a4abc54cfca3a2448a1e4cf534f7918a3e2448a1e1e98722a2a884a7999e5e11993433aa8e6e53d48d7023809673d9dc202a88d54cfe64a1c8533bab29d314cdc07274c532f1ae9e6925ec97625e48d701982a27cea52918fc6f618f88d54cac86e4c9eaf24c7cfbe3d581b92b3caca2b38cd14c5df521e09f61071d596522a79e570404f244abb9010c04201381c526ec9ba9ac413727b813699f530755c88ce55f404b07986a2012831d4bed306854a4da205a4e94bbc77aa0b404b1a8867a19d84e601242c328e8895012c6a219d867a4bb82c24be828e079824e01253074c1a50a203a16d4c1c80a208a161012eb1a0b2804a90242c34be828e079ab1a26082c2165804aa2952fb0b9828e0798a260bd864a05b924aa29a6120b252ef1a881e619e85c213352b784492b684552d71f992d32a0885d4adc80a84352af33487d61cb404b00e804a013a5f94aac762a3652a718b9d354a6cc0612292994a8cdce19e529bab692fa106462f18c862d388ced63b48e023aa4dd33748e214a2d50612795bd4a1d68a46a52831e086f901fc07e954527b123a0bd01ec07a900527301ca4d149bc1a2667525f27292b52e8c0822e852570179385494c9da9a2524b05ba40948ecb1e95e5233297930542cc04e42c5007113900548bcc129bf522b0f29d0d489df2a00d489328e889105ec17a50848374528835487c276af0521b6b7a5f5483cc2aafd4a7723498811daca761da4f1322d8f1147ec9c248751df273a725473c282773508b299908942cc04a42c51c7099935146cc9c6b134e83273a76d377c2669814d9f0b68a62193ac51333ce5e6584c3f2a08a7a4194ba32cba8e20c84afb2c8a5292b4c4720599ddd105c4161b0e9b6540441701c881606243ab22c95a90e7cb22aae429f2b4a7f904bc476301860610540af940a50a339a50d00dc12e00d86c202b412f2be939a2be812e00d80ae50a80224f48daa68191a2432932e376831e49283aa7b1ab1104bc12e00d80ae2e8829e0e791f92e8c31a0a7c1a24e6412f1a0829e04b46c30e786c104bc12e4df8afb00d81a202b499b42491a25e9469336b827642e42eb3318ebd00dc0360ba929a4a888c22bc80ae272812e49e8ae63338caa7e19e7a4ab8a62a68a7f500dc0ae00d8dda0c58ed500dc12e49e82ea4a880ae376aa063b58ec632a974a79e921a00d8052013804249c85aa7d29eed02bc0ae1a486c24e6469302b929a04b937e1a482ea2bc804e2b980422e8899a50a8afa79e499b38e899a78092aa4924ba34a6935e0a0a8b650a8e3a4774afb4ce81d63389d75256c8b2297895a2598a92a1ea5d902bc0ae1a48afa2e8932a0ba93d6255c8c22554ba31a480ae0ba88b22be8ba2255933d2e8c2ea2be88b22978a9a5a690d12bed2a20ba928a22c895232a9232a3a90d242394d6259aa6a49b4ad748eaa7522bc9c622b908e48a495706b8cc667b9b01254ca5e7a540af1a48952473895247182ea1b48956483a6f652d80ad255c95247182ea5a391cd254c95204b831248983aa4db9bc6a9d90d2255826e49e4957074812e0ba927a5b3931d254c2ea1b486da0c6a5c22a08c3a21580b622a92824a88caa2558d16127926d1a4d2a61a4812e4e080b6507469348283124f682ea5079256273abe64a990d209b81d25b393410a7c50a79e412f1a4829e04b831a482494f36a89ca46546931a481a20a786c30c691f91a4c29e0c691c50a7c6c21a4829e4a6802247e83aa4f446c31a482ea1b08312254934d1b0c94e46f8692272938a0ba89522a790d207485ae05386c1254c8c248046c34a88692272938a0ba88c21b08a9d253c692272938a0a781a248685ae0ea92a24a2aa0e1b0d0ea415a6ce49b469304b82ea0a793ae1b0429f1a4829e0998a761b48d9e254429f2b5aa2223c894e638812ea1f82ea1b48afa4f0941a50093d61cd8906a3a8a5aa2886e2)) (q (packedGroup 6 0xd0c2a61a0803277483420d584fa792434374c9cf601781260a9868200c9dd2263897613084620d09e42137852a1449e6678e85b279686ff38a8de60c694c116cc032774836a0cc86fe376933679885b27818b8600c9dd20cc9336798812678d86fe3768d2e24689162448b022fd8c6a2f9a2721d89e521b18b262378f1e40680fe16d80a215083a5237c32e999913e43080fe3ca8ff21288ca612c45b30499e3616ca64623645b302a80327748f1e40680f616d82a215185b277046ff0499e3696086fe7989e06221c8da11f8ee51bfcb862f842a700c9dd20a9860b0d983870d784c10a9c12678d9e4600c9dd20cc8a4228f89120e184de144851e78e864a79086860bf83561bf813a73d961e63c991a0a9860a647975a29699ea9f8413b2908a3a245891e04e46ff7909e3a263899278185961acc546637456f076a4c904ec0ca015813a076817d0e1c24e137412700c9dd2049835600c9dd204984527979e4674c8a3e28e8a1e0e19e663aa8e6e53181fe795885e20599490e1c0327748a42287aae9049c0327748a42287aaea04980327748a3e244898a287897679984de15b83ae0f483da7819e427968b0e379838689c8f5e1f4884a791934279743877968b6a73d80aa00c9dd279487822ed9102991838615185b31449e3915bc03277480927999cf6262898e25da5ce147836e7949e422cf9e5a38a87ce379934d132c31247941271378032774812603083d6077aa31049c342790803277483d628f898e2878976137852a79981267c893122d29e5a38a9e463aa9e5e3798e6e65f412700c9dd2137852a799834202283322908a3e28e8916244891e287845205f9e463aa9e5e0158e6e03281267819e5e74c9e4200c9dd228e898e2648a1e794886220885121659e3a1519b5d0d0c032774851e137412789c8f5e1e9885d00cc0320499e420d083ea07c86ae13343431328342115445f2da9b250f2c08eb1943bf2c58b6a2ec42730b1814900cdcf60f29d92029806600c8762aaf893900cc3be7959cf60f29d920298032794877a70c40330499e4209c803278d83ee2fc8e0e7998b2a0f29d9273d80662cea8569ef9e062de865679843cb00c9e36079827200c9e360f281261bf9e410f2c0324cb9e350efc03278d812679086ae09c803278d812679083ee133803207f9e3509cde5a0499e4273d806600c9e362c5893a3ea8f2a3eb90c609c9e5613283420ef933a11943bf09c9e5603f80a602a9d927819e6a07b83be1ac84cd09cc78603f80a602a9d9278183be998aace2d69e6233c8bb100cdcf60198126790893a3e68fae99190c60f29e5600c9e622369e06792922a7968b161e18e7100cdcf60f29e56019893a3e78fea3eb90c63ea90a63ca8126790890200c9e5a2c58d0a1e188862ec8bba12c90e603f81062738b6a2d98b62764827278190baa2491623db90d215b9b3aa7ea86694e8f0278e403373d83ca795806624e8faa3ca89122de845e16c833600c9e0602a80fe1d8877a95f9e51117c49a132834211743cb73d806624e8f9e3fa8faa3ca8f9a991849a22a83ca1d8933e79688de23e9d9202980f627589724249e0525cc49a13283422409b2611e8b762dc837a12a827642e91369fa845923ec3ca237876222381ea23e48df73d849a0f2933e79687622379e610f2dcf6019893a3ea8f2a12684ca0499e420d090e6764845e03f80aa781935a7968b320f28b8625c8be14d6de36132834274c845e9c89e6233da9e54cfc4ca0d0933a11750930499e420f28bf225cce1a79a48df019893a3e78fea3e6a6460499e422369e060f28b869b69e5e33b84aa120a66276448db11faad9221c0662c58d0a1e190e62ec8bba23680fe04188de2d78b662d889da1f7827225c9092221533b24487621e09e5221290494cdcb7a16c532f04986ae790472f4d691764159bad137ca4228782f9132c12679084c217b812679084c21778ed679a430311faada3ed8f9e24e41270d084de781833679184ca78d86860498b864ce8fa63e790223fa84a20c09d921209e6279285b211684f916cc91a2458b32a4344fb0bf86aa79a43037919e361a1891213e854216c829a11594c9049c4ca78d9e461a19e5a2c5834a3e78fea0499e5e34084b1049d3361379e061cb9cf60329e5a2c5834a3ea8f420cd8916244891e049808eb1980561ff932e74c41271379e061cb9cf603284ca78d9e467968b160d28faa3d086860cd859e0d08916244891e7949d3211584c253281260af8302015935e4cbc152064472f132859e0d080ea102845613044cb4cb936a1379e064cf9e622e3834228e898a792804a2268cd207f872e132536b4cf8cda798533f4db932e1379e064da9e5a2e199520e893a673d8026028806624e8faa3ca80fe07f8762795933e1de9e514dad36e4cb84ce2d781f207f936a33c9e554dbd32e79a84de781859e0f083c67968b5e4da8ce6797898e25d9de14dadcf6019838a3eb90c62c5859e0d0891226489762eb8bb2) (packedGroup 6 0x3cc8f4a06e85fa92688a2124897e26989a26caa2d917ec5422b385fa8b6833615e8b8e1f5a58917ec4868c4844a11187d6925a2822d68b2255744bf78e84be17dc67a9164477778847617da36a4a2956117de45a11d84ce0c7948a79195be4a885fa23f930691f447778e86a28da948a79194ba17d86be1999e62879950611da31248ea80e113a49627e9e01798e36a541847a11d84828b6a3124ffa4991a8c49a1a85e3b7cc9f365e19e3945aea9e8b64917245916976ae46e76aa1394c1d5962329305797c8ca5655cb772d8cda9269ad732b9ad572ddcb6336a49a3319af5796e8be65b5e576ff802270a5e4b1b897bd778de4a7785e530b6a6ad792de4a0c6907352295be515954a0538f9646baa72541447711b847211d9071455cc1e30c91561105e4b0c59de1791d5c2790e79e5655e3b3229df29255e375c7a77a05355272c59525789e496412a46d781c3c68b642b30b682b1780d5c65658c4a56f5df377c94f50d0ea622d2a312aa0815e0d0a4995cdd70257f80225cd5df36928c4a6885de319da459774d7124605ad732a9ad5266cc8aa35478b2668baa1e25dcf32b8caa6a55d8f9619d8d772dc9a1279ac941ce49a41ca1e5770c5165085b3b1399b394f8d3e23ea5d9300a9d9176ac8229255d931fba649763e96619150e30ba8cc64385d77503a9ed4e1cb0a4e152832c49281105c1561055d4707ba9c5229ccf2229595301983894e0c8224e053bf39793bd4cfcdc64cf523b076924942cc06a48e403b00e90b1224ca2e224514b07ba781189c9da18950a32b29d45332d9524524bef17b8bed1a4c9da1a448a71238cc91b6d0a24a346d71b586da229587f61fa58d74cd14ea828835429c2960e385951e6c79a4295cefa27ac31271c9c62a55bc76f1936122cc8b273ba9c1746c5a26a09d0fa629ffa9b35cf7331895aa9a5cf337385ca38a5cefa1e8a9964ecc4a64e5cab37385ca7465c9331aaa554fcc5c24fc5b2f28a8a4e77c53ef6cb8531162c4e69b2858a94993ee1098b92a0f4dd710984222c08056375ab01723c2560d9852d427ccc60ba909e7225bc71209235514cdce51450cf2c981ba35790ce3d35baf0d9853d5bfc5a25bf5b5f67b885a21787069f55b3b0d59de66cbe75214b5b2b26b9aeb2e49e9d6b4e53a434a6a2a6295116b1ddaa94e59530cd83320fe4e9f3a7828e1398226165805665484222e5a88a1925a530a591463a7aa5d68bc3920ff59ef31daa993c6c8be3c6574f127974d67acbda6ad59631e194292f4c5ca9b48cce2f48b0164ec8ce3454837115842620d59271d38ce1638d8e272a8cae6b458e33318caa6ba4aeb2ba8af633558df0e487d5627ca4629286415e9ca222918ea11aaccf28d746a31aaa36a1a8a4591aac6aa5e958831768dce6cb583f2898a4621557a71aea3553c6c1ae3c64b532cf8b5238a48a722980355bfc9ce1a3968a9a1568f32b92355a2c9fe9f1564b8e48782805562760f96267249c8e3ad9da246aa6c26b1562713296fd56ae696168a7d952dccae7635437231aa7550cc8164ad542f28a864950ac0aa2daa9c92e6c97e2608b99508ce5a192541f2888a2a05f541b3d58ff1503c6d61b6889600d54035008895502c97ea1254039e3a92e22653fba5c836d26eca6626e482f23286e220b4a932728a914fbc992263859113acaca13a53eb2cf8be14f9c2e619153e33ca92554f7db6e47953db2e499514f5c43a46853d32938a2aa7353cb2b8a5a14f1d4be23394ad3cfc28a3cf53c336bab114efc4f634f53b72869d5a15752539a8a6f2694443b3dd921e08a925110dc43aa4b84360bb8a514ecc2da9b5868d4ebca86957539b27c85f29f7538b030888e07881c94e1cce673c53832c780761bd41cb05b81c94dfd37e587a072589537f4df98de16a99254dfc5a281c98ed4dacb4a1149f2221293693dec0f63deaad94dbde263c8536b1148f5e97383da1f4535f0628f3a97883894d6d2426d9534f301848a106534312286294cfcd6e34f533b29f885d18ac05e18a532f278872949cca72a0151632cf83da2f951232cf83da2f851030eeaacd430e656a6789b62709735429dd462f9509395b8e7500bc02e0505073a24a2d9406da4232a9a2d3c7c60296c4f0312084a93b9e65e12a4ca77db9f763799ee52dcccee2fe88223154b6705592712d8ca3a2448a1e89c8f5e1e8885d2aec0b20c9a6463b78aba6c949730eca85d24ed89e117491700e8cdd23ee8023cc48df244898a25dac66412808e1f446ff2c28c5516ccb2a94a44fb0ed99510d0d1220a9c47673b413b11d8c069748419049d0723d1819500cc0327748a42287aafa2908a1e0be8032774833204984fa130846216c933679884fa00c9dd20d0808a0a98332093831a15b813a7649e06124949d16cde4213e803277482a6263897679684de14a86fe79944fb0d082a600c9dd22908a1e0d585de0ed83e60be9e5a7819e4200c9dd2263899225d852a1449e6638a9e3a1658de615199cd)))) (q (q (q (packedGroup 6 0x988845e0a9a2da412a499321e36a84ea47e203807611d81962a98b123cca48a988a4b615aa3112dcc762049458708d81ee161a49623dcb4a1edc4527c8458708d81ee04f876284e98de161a47e1eea48a4e0906e4498b1e97b9386055a49a751a1e5161d38241b91262c7a5ee90b815e055a49a8c4a1e6111a78d08dc1ee84e807604f87628a08b2e08da36a11da47e1eea48a12b8faa3eb8f424318f3639ca1e692681e2a71447701d8343203a8fe065423784e813e07b823692584868a08b2e1d89f327cda5ee203a47e1ed83428c4847692688f67cc9f360c88f9a991a6227b4a2da0f0a662747a45a1618b9123de49a2cba13a01da1e63ba860d11ddd46993a1e68b6a8023e683210d0c44a4d4a74508de2822cb80761d8a8e64e041ef84e813e1d881ee8daa03a049a49608d807623d83429228b1211d8f3a3cd8182879800a05780fe8c48f2e113a78e4318e7292644773be8f2639c80fe439a49a02aa1e69c8a2d90d0e13a04f81ee8da876280e823623d88aa049a4962d2833201d84767cc9f2e7cd8b9ea9883428c48a8605781823ce8f3297aa62215a82a62a98c0a303a49a1bd86fa2de8a5e26da8ea43490d643790762ef913a0b38d0e0be822a24d8d423a88e5696388ea48048f71d8812692580761b7a47e1f2880e0658f3a3cca5ea98886f62a9856aa98a31115ac15eaa3841a8b684722e183ba998a1e5049c076049423784e80768a0832270c8faa002ab0d07be03a84e807604f9f327cd81ee2dc84522d2a87215aac063218a863058c1a07fa62e3a888f60b882f21488516adda23aa29a3f68f2a2da0a89bfa3d6823515ac45212186de1d8a47e1f2856a0f68b26b019eb2362a49d2dce13a01d813e1d8a496049c822049938107be03a84e807604f87628a08b2e07b8b7292553535e18ffd4bce1e6012a4592dcc4860608f3a978aab915ac80e97b41ef8a088222e8413f84e856a07ba46e34aa246023aa668a092f2922807212b8faa3d08f362dca1e691f81e204f531f055845e02c931d42bc1e20504edf8c4815e0a94ad38a08b2e01da52907bcad284e856a07ba36a3b7aa628c490ae4d4a47d42bc15e01d8b723e88f32922a62222382a69264edf84e80768a083223ea8f423cda1e62dcaa4691f4b7367a81952b4cad291fa13a92588222c781ee8da807615a88fe07881968798f3a3d1a5e23c18b729268ede223a48a340aa9e8b6904b0eda5ad223cb7a2234edf94aa2812b4e13a92588222c781ee8da807615a8d0642c81969268f3a97a93821dda48a2de8ad1327c47a06e4ad3689846a223c3e69f9456b84ea03a01794da327a47e15aa46e34a81ea879ab32412456b84e81ee8daa03a327856a925a47e536805e23c886a2b4aa628c4815e0608f329888f4a0a9a49a223a1e6029847206e4ad384ea03a017a2822cba52a3ea8f423cd81ea879456b1b1a47e01784762c788220658f3a3cc8f4697a8f269888f4a3c1856a2dca8ea92690d207488f221a888e87980a60558ad206d81ba8c4847a8b6a45a3daa3ca0cb92563b782169f84c9f536a03a07b8c9d412eaca8a04c9f0c6a36a84e9f327cd8c9e560a46e34a904a2d18a7a7e985560be82e6455845642b8c89560c77a2039bee6ab849e7114c9f8daa13a9258d062059a263279c45536c1ee80e847656094da23fa47d536e13a7cc9f364bba46e34a904a2d18a7a7e994da4dd8556455845555cd572233ab29560e13a11d9af69254c9f11a877a3274fa31dd8fa142cc196983a42d07bc1ee84e8476560a47e67a90b1560c1fa23f50b307c95713e8c80e3d3cb1297b46a32c288229cd41ef07ba47e17dc1fe23f41ef84e90b212181ee922a03a11d88aa715878617d88ce20386a2560a46e29e8b467e982fa2929936079889e12ea87117dc05e0618f3a978a5eaa0da46e34a99528a04487057815617da31107be03a0178b323e8a8568c4a2da05780aa72da47e23f88f207b886a879848606e8f4e0888f3572dc47672d88ce231958264d84ba6845cb780e8b32a15a2da3e8a312057805e11d81863cc9572a0081e687950b380ea13a11da4966bd90b207fa47d42ce496205805e0658f3a978a5ea42ca46e34a95028a05af723fa47e205957356688d255c59eb205880e925a84e91b58df205882291f955f1e9a46d4c1e49a4e2a1e508fc2a208f52a3127949d327cd2a91b46a3205880e78945f7aada1e512fc44e417447711d9de278e84bea30a36a84e831a17e86a24a8802217d955e07aa47e20388164c1a46e9258c9e1b48b46175a7d21c7872629e89e28388d7274c555f8da85fa8799226557847a11c84828b6a312637a499557e36a4a885fa78ea8c26be9306175a47e07da91697c83564fcabee20d45f711d831a17d53076bd9afa34288ca67aa4894a8ddca6ff528b223a599327de561279cdd1a8d8665f0849e60545fb327991d12fe45a0129de211d9e3a91684ba84e82e67cc9f36879815612f9cb6489886a07f81f280e80a60178182) (packedGroup 6 0x72813e84e884a91b807606c87fe2b48faa3d08f36064a1e6057923a8c442bb0f3a5a5072c1b28da813e1ffa4960df82ba9228d022c286d291fa13a2a8a49a412a2da2daaa9e1bda1e68c480c207692d60724aa32c2938642c91260018a733d0818d1b4e4960aea48a2c2a36a340837e06c813e1ff86d2926904a8b68b6a1bda3124e2aa9e87946d3925813e06c837e0aea13a1b4a36a9228d021ff93864498f063d08ff629ca2da11f84a929cc08a04f87fe0ed8aa2879815606346d306c8b7255742bb0df833206c813e2cf93120f984620ae8b7a25c8c2a21686d2a9fa54e2c08d7247689e29ce851e38942bb0df81b20f98b3e022813e7cc9f369268a72216aa7e1ec8be62fc90a20ae91d929ce4968da8cee06c837e0f98b3e02287ba29ca2da2db8aa2a1aa1e52a8c0c242b4a731ee9fdd25cc7ba223437f04f87fe8a0837e22ee48a1bfe13a01c918612b46f7300846ea55a05d0dfe4968da837e91f8d068a08b2206c813e1ffa13a11a885a01caa7e06590b229c8f46926885e3c187ee3158c02972a3110dfe4968daa28204f87fe84e846a01c837e8b684b29228d0212ba5e63ea8bfa3008f42926a3120648152972437f01ca36a2c881b204f87fe2be8f9a3ea8fae9888f423c1a2260df44b3a1d81b10dfcf3692c93068c4420701781564db9b7106cc2063baa03a8da813e1ff81b291fa13a01781963ce8f323d08efa3c9a6223fc837e1bda48a1e18d0a2ee84b26d98c2e04185ae02aa1e68fda2da0ecaacd1bdc13e3ba82068daa03a06ca13a01787fe0658f3a3ee8f32988837e1bda31215a8ab21bfa2da02a846e0e046ff2de8c1244083ba9b7a56633546f7081813e3baa36a80e81b284e805e1ffa47e0658f32988837e3d2844e9e3a1e60808f2e02981568b6847a53a8c2e22e81b90dfe13a8daa49a3b7a49a91f844e68aa1e608089f621b94e106cc13e1ff884a91ba13a01a81963ce8f323d08fba97a8f269888ff22ada48a0dfa2da02a88da92681b28c4856a11b8ab20e0437f84e884a91b83321ff8b860eea6da0df876223886f600d8aa62c9856a927a312307a6d1081ceea80ea36a04f87fe925a13a01781963ce8f323d18f424008efa3eea5ea3c9a6223c18ff21bfa31225ca47e2168d062d58aa22ae82069228b0a74b420784e805e04f87fe0658f463c18f323ce8efa3eea5ea3c98f423fca6221bfa31225ca47e3418aa27cc9f36081a2da02a9b2603fa1e61d89d36b048f5d081c3322d586d230a8b7a2c0809a0ee910a6cc914637484426ca820638293bd2aee47e925a36a926a42e23693862aa8b1a8b6a48a9278b860ee852214a85162f9a3f688ea3ca1d8913e04046ff300856a9228d021bf49731ff8bea9269f327cd81b29228d022c28ab62a884b291b8bae20e884625ca2da6c9a1e64a9a45925ccaba879925616ba45a25ca3f52aecb8e4a241b33d2805e2de928a87980a60558f2e8b6847a0de8aba03d84a206c82760b485a28154f2f2de8b3ea0983ba9598be52fae4b223693862c78b1a8b6a48a91ba49e2e183ba02687a22fa8d92a2a443318b84313bae03a323c13e1ffa282019a13a321c1964c88f391edce660f69162448836e97387623768d8a024a46e927807e88e43bf019ab2e65443ab2c7a53d0e7cf9e0e2423f3c980f908dea52a8341ef0ea959904fe13a04f876207ba46e0e78b4608d83ca1e9aa6691fa48a0ef823e8c4815e1eda36a342aaa692684be12a8fee3f98efa988841a2a98ab22ec44bf11c846e879a2da0edaacd0efe28207ba46e08daa669228b1684e807204f87a691f839e0f28a7a0238b461b487627cd84be8da8d0a12ba9e63ea8fae9268f424318c123cd81820ef8bb28798152057a2da2d680c2224a3120cd8cde95da68112fcb1684e80721219dfd08fcc1e113a52e323423780ea13a07ba46e08da272017839e08f8182054815e12fa31108de13a80e805e04f876208da282ab2a13930bc05e161cf3649090e5105db724448bb10e7c1ee91b86d204f876284ea4960e787ae1e9808ea9998de91fa48a33f84160cc8b5689c8c3e56681123cb4417922a49691f8cfe84ea282161a2da105846a68944177cc9f36105a1e607783c29989d1e932828e2e445870efa9e2540439f92581ee91b86d204f876284ea03a017839e0cc809a2d5a27230f8c2e8da8eea879858691f87a29228d022c2942a3d6458780ea13a04f81ee91ba4960e7858689c4c2f07ba46e84e813e0e78b560268c3e89c833280e86d21d89f327cd8c8691f87a29228b0a3baa1e6751a49a3398c2e8c4a85a3d6e2da0358f2f099a5f930bc44605b8c2d3bac1ee91ba27284e805e08f8f35321c1ee91ba13a04f839e89ca03a161c05e205819608fcf3a3d8892237782668fd823e88e439f80e805e1d8a2820e782373ea8f423ca86a606041ef04f81ee1d88236161a13a8da8b729258c861eea48a2c4aa628c4815e3baa1e6078a9c692682a63f38efa39c4eeb05780763cd8f3a3cc8fba)) (q (packedGroup 6 0x1ca414b050814a27ca6f90d1cfba06c423f7c99f0a24a9dc5072e6227b441b311faadd064cb5e2dba2d1061c7621c9413f06c819207283461148b4a3048c820f3a48a23da03a04f87fe84e848601783a68b680aa08f884a91f8786061924203f423f04f87fe06c8192072834611488f62d28c1232083ce08fa4890f3cb7a1ed43478a081ca06481b204f87fe323a03a0f3a47e0d1a31284e807210f8f3a978a52a0c88b1691ba48a0fc87b29b74347072819206c813e7cc9f36112905e0d1a13a0548a7e214922e91b8fa292243cf072819206c813e1ff9f327cd884a213a46e84e83468c4843ea6d83210d1cc121128ffe10d8e5a0d1420f3048d39072c20e04f81b2064a496072a48a2c287fe0f3a03a99383d6022a2da2da841a91f885a33f8b569e8a312300a616315a1e644781de0308efa05087622ec441b993a2da0f581fa106a1e610ca7728c4443311184c5106c1fa9e043cf92581ca922a13a2c2805e0f3a2da106a47e33f9961106c1ca92283ce8b68b6a04f81b2064a49684e805e08387fe7cc9f36106a1e605586a2061a46e3ce883a2118fba971a312916844618baa1d106c1b245281910f3c13e06c819292581ca922a13a017820e2c287fe0ebaace75e8866879a3120598f3630086a20818f4691b87621e18f063d7a47e3159caa2ea81fe530420f083a2810e9c0ea2e383ae0e8a5ce028a46e7558ab601aaa95072c13e06c8192072a2da84e8b7a083a2822cf83da45883ce8c483a680e89721ec88590e9c13e1ff80aa01783a63cea5dd0f3c44630a93f90e9c7623c99b65083c13e84ea4961ff80724619501072c1922de81b27cc9f360f19d7a0e880e20378ace40e419306c813e1ffa49a072819223da03a083a2da84e8486017836e879aab69e19edaab6436f01783cd083c20e92281b2072819223d845204f87fe0eba5ce08fe13a91b9d561218f4d083c1b2072819223da03a2d28452926813e1ff83da84e836e9738486017809291ba23a106a31208fa2da9e180aa0838fb6ab6420f0ca86c64188c5e2ab820e559a49d08fc19207281b21148b4a0f6836e024a23a00988f680ea13a017848604f87fe3168fcaa1583a687985ca1d880a68fd81860a8823e3ce441b06481ca06c84522d283da0db802a84e88f680e813e1ffaab6401aad68798a7e9ba8bf21d882050aec0a606e41938a0813e1ff81929228b160aea31284e837f10fa9b6aab42bb8a081920ae81ca8a0a48a04f87fe417a13a05480724d741938a081ca92681b204f87fe064a312301837e9e1a13a121854e10f437f06ca49a04f87fe316a1e61838fd63d084b1064c1b2072a282926813e1ffaab6879837e267a2da02c849284e848601c81923ce8f323d2841a91b884a91f886e06e441b978aa350dfc1ca8a082ba06caab6879a49a80e806684e8f363ce8fba130aaf278142bb072a49a06c813e1ff844a84ea3121218c0610f8f3a3cca5e2988841a183a7868798c5a12ba489072e49a92581b204f87fe072a48a4e1911a98882ba10ca03a12fa2da0dfa3124d3815e84e437f0f5837d12fc08a0f59f327cd8866032a312183a1e6077a6629328142630828e27b8b9110cc2ba926813e1ff93864498f42447a5ea3be911a99181b27cc9f362ada46e12fa2da6d89d5aabca47e9e1a1e620e8846111843291644bf06c813e1ff88668c4a13a057805e06442bb0aea49912ce13a10fc07297742bb04f87fe4e1911e978a28212ba139072e49692681b204f87fe0728b3e0f6a13a0aea03a9e8a31205790ee8b6843e4d342bb06ca13a926813e1ff805e0ae83da0dfc44613041cb925a49a06c813e1ffa28284e807207282bb8c4815e0648f32988860e777a1e6316a785072e28204f81b292581ca80ea13a01c87fe0aea1e605586c206442bb0779249072e2822c8a49a84e82ba072a2d90aec1b2aae8f9a991aaf24bc41cb8a081b23168b6687941b38da837e91f84b29228d0a15a82ba07281b204f87fe84e86d28c484be0578ee606346d32d2808a113a78e0dba1e60ed916915ae28212ca48a04f87fe1bf44b30ae861207242bb8daa49a04f87fe0aea31284e815e10f82a50aec37e92682ba12c81ca2d281b2022833291fa36a33e940e04f9f327cd844e401836e29f8bee0f79a568fd95b63a3852a980a5d512cc1ca06ca36a04f87fe92da312301a13a15a815e10fca723f542bb04f87fe8a088ba8a0837e91fa36a9268cfa0aea1e612ca5368b642bb0dfa47e8daa49a33e813e1ff82ba8b6847e84e80723b981950aec2ba06c43cf7b6aaf10dfc1ca0df81b204fa13a212a46e01da36a1ff83ce9268972922843e8c4815e0648f3a3ee904a8b6845e87981e29e0443f06c837e0f3a49a25ca48a0728b4a022813e84e884a91b80768da844e4e2836e87983b63cd893a8b643cf072837e2d281b2022813e84e884a91b8076213883e8da87fe7cc9f3604ea312307a4b6113a48a0db8cf60eda2da916847e18b843e054aaa104ec15e04e437f) (packedGroup 6 0xa56892e39d822a1b78c3a5a443ffa5691e5082c20a54d820a54a820a444825229889ce2a590d29a8915d0dcc23208b8eed082c5d208295c50b7c2de34d420b174948a08285d221c8f7e2528bb238e8dbe09d800e54195be56591e69558c4a270919e46894ba2efa67640484b60d58e764fb8d42134853e159822a0dc989a0ff8bda55f4f7f08285d221c804238e8dbe252827600391f254195be479a55629a89c246791a252e902a2efa67640484b60d5a96a4fb845630e8c7631a84d21038e769ce85669108d420dc954a4efa69d21cc73a174c5d221c94953cbc31650e4c4326e8f2ea284873082894a4798a5a26d85d23df46b70c59461174c20a157c94a440420b08295c20c5820a21c945e1749491082c20a54a820a571855e0038e3a1ad455f1ce820b4478ffe15781a2525800e099820a51da73248791a1082c266298827616a8a7a0828c423509b85157c9ca0c5855d447c1a251c51130c594453ffcffe5708ffe54a8ffe5718ffe4479111448c14e552511f16a8dae479948a354a962008a40608a9596446e71a55251131ce8fff3ff831654c8872440e6aa4794fff0c590c23ff81a2440a24a5f8510344094953ffc3164308daa3ff8f925a74fff0c590c2157c55e0688ffd157c55e582487321c9879424cc4a424aa0d0acc2b20534e476278855243d43e5309466aeb94a51add3d69bb46af003a941179cd4214d45e337289ea39145df3eb95a5003c31a00345bf8cf86068c041c72978a5a589400f17985de519800e17881c616f86b606886ad1addc4a55446af3fe959d178c5e231e86b61ab890d43bde4252245e30c685de531800e17785e216f90ee575975266a976d43bd0ee639a75a64050ef298a91a6368cbe5864f6306895c53d1c1a251d4e6b9bc9b41286ea268f4469b226889e1d587d5003c69a286800e39682e6a444a1b00386b69d3490f18d852211a47472128469003c31a00385de52e473b0c594551a4d86e72880227394377796976d003c5be00383760c695350ddc3760038cbe0c69495189eb3e3a043770038375157e9365d143770c685e2518400f179800d082c9ce0b9a71608a91e1003c00e0c69532a6090d29a8aa85003c31a17790ee0b9860216786b65308276273868236b81a21cea98243490da40390ca3dda54237ca9fa0ad822a018a71604f865239a903640b90023d88f46286823a157890e003820a5d883761a486266c28745440c73a47950ef0c685e251781a250e50b30a0a95e9dd4f7fa10953521cc8725d140430109225366eaf656c4ae7273826e3dfa69126ac9ce09b8d9a9a4458b48981ea2b943679b284226b6aaf60d9836a4518589140e842673402f00f802d014de1a362939a371aa4237289aa3f2853667285024c480526d650afad38a9541bd68e544505f022808614f5043a1082513b9c6663b950070cf83324fb4fffa3c95e13f8d68e53f4af3363853d2b9cae62bc8cd25034fcb0cfa7a53ebcdfe9fb4fa3339a39d3d6c59e14f479b2ce87993d3e1668478de685d4f474008fba4ed4f2f35094993acc8b63ac4c2316a8c212c6c91e2c64f070178f35106c3b61064ef71769451131cdc61314eeb394933d20de8c220d4dd70ce8dd52f4cdce2f448b329788b134cd36a89c4c5f4ef9dae38a488306b8c5d04ac9ee04a44971258fe2220493fa7e893e34c4ee70a3a6793b8d182494918d3b7ea726674a034119222074a6a228089fe9674dd325296bd185e53a5c945bb25291e509ec616257827a16e8a623744e7f35da7b1382ca8261f4dd35518e7d338c90629a8ef5095e0fe338a3b904ac5c60a3825604a82c935cd0822094d3f7d79f7a2089d8534ee05a7ec882281f4ce3208a391323c6e28c94c83373828e1768595317cf1aa0ea929316e7c20944bb329a8bb1315e3d674883cd314ce4e186416b05aaaa5309ce4eb1a46db1b6814d308cdae9fc4c0333197192fac26e7944bdf36fa8469dd4bbb9d2a7312ecca6e58949a72699ae92ebc0661e18afbaaf9951073c44e9734173073a8a605c88951b0c6c22be41ef07b95bd2dcc06a4a04b2305583bd2c6ca860b78a512c2c3fe0fe8b7a2f74afb91ca02e1e0a45d2bbce5634fa5452b4ca82b204abb2a19e7124ae09e849892a84d4ab70ee8b3e213c84e4424ab30ee87ba022ab79213cb863b880e22134aaf02280ca1069ece05048a741088a52a9c04a91440cf2de9289031c0c60334aa302a9b6529fc9e227a8f5d29cca266874a2b289a85122eca2aa2b485327aa81299f9925213c0de40e47b72a0aae11bfcb3e99b46f73088cd11b4cb7a3368cd22b38c2695ca66d1b0c6c2918878680a46c31dd877a80c44a717284a51a8ce52a4f8e8513acaee13a8ce115acc2a9668806110454f34a92723d744c735c99a112fcc5211744b36968e2d121cb3e99643a72d583a510fc03a9c6844110dc94a89c44331e090e5106c08a74943cf45185950dbc1560db41970a2a6fa672418f0888007063800606543a7026894a))) (q (q (packedGroup 6 0x5e4977a0d782ea3318a0a2598876230979d179c3862dd81aa31481a24cc80b61af8f7e1798bda13045e717289ea3738ed238b435f5e49c8a5de41ab06a977a0d78cae5e7442f14282e638d8e3a4e394f6a4b8aba26294010d7cb76499926a0b9838626d8a5a2a590d29a8a3223ae8ebe5e88e3638e8da64e394f6a4b8a863628f7e130897a4eb8c6231741ab139838606880b606a964e58f85caa28923208a85e506ac38613081aa300925a69541ab2dd8f7e53d838626d84e62968a964358bbe17293ee40190d2074a7e20b482d69a8ab5e36c8dba36990da3dd826e47e9332325936206686d60a490a60d7805610b8bd25b38cb606a99924b692de3224bd30e193326658cba0698ded10bc6d6426a44625f875610b8bd137bc3864c092fe6868c8b1dc8d5a48c4c530e189b62968a96434a6a22dd978a06880b66858f7e53d998e9559a112ddc9221a0aa3d2c2c9b629690910e1cb0a0e194e92c2c31253a499b14f931273c43875e693aa5919a4a1308fe2168838667147b72528d3502fce3a270890616898922f791669d599fe02f8b7608b82320b5ac366c9453b1938be90e1d4ea0c4831a5e696460bf838653d853a693abb632299dd14ed4ea0e194f62528d3629a831a0bf8312591979a14e9a3288f899a67782da5c4a6be1938dee1ed499b25289991edce3a29a89060b69eae9af864e0ac9b3e40a816a31443870e1853a68c4387594979a17082924c2930e0e19a4e0089a2223987b61f9a54a0e487562268896a2781e60d78b090e1c312591979a09b831a2529a4a0e199de0538f9646b8edd322d79a0bf80226888a826e69376591822a201e55a3db9de914ed79a667852f06b8cc66c08f8e3e5909646b909d0e1c4e617282fe5e683862019a326928caa0b9999e14e968606b8a1238d98a63f74387139825e0e1852d201c2921428dce4c2930ea278c8a27a8806abb874a451a7a9322cd36683a89a3df9a2277c8c8a1c88ed2a35499b34d999e68389d609b8e6629a8e3a5a19a3217284e66928ed25a390aa13093ee0d78f5ea269a2277c89993f8d5926674c27309a73119fc60219f4f2f071a9193b9ca6219393b1317c5ee3174ec3273a8f209d85a25bf9b0e9f086960ad865e40c88d934dda3e5e58ec26708cbe34d4ec30689a463b08ee63cb94f653286823e8c0b63dfca860b98e5a13985ca362938eac7a55d3cbcee659089cea1990d29a8999a9559a413b9cec20689a4637389f20a385da139824e7e285966da852e36383b67cf4ec313299da3939642a468eb65c481c646a90d23ae8c96690901a46cac8e6824d37132964121cc49a21c892d300d26e6694bb30cea96528ccdd65084a2b6e3a3be9468d0a94349ff27fa3968ea8cea8eb49ff27f8cfe33ca3b527fcfa28e6492f7d18cfa341a51121cccf6342a5051cec7ea21746bf68e99a51adc22a26a46af2988e3a3b88e75199d25a6a142ef0bb8422508464322d8eb232a913634345d35a3ac49173dc9211a400f0c6800d00ddcee00d88ea50344b755c957e79795bd10ed3d29c543ff30096750d9d52a1999489082ca3e28ca996395400f174820a10e800e17391e60c5907294e90d29a8836651d946ea9c948d0d9ca5a0ff400f08285d210e8ec2003867e1af84b652e85ba94e90d29a8836651da7c251c436729689b60d99041174c20aa4c8439159ce56a7c443b10e95c210e9492159950e49695c910ec316082843a174843a08281a25d288721908a5a47191e5190c8722979481174d74a515abb2522443b10e85d251c443b174949200385d2190948a10e91a2436a6ee27faa19190cf2e174c6421749529190c64217495c1190c5d20c58642199e75a552464351590ee27685aaaf8a719174c1a254c83160688cbe51743ff9c483679a697123f8420b0d994960d9948a17483fe0d989ce523946e08294764a1aa71174c3663cb43ff0d983fe52443670d995c60d995061748642552a90295595bd190c3660ff820a57045d31ce83670ff836657485d2555a91a29685b9174c6b602d95a2573ab5a41b90d1082c20a00386666b786410d9c366298894a47989b600385d29a490d62ef900619090d29a8a91a53fa5565534643082829219982e699ea9529b280421ab45d3174820a19082921998ee60b9a67aa54a6ca46f86af0a5827e44b464367e91b5174c316ae3436729885d29a490d62ef89ce0ff820a003920aa46955219982e6ae184e609986424798e5e6ce83664fb45d30ff85670c5945d0ffc3fe57183fe06894950ffc3fe43b8a6206888720828666ae1822a09993dd0ffc3fe5228566b0483fe0c586ad159c3fe0c58dda43085d26168e3a159919e68145d30ff831637685d21abd4564488f9646b9a05174c20a19982e61398642397a6ca10884262a0827e0a4800e3b180421ab921a112844628a85321c1a8a9159cd5229a8a822efa67615943ff29883fe17448732a394750ffec120ff8a62174ca8e3d143ff272a8664358bbe9c6822a0ff4567) (packedGroup 4 0x593435f0d481aa00d8d360e1a01e53d8a62a46831258c435300dac1234d42ff00d87b506ac0360998d3500dc1aa00d83120e189b62968a964358bbe51a81a2a4685c609394f20d494d236384e60bf93ed0d4c28e7e285c609399e627c899a67242ff17184e60a38dce67285967cf839213e41ab00d83120e189b629694cea10946900dc38626d8a5a00d81aa58ba84257641ab00d83862dd82fe09081aa53342eb0d88af1090c9b62968a9643a90564368f76434a6a24038dbe3b08ebd06ac4c20ba80360e189b62968a96436907a434a6a207492e64b899ae5df81a202d9362140ab5e9f899ba369896628382d60b485ee06a83520a8824266d88c6a0742430e189b62968a96434824266f969a09443530e190faa288d420d499b506ac9b62968a964368f7643590863a08ae608c80a645b8eee23186e23ce81a90bac0360e189b62968a96434a6a2a46a7c25df40370e189b62968a96434a6a200da91a5deaa725e7403700d978258c99860e1925a67841ab060882900dc38626d8a5a2a590d29a88b760c781aa31482ea00d82434cc9362325824100dc8ea0a492660d78c9600da8820978a224dd435f23a842e3ae42eb0e189b62968a96434a6a242385e6)) (packedGroup 2 0x3534028fbe36d8dc2138838215442ff1548db613841ab280868d00dc1aa00d8d360e1894a5be946a06ac03634d83860bf894a5e881aaaf594f50bfc3860d481aa53d8a62a4682fe0d799e506ac1aa00d8d36807831a58e435f0e1a73e0e1835e0c481a2))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,70293517),(3,98989),(8,16265550367),(11,13766482534537),(12,55399466),(13,172),(14,53815435),(16,99984),(18,50160271),(19,17209721459866),(20,2365749661203022557844),(30,8049449511442),(31,4371124198607381),(43,4620076147974136400),(45,27563704863),(47,591080988222910276058649),(49,8670640303837831),(51,16455282546319),(54,8670640303840903),(64,9293629689696774),(73,14648642061),(74,27025814149),(75,10492578945065515),(77,8177095811617433),(78,3910694570039812),(79,131132),(82,1178142210354561658458756),(90,7711499248171),(92,8388200827265167),(94,27702433451),(97,15695472822345),(99,103061517),(100,15965227896380),(101,2301059005012408346759),(103,16808985119),(104,31769119),(106,6674529153055),(108,20218437193222),(113,28507685469),(114,26771365582375),(115,16313001791653),(123,14183630430289),(129,5232347847177),(130,2338042953005917619350),(131,62773927),(137,49099411),(141,25372678991949),(143,8599512944781884),(144,6677214817817),(148,47767606),(149,9023443404102192),(156,13768769740937),(158,101978205330545870087428377194016791),(159,57750661),(164,93843),(167,33349817000),(169,20493315102218),(172,2200999225333661209),(174,9505146761122825),(176,16383610035910),(183,6556962062939796),(186,17141933888148),(187,17411173079691),(191,2864761928302420839442),(192,3908837800415748),(208,3524013168269828),(209,27296543297030),(212,1910697450168733541082118),(217,25012281440),(219,3910693220522505),(220,3663212247013032989702),(221,33339560032),(223,6882159512077),(231,52775111172),(233,33472744101),(234,7500104735242),(239,7220514526217),(242,16315023723145),(243,1163494810061402775557252),(255,14176642719256),(261,1034912775658798848521),(262,11498338459785),(268,9295899041468932),(269,33473792677),(270,17626196957844),(271,31460775572),(279,20217631886863),(285,6882838219277),(289,17074569433253),(293,1016014860316997080078),(297,17625670340791),(300,9024343482937509),(301,27432919121),(303,20148912410127),(305,17625670068920),(306,55652948),(311,108180),(314,8883537142720718),(318,30913940105),(331,20733471),(334,4402521208536601),(339,8317833299724965),(343,17130509877815),(345,1211263700332495927597730),(346,8424897435489937),(347,11565310743172),(353,4949819003396),(354,99985),(355,4261783182786073),(358,4438310239340416150),(364,39222266372),(366,65347668),(367,4617960954120140336),(371,7225601768638602),(372,7778339151391),(375,622565893696947187022376073),(376,17625666917048),(381,28105085105),(382,25813893169),(386,84613),(389,12399487934841368),(393,3419213808808468),(394,3699313055898121),(395,4006951489216804523),(399,1034821963283160926724),(400,4300273218526797),(405,3912342493732356),(406,26190860546096),(409,2290751173165733920281),(412,25819966619),(415,50162747),(420,17350647674976),(422,14321487271566),(424,4620604945293739170),(426,4185540683907758128),(427,16807680097),(428,3465179623017702951),(429,5249149586649608),(432,8177094318133820),(436,16455282282638),(438,7775919554073),(444,47277457945),(445,65920742),(447,16455280185509),(453,9020279594711609),(454,12599598068372),(459,4265292310277680),(462,16249395454157),(465,7367647746415268),(474,8917892577991317),(475,8328092872223),(482,1118066745223923665988),(484,11547631627283976),(485,1551520861901215186039304),(486,2273154701307162995844),(510,16451657373322),(513,8323788976660),(518,2162474519576435314850),(523,5984763572326273548),(525,593518257009376463203682440),(531,8213656588865703),(532,4494010405340942984),(540,4295746327935244337),(543,7778342313486),(544,3981272698084895),(545,7636464717321),(547,16455280183945),(548,32131618447),(553,10527769230595599),(555,7572182309449),(556,7572182309390),(558,31730014875),(565,8883537143517845),(566,20218437193225),(567,8354667478227141),(573,31856085641),(574,36115861007),(579,17067438846096),(581,16448967235239),(586,8598475693651980),(587,2199422119911302156337),(590,18499644968463),(591,223453429237258829380556652556822),(592,4265295674128457),(595,8328099962939),(596,8605126663757),(597,7778340724255),(598,8192407150157),(600,17419646114477),(604,16455282543241),(615,31319215753),(617,7825802248671399),(618,3419210451789832),(622,23380213668425),(623,13237930111314488),(625,47270115401),(637,16383207119502),(638,34426181819),(639,4295746327951761968),(646,9020279890672187),(650,9023585683333233),(652,82256862518486535646559430659089540),(668,33750622413),(669,1990149273418728523207224),(671,33477200549),(675,16265820219),(676,24205521631312),(680,18151615765001),(681,16241590589500),(683,1092918035609064217845897),(684,8212343525023881),(685,16041489551013),(686,17415879103675),(691,122597),(692,27971127444),(693,7572182569503),(698,62758051),(699,612880421660085834142538402),(702,3699311840070660),(706,2256100293731461709),(710,17419640345747),(712,7220515052041),(724,8777844433973413),(728,16249124653733),(729,14639439373),(732,22279225379337),(742,16386434642598),(744,10219457061),(747,7226426397190),(748,4367592539003116203),(750,8323796596272),(759,4404104849288729),(762,2291115285823001),(763,9024618753512098),(767,2032983180077932245017),(776,21319292570649),(777,8323125236762),(779,9667615241),(780,53310635),(783,30659676804),(784,6131380700723845705),(785,155018655677664683557407689732),(789,595709342751437119426204292),(790,51318939707),(795,26130206734396),(800,17135758298265),(801,10210253316),(803,4618593849096573482),(807,4866635351075853318),(809,4403832719413408364),(815,13033553433),(818,1178105532475147968399496),(819,32812922551),(824,14680489492517914),(844,4277026866274329253),(846,9023443393616392),(847,17623916841037),(849,4406374603976223),(850,14321486192143),(853,53835285),(857,38394409486),(860,7425738431041672260),(870,2309344500429030493316),(871,4404721039990815),(884,7507073510175768),(885,153668442904573770420959734998148),(887,28641948325),(888,37740625433),(898,4512024527630867098),(904,9059595232590016),(908,11407790846519817),(913,3970500135329822386),(922,57611174480),(927,33619830455),(928,9858297498448404),(935,79968711078174107896006495699274884),(940,28397548117581),(941,57604849177),(946,2374954914050348253368),(952,99940961),(953,4404721039994911),(954,34022483634),(957,17136699139225),(960,20905782436367),(961,35974289929),(964,2039432382943092238),(966,11759356200902175),(967,31854501435),(971,14595934942751),(975,13837351069831),(977,12801181794874),(979,9023997993873932),(982,32792193081),(984,17336668058143),(986,25682597543),(988,8330642996761),(990,2001219398951767044),(991,8918784719025847),(992,48318105),(1000,4566416950835331615),(1003,1215949010915330617584777),(1010,64057507),(1025,11975352795574357),(1038,1102436881185352412123286),(1042,32121899657),(1047,32797430405),(1050,17413587686564),(1058,1948551218563944980),(1064,2153214836031031946372),(1065,8668024526164615),(1067,1044226289853490307120),(1068,8597465228319),(1072,33341648985),(1075,300381368433291263687267334),(1080,4157264088042543),(1083,27418227296),(1087,7335878853892539431),(1089,1587557907759901704),(1094,14107394752570),(1109,4511953608862430379),(1110,6678158274079),(1112,16042560676517),(1116,4265433515733048),(1122,16808978964),(1132,47274312265),(1137,34013026989),(1139,7530636319),(1143,6673313575444),(1145,55648340),(1146,2255782322260176415),(1150,9857475144854533),(1155,4512023977606608043),(1158,586227236880787430946968708),(1162,31322895015),(1164,7984500742729),(1165,108321823),(1166,44899977),(1167,17336668029489),(1168,137993),(1169,2688232616580100630),(1174,7778332327449),(1175,16267657784),(1182,7638342180358),(1187,51300834875),(1188,7046783062810184),(1190,7633643508745),(1192,11564229100081),(1194,16313948112969),(1195,32138418852),(1197,4258729891365941260),(1204,31730014922),(1211,3681984076846471689),(1213,4406444808253500),(1214,17623916054605),(1221,4186778676689408521),(1223,1894259597957144077),(1225,2002345781909787654),(1226,2002451335026054150),(1227,8776605868591748),(1228,14789421599),(1229,16455825729186),(1230,17417757629130),(1232,2003297547205745161),(1237,1750498385244466196),(1238,18495206330886),(1240,108281358),(1241,9024343201637525),(1244,4293701772895871019),(1245,57767572),(1247,8738942889308217),(1253,16792699097748),(1257,16037454368400),(1259,34021169339),(1263,33081648827),(1264,13237652937797145),(1265,14041359630929),(1266,124655),(1267,64072388),(1270,4006810747158736009),(1272,20138031847945),(1273,33604335274),(1274,17073763340453),(1275,6131381671790948437),(1276,16792699099817),(1277,22995083407),(1279,62740135),(1281,4295746327955432016),(1282,17625670340807),(1286,156431),(1287,29706755211),(1288,17411173078170),(1289,2183901958841331760),(1291,17209580414122),(1292,2180469704383663479352),(1293,47270107721),(1296,7778342313503),(1298,66418197),(1299,57767445),(1313,8317831813843536),(1325,17344989553263),(1335,33484286612),(1337,4404721039994393),(1339,100450901),(1342,15902170780814),(1353,39621773828),(1355,23397530905156),(1374,14110350187659),(1380,7774039727647),(1386,8392514756633),(1387,17418830575277),(1390,8390129546748476),(1417,28507678796),(1421,100203118),(1426,4618594268265878064),(1428,66447031),(1442,43116184152),(1443,55461568031),(1445,33477995161),(1446,55461584415),(1459,19664385883670),(1476,108295711),(1479,13378666515169851),(1482,16802659866),(1485,17069850542104),(1491,11560055759390),(1513,34426185931),(1527,100261498),(1551,33743280836),(1568,17625670315673),(1572,7530630175),(1573,7591817206378556953),(1574,23376050819604),(1585,33885099717),(1592,28508216916),(1594,9024343201886839),(1614,6633704478090762800),(1620,39219120649),(1630,17339889254961),(1632,8318657665009808),(1634,8175373655558280),(1644,23380216818244),(1650,17131724417160),(1652,3418942159470105),(1659,4367838968524921506),(1660,13040121375),(1662,33468270233),(1675,4187480713144128164),(1684,1182384330036077824388740),(1690,16449637537418),(1713,13041432119),(1716,4544703510377441847),(1717,27678531168),(1735,26145243576380),(1737,20217229233679),(1739,17419377672347),(1741,26883702856),(1742,1607332695846548229107797),(1743,8604706681881),(1747,64073941),(1751,1144938034923066742102690),(1753,18151608947206),(1754,14868009003144),(1755,8606200408596),(1756,18151609473545),(1757,9857674859519495),(1759,8883537001152628),(1760,17626196965037),(1765,9330740770671108),(1771,16792293812357),(1777,55444790815),(1783,9024612714509973),(1793,12668319912596),(1804,4957073052166),(1827,12668319904389),(1829,12599600435860),(1835,8883536067401896),(1840,9023586195264049),(1852,17143959761079),(1853,13039868463),(1859,7774039731759),(1860,16386830994574),(1862,3354660562618838553),(1879,4295746193206367394),(1885,4294759441364491396),(1891,1144938178544640932005018),(1892,7755158359740555),(1898,17623912847932),(1903,32935873173),(1904,8918507553639066),(1907,14182011690560),(1908,99907103),(1914,9859947973849620),(1917,66418329),(1922,3807524265697766960),(1928,9857680237408788),(1933,2255780947870629401),(1938,7464388098546718),(1940,2291115285822998),(1981,34426181787),(2018,32798240409),(2034,2143576213353649967630),(2048,1921998196476869644842),(2068,1959036363857531794456),(2113,39222266377),(2179,2199348791139014054414),(2248,100201070),(2288,55915673),(2399,16040144767620),(2409,31316856463),(2413,1921998403729841486393),(2428,31720821393),(2431,3944367114440198),(2438,16790816371348),(2441,8599510254410288),(2445,100195387),(2452,50405401),(2464,566865534806481813436712090),(2467,3983269733634608),(2471,1178105532474597809933474),(2479,8598674235423),(2497,8602969194009),(2503,24204447889485),(2507,53835417),(2511,16265788953),(2519,12426139399893524),(2522,8602961851417),(2527,11267604186691119),(2532,17349179200204),(2535,31758879),(2539,1921997983236976035849),(2542,4620075868245515337),(2546,17418830568084),(2560,52221988367),(2566,17418830579885),(2568,2198916445158978658377),(2573,11406962991569417),(2579,16313948932745),(2584,3510866560343120845380),(2585,47277458008),(2587,8318657665536657),(2593,4493411031109430934),(2598,7473339381654148),(2611,31729223835),(2633,13378666919920187),(2642,3608235501435511320),(2706,9024613790091908),(2744,16247378778769),(2749,49903267),(2761,23667758213),(2768,7049665921184817),(2788,84210273),(2789,28368792755),(2827,38400704014),(2832,17413864512145),(2833,4273395440662123056),(2840,65631907),(2841,16315023723140),(2843,17413587686033),(2847,67238613),(2849,6132227945704501333)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (packedGroup 6 0x2f18dc942cccfaaac4ea711e931d082c33a08242eb17b82e9382c99a2944d371718d3536dead23824aef17091012abcc722bb4a070e48aad1b2c00e6cb432fabd8db502fc9c228185a242c86ca0cb80bd2f7cb763a94a079d58a062f7431b126831945aca2650b515f003956900be56200b9d75452c35611a51470978246015513f091825e162512f31e88592afe62299984d6136801a2af841d3ecc0aa3ec88d9082cb7a082488b13991211c6c4e61c6462b37386291fec88a1fe509f3c88e9f0888f053a1ce8633e8d069484e879428cee9434dcb1759a2d011c04600f81d5051c762051463f1dd80762c4880e18f4d838a487827fc469fab4869d0b1c2c607d831d331c1ea0c7482b20a9625323c9ce6744a9f39693e527fd2422a8492f347aa522a7487325d891a3a143ff27f8872340892d0e1e61e66c431b1038c3a11843170e183160ff9602ad1831a3df80b605a461751390f90c5d6ba58097124348316164e53a05a43ff58097420ff96ba0b6972a05a43ff0ff8387094960296490d2ad196da05a876e0e143ff580831a17284e60a497420c58a6a248ab46493816a0c78ed202d89b64cca53a5c18c9643490d64d88bbe06693ee59d83feb0c860a89c836a12396f2323843b37385ca10e84e618c8e7e3318d8110ec4e6164a6ca1088c010e1d73e25286150c6d73e06881690c5c16a0c5831a13297250c6ca7a0c696960c4833eaf595c90cfdcea06898750c6d742252abd65cf43170149726516831a065ec7e2528ed5014c3160148ed6065833e0e1419777d80523b589f22a1850a0e1824e36285f2395853e427836a10eab9637181962804dc73718dca177cb7624f8ea910ecd8a09389f22a1828e6da9cf21778a420be4053014816a77d843a3a79be27298a5ea4698713a7c1a23a7443b09384393bdc6763bd4053a45824e9ed85f2014512736a89ca45c4037af28035395ce5600d5123725803510bc42e00d42ef0bb803510ec43a00d4bb32ec8035370cdc200d45cf173803528cca3200d511fa6c80351d1c74600d4d9b36680352bbcaee00d4db736d8035444dc8e00d51036ce803542ee61a00d4d83360803534dcd3600d4ccb332803542dd3f200d4cc73318035427dbae00d483720d8035426e9d200d5093ac9803541cec4200d506fb05803541ad2ae00d504397c803540ce81a00d4c633188035406d1c600d50139f280353ffec6e00d4fe34b380353d4eafe00d4edf7798035338e5be00d493f24f803531acc6a00d4c673198035114c45200d435b0d68035113c44e00d44471118035112c44a00d4427109803510ac42a00d43570d5803511ac46a00d4c7731d803531ccc7200d436b0da8035115c45600d44bb12e8035108c42200d4963258803531ecc7a00d456715980350acce4e0ac40bf38e80be56a458f701803505aeb727098f525cc98661639bd6393814e0b68f863e5902a46ba732737894a7318ede738a6be1938ce26cf816a1864edf3d497321639bd6619814e3e591ae316858e6f598663d497320538f9646ba7327378d8a2529cc63e18bbe00d85ca65a857eb059c7208a989a56fac6e726458f3d49732619826e00d9c26163ac127318fe20948ffe7378ed616b8edd3ffc42e3df4fe30b985421688fe1163cf525cc986670994125059ce238e8ffe09485a267f989256a847a1639cde25280be7314fff56f8ffe1399ce238e8ed23d4973200d9376b04822a731918a2709cde4d98d4242d8c3a97c99693ffc03613982f672599693f8d1ce134867aa0c4fdf4138f7677a4f530c495bd3b7e74e3508a866e093764919c993b0d06a00d4e9f0c4948d3a1cbd632d8e29395c24e362a61938bc4e614c4def7349be2ac19871375e3f2379a481072e6460724c270b68c25082cc2a21d40430108209159c0421594bb30108bb1370c0426d74a330108a31366c0423664c570108c552bbc0422bb46a301086a10f3c0420f34db70109d8d360c0423754d370108e9d332c04267b4cc70109a5120dc04220d4cb7010a7392fbc0422fb4c8b010a89d318c0429a7481b0108819317c0423324c53010a681300c0424514be70108e852f5c04276b4bd30108bd52ddc0423954b53010a6d12c0c0423604af301098892b9c0424864a03010a5f9266c04295d497b010a585259c042962493f010a54521dc0422c04057010805520ad85a0089cc91edc7622f9462b27c8e290f1c78218a41ef0f1884d042c1ee04287b623095951edc10a5634743a308035116c45a00d46d7396ac611afe29a8a88e928a945e727385ab9b8968a56a42ff0bfac2d162c0420cea945158c9ce09b85a237882b5154c27616a893d08dc23664e40431628041140ce4e5f744c338e9d9d119c7768114463118803510bcd8a56b438717c824e3628535003c00e00d438311980350d7cd8e2d4853d0d4e75e94e43270c9832e15442ff029822e018900e24182760dc8efe3d4900a0d4847a0bf85610d4cfbe029900e06e835242e85621d08381) (packedGroup 6 0x151421704b800e05f8e662d5898e25d8b620e5852a38a8eda0ea821604f43970e5812d084c12e003891289c8a3a2628a1e25d8d3208443ab24689123689b7d085ce6e7de417f05f812e244852a0854397244821505fc12e05f82a7244a272290851e9c5417f04b817e2448512085e272290a71505fc91204ba2722908a3e05f849a2588216212844e00c864a0a983960ea9ee27b29eaa7b786063429be50eac21605f849a0a983960038356263897638a937e09385350e5c44e00c891204ba2720cc891a3328c6aa9f93362f48b8615142a7244812e89c821611383322468cca2128a3e258800e05f809a290891e262898e264897616583962e180561f4957a076923e55b42170a9891204ba27228f8962003812e26389762d88e2a08542a7244812e89c8a3e258800e05f8a3a2638a1e25d8b62a1b8e2a3b6813e1a1956d05fc12e05f891289c8a4228f89620a99e7e79b9e92113803219286060d5990d0a9c91289c8a3e2588a42262898e25d8d321119f167ae8b6200c864a38a8ca61819be9085ceda7bf417f0d5800e2878c3a04b891289c8a3a05f8213a1b84cd05fc00e28f8a1e3aa812e26389767a88b623b2412f26184de14a83560ea817e04b82127a1a626652882274e4213085817e04b835600384de14a898608491b664442130858762137851e14a817e04b82121a19f0a0499189085c762137851e0d5817e04b8212003876264a86867c2812675442137b58126752417f0ea84de144852a14787620cc8a3e24689022878e663aa893e1138b5a00c832a05f9eca79d9ed67bc9eaa75286c62c98d2e181815e01d865e40d902e400a5ea45490f29888abe13886fa3578c0e302841208482162498dae285846e9e6417f28f84de144852a2878eaa0cc891a24f8356147817e2638992165800e0a98bc237942a7003898e25d8e2a379417f28f84de14a8a1e3aa844e0cc891a24f809226289762e18fd904bc3aa04b80321139e92137851e7b99f161a1852a7dd898e26485121ac85960d5800e24493fe7dc9d960ea812e00c844e7a484de1479ee67c5868614486b226389921658356003852a25d8e2a9699db612098b504bc98e26484de14785121ac859615083aa0da835614a8092261833210382a605f9eca7bc9ee67aa8d2e1818df213693363249eea3f4812d0a9de9a79f9e6e7a48d2e18184da74e8c920578fd21078bf631f417f1378512103898e264851e1ac85960d5852a02487620cc898a25d87ba7c58fda103898e26485962908a3a24793362e1a66205f8c560a947bb2638542003833224489761a187ba7b09eba3018e2a7654c07263899216593362e19ebe9988c0640747bb1a186062af910d1acc6b21ee80311acc3aa0d5800e1378512147844e7c59e927b99eba1a190b21ac9e3142cc98a25d910a63087cd37cc98a25d87ce1f08df247647bb0cc89861378092147852a14483560ea87ba103898a25d910a3f6501f4079d990a9df0a7549d067c79da601d815e0a99d0a4394fdb1f387c237c91e11eec00e26389761ee8e2a2218de7093937d221c98e25d8e2a28f8a42103864a2449eca7bc9eaa18198fe6438d5264247bb1038462003933615187ba2219d4a79d9ed67bc9eaa7859eea05786c62c98d2e30190fe3f682a5221c8864718de642c9d29471ca3e290840e1929e6e782860663650b328f8a42103864a1a18de67849e2a78b86062039b91379c68611b98b5221de7e7549f1e42c9f0d151cde61519d527879d062219f1d379dd4a7859cfe7ba88870579299151c00e1518a3e290840e192860663c868678298d9151de6e73e9e127af868622143ab0da835600384de144852a14787620cc8a4228f898e2648a1e111845200c864a3aa8de647185960ea9f167b99eba78c860615198d9471c98a25d8b86757a64e13381fe1f143ab4719f0a0ea9d51471c98e264859647191f239b920a0ea9d424809d29482deb678a920318185466c851f37d683aa75f51c775283aa7b54de7137852a28f8a1e1148eaa2908512111864a00c835614789861d891f237991c547cc98a25d87c21f381fa13791e30d591db032aa31379c98e25d8e2a47691e20ea9d7e7509d4a75b918a1818de66fa51e32638992165897638a9f5a7b59eb678a9f5639b85463799b89476c98e25d8e2a7c29f267b29f1275488223799945471c4de1479ee61449eba78c85462638992165852a26289761f38e2a32983d663b51bf1a198f146dd18a2089f5a39b9f09462dd5239b9d7d37cca4228e891e04481e205f80550eac15e0ea498726188ee0cc8a4228e891a262898e2648a1e25d800e2188c7a332a7160d5824e147852a144918a1f38e2a1068df1462c98e2648b862f08df31658eda4df9efd261ca3a28788551cbd3c652e455b25f8986039455309d86961cb9046413905240390ca3dda6f21568df2a198b0e15451871a59046414a6a29bca9a69a55173273a75e1bc516f16898a9440ca5e9c74dcb1a0831d21ccfca21c4bc7)) (q (packedGroup 6 0x7c59f1a0378ab606240df2198cda84b86fe80d805e035a1de02980de88d8092920888e285a46623c80fe1d887261538846ab848f305588f1285c05e05587826dc88f33c88222060488f035a1de1bfa03684b83c62d5a4661e09b723c89062a0d8459219c866062c18a8b5486792386fe80da12e0f180d687788668c3856b1838c063f5418b1bfa03684b83c6035a1de1118c6e8c340e302c84924ca40df0f181f20f1888e0eb886615aa4828c3a12e01b80d687781567c6a03607fa47622987869239b727608f2203780e20889062062a8361ff8a56919488f8b5a12e01b80d687781560f184468c3a80244a46ff07c83c51bec1f280d456b2cf9f167c6884d116c1fe91d43c711680d6877a3620f1a48e1bea03615aa12e055805e060a65e3c0456b15a83c628f83ba11a46fb15a83b611a456b035a1de8d883c6923848215a8a3e633456b15a845b116a2d515adf167c68ab611a445b035a1de02ca3620f1a48eabc8fb63ef82223ca8f561168cfa91d81f680da476035a1de8d883c6923848284b81560179b7206e876221aa63a23c445b035a1de0f1a48e2dba86a8d843c77c59f1a0f1a2d61168ab611683c68b580d6877a482412a036029a12e0808462a0988ea2398d2a91987824279b65116c3c68b593fe11643c715aa12e07da03601780d6877846a0f1909e43987620d586fd15ac3c62de86fa035820211a846222383e62cf8c2a206856911ec4aa8d843c792083c680da362035a1de117a6463f9847a07da47634284a90f1e362035a1de1178fbe3ca8fb6088847a84b846a01781566dc83c61d8a46698e8d2927fc52a92440d707a80d5214c0aa11f8f79035e49691da12e03581da21681e6118846a8d8885233e8a169238fc6920485391da466203a0361de9f167c69c461f28ab600189fe8b540d7076a03684b805e079846211aa3621be809a2f48762214a48e3eca2d6035858a2d5809a30f824628048532f481e611881da30a800e99c88523b54bd3079846a1538bd2336a48d2f4c1e6118846a34a87fe153a12e076a03691da3622f4aac28b54bd333e805e0d14a5734aa2722f48a550d1c47eaa884aa00283463fb47271d887821c9a46533ad05a4794ce75fa9bba9cf96a5329c28a03182c9324da7e6a69af259b9a6e5399ae5320e04e208a06131be8023cc8f05315c7627e94c3712e8409229c8a61834c0f303a51a9458cee8ec4c0f730a3ba3398d028ef4c0b7e0a9952bdc5ca2d484ee14c46ab8d686aa8d94adb2b68af631f86f9301cf423c14bd3260a8b92e4d3be21d4b6393a8d029394467119a042928878292b4467119a03e1e1a4a5119c77a1194abf35e8d9621d4a3f8d8a48233da48d287c2e62594a1733f8d0a8d8459b1669c2d272c42a21d499363c961e64aa7065d6498f4ad880e50ca415261c9ce4d5462b176862925dc97633f8cf28ab49778a68ce68a749275cd970a06895f11a0cbda3b54063018806a82840f701780f500dd23e24980360c4967d00dc92648f9afe65e97ca0689b061a080366a2814e07490d2252a53a6bc403708a82e602d835641085ee16382ea00daa2aafb86220cb468324997ca6bf91de1a086863b4813d249c49e61d849e05a81a273a894a735a53a6f190d1190ce3a3128641247ce868eea3be33aa3a5146c67a1468ac1246c4564558469240c00a70c48872ca8b2e93847bb03880dea2183991bec3320ce84591acc5ee41b46731ac91e625286711acd56226d8a5a1ac951aa1094791acc31e5588a5a1be86b254e46fb09382a619cc67255a46b3558a91a51e467355881a251e45bb594893d166c1a260845972a18ea9157c5562b0455319c82f9151c2669c54397003831d085cdca0858a62151a91a0678396554855e545454751ca8f2af589b616e94910e5c24e9c6868206785460e59521151e6aa0eaec1247943973998ed20e5825215795c90e5cee22988e3a31291022338e76434915a350a6a254c9a0217c98e9085c21609382a625291e694e90d62ef85da3b88396338812a1828d42a49947654f972a31082ce9c595410e5c21609382a638e894a479a53a434a6a23ae8c960a399ca27c85da373835e0a4868214299fa3b8839613b83aa166446f29080c626643ab29880ca26680560be85562878a222e4887610a941e30d819a30e936231b864e51d43970938ef60a9c9f2373828e67299fa139871a32083b602280ca34d4217af58ee22988e3a524a91a5549f8a02d8d425678e7631295c9084cd8a3f28bed073d1f647081ce1b18212481894a4798a5a26da53aa10a91a43591d24758bbe54b9f89084d1c206891f5073d1ba47291c247d925a47f417f16b89ca154412f0eb84cd00cc0320a9812d00cc17e399812e026891289c8332263899225d83560038216073803208487b20e5852a1448e2a0ea88861658de50eaca4224780ca015957a0af856d084c35604b82160738032244a2720cc891a332884a0848a4226289761f493362e1a71626389921448596) (packedGroup 6 0x193971e12786590ebd82e6cd83ae5bb43b329185950ebc14e3e591ae98d816a32b9ab5097db365bb957e097816a0a69c420089c762529c62a638a660eb9b4a6ad968e42a8aee64c43af0a6a98e02f85a2459944a71e43a791fa13a203a46d097c0b605a83a671d800e02d82e60c496ee2a082fa4ee83ae16785a26d29932373894a139825e429a89a6ad91460b88172336849e76481ae33181fe86f43af02d95926ad43a7068831200896ee71085ae2a083a66ec82e60be9ab608a8fde9b343a716b98a271e8ffe64c439f4a4957d0e2c31251f43470038eda04f42e371498260d182e26ea43470e296e69cf8cbe7169b460d19c5e0e6c00e3e843470e296e69cf9c5a2529c4e1bc90d62ef8a622738cbe6d185ca13993ee0d5992d0b8c2e20d1438b0c495750d1cffa70f42e360981a271680b66eaab062529c4d0afc28227385a243d42bb127a8d10a1c2e6b0a427300398b2635864e62d42235cb98620539bd1084d4a2639975262b82520c4925a58541fb17b821107bcb763a841ab0038669064e41290988224ad418f562957ea3c951d05fe74e0b99dc105cdad605a41371fbabcd04bcdae05f410b1f994f9041c2e255e41031689d0d03de8ce9c540e37938651037c18e3ed40d7a0e96cd02cc00e19c4003003800100bc216525400300b800203580b203794aa52e94ae52f9102437913a4a88d15037c0d6925831e3b48e563b540b3035831e00ba49622a84b61cb810a1a0813500bc0d61ff802e02c8a8284b80063cea5e23c984ae89f831e0cc87620a6810680d82be022811a28040b3000a48e925a48200b80d62a0868252f94ba98fa532479a53a437913a34388aa230a80652c402f00ba36202c87fe035a12e0018f3a3cca5e212ba27e04b84468b5a30ea008aa687740b3000a48e00ba3621ffa4822de916289fa12e012c072321402f92580d61268a823b5846a0e99981000c02e03780d67c59f1a02ca03602280028b583b6106ab7a99889ee2818399000c0de02ca036035800211183d68c3848a527400384b804a91da36233e847e12a8fee3fa8fba08881b20008f0d02ce12e012a476037805e02ca2d6038a36233e8fb20d187621de87fe34aa465038c0de11181fa8c340b300b804a0378c9603580b28d883ae9988b9605c40b300b80d612681a900be12e012a4760378c96035a1de055886e02ca2d600ba036029927a8c384468d88cfa12084aa50682b900bc33202283b600b404b012a36203580f6040a2d606a80e1040c04a8d881928fc800e03580f652a81ee040a03684b805e11f80aa21485a297f41ef012a36200380d603d92a252a40f7003810280d804a8d880de32581ee28f83ba8b588da02a8fbe3caa12e035a65203d41ef012a36203780d607b83ba8b5847e54241ef012a362064810280d80d610181aa87784828d8a12e01784aa9978f3506ad3f61184193040a036012a3620378c9606483e20ec8a3e8b5847e236a6463f98479064c0d652e80d600394aa16781aa5194103012846206481028b54193037808a012a36232580d67c59f1a0ed80ca106ab7a2ac89ee1d887a69208a3e9198b1239c90c63fd8f02877858a0a193d9040e12e0408fb6088923a877815607b4103abc923a87740e38778482527404b0378446037a30e03883d20f583da0eba3f280da4828b5819202a848aab68fbe3f08f2a431804a09ca4662c487822ed810237589fe88d4273037809a2d590661c98102099a235012c0de03883d680d83ae8b587fe84ba452012836e87741ef07b80dd07ed29a057a12d07bc18200180761ffaaaa91940e307e8271037c0e28d88aa603740e31268469037e1de89fa12e11a838203780e207ba03607e80d64e9a2d6abc8e9e3ed41ef11a80e203583f20e240e3038a466920a27e07ba036029878270c41ef11a80d607b83c20e2c1fa133427303584cd07be27e920a12e01ca2d6549aaf1038e48211a80d603881ee80d87a60fa827107ec6ba92541ef84b8b2289f40e389fa4822c5a12e01c846a8fc80e280d80a607ea2360e280fe1d881ee76fa4910e2e27e84b80720e78f2107ec0720a893e20e241ef01c81568418faa3d0a63a17d418b1d89dbd038e27e035808e1e9ab7e195a2d5037c33a877a12e0558c96035a47621b80de80d818a92095ba18fa46602380e28b583c200bc02e52c418b037a036877a12e91d815626780e28b540df877a47621ba12e0558c96037a482062a12e91d80d6919885a4bb880e958958d062e4762cea1de7c59f1a03881ee8b540df2c58b5e33c878610540d71bfa036035a1de84b818a92083c607fa4761e180a6037a27e01c8af9062c3c6035a1de84b80de89f80720628b062cea46607ea036116877a2039b966dc41fb035a1de84b81560f181fa267a4768b5854e038a48d153cace062c3c612e83c61be80d68779f1a7c583c607ba2d684b8156062a48e0388459062c0de89fa12e035a1de99b87629259b7298f8f229248f9e84140b302c84924c940df))) (q (q (packedGroup 6 0xcb8d9a069890a39d8b5a0168c45045c24e04594b90c9c02e0d980b20858ed50c6cca63cf88fe12d9e8a7c386867b742ff11aabfe11542a7522802e54a80b23b585a643b92b29cb954908fc5a2270978e94e82be3ad917215882d6434901607483260bf414b1728fca3389cf205286de95f89322f0822a37084ee14d414b60f885a0d3885639f8cca3008a3aa65402f02c8ed60858ed600b894a479839609382a602c948a552864e0528d42774a925052c28e672850a17689f2373862a620905ea9f90ba08f8fae052402f02c8ed60ea839628c802e52290ee093911a681919e99d864e2ee8c260c68e7900bc3aa02c81a200b4d4f38f8d4e2c24edb23c813d3b5d4963b58f620ea4ed75448ed655595cea9c91aa9bc894a479a53a5714ed73b59536573894a4799ad25714ed70a9839533ad8aa675474b1d2818d28ccd420e5960e4798d523d894951c6d4ba529ab0651945c722a88ca0f643ab0ea95520e59492570915e085ab0633a95d10eac39609395c245782e608983aa0a385c61c684e6444836a08595d25948a310eac2e63b594925709532a1089b60ea4ed75708a5a29791e6151959d04ac24e04a82f909ed1ea09e4c9305ca0a6638498f8a59d4e85541932638191003c00e32449930038991166c00e1664ed300391bd154c00e154451b00385193b3c00e4df42c700382c5065c00e0654cc70038cc53b2c00e3df4e9f0039dcd3a1c00e68d45fb00385f9388c00e388450b003850939bc00e4b14df3003991d379c00e4e74dd700393a1372c00e49f4da30039391365c00e6024d7b0039c01356c00e6ff4d370039c0d34cc00e6a54ce70039915321c00e6034c6f0039c09313c00e5b44c2b0039c15301c00e7074bfb0039c112f4c00e70d4bb70039c2d2e5c00e7084b770039c392dbc00e6484b5f00397592c7c00e6464b0300399292bec00e5b24ab300396dd2a9c00e5b84a5700396d528fc00e5874a170039ba5281c00e63c49ff00396a1267c00e6e749830038ecd23cc00e3b448db0038ed519dc00e19d488f0039aa921bc00e69d48670039a91214c00e62d48470039a991dcc00e6a7472f0039aa11c9c00e69746ff003965d1bec00e60746bb00398151a0c00e606467b00397d119cc00e604466b00397e5196c00e5eb4657003982118fc00e57a45ff00385fd17dc00e19e45e70039c2916ac00e706457f0039ba1153c00e4e344ff003864a19184fe19e44cf26085264ef44cb27a932d130c91200c8f5d12ac57e063447b0d585c214f445b1f2818d04ac24e3e08f3e266812a0a19111106cb023a843f31f983dba20818d035c0d63c643d70d584090f4e32e181a3d90ebc00e6a9437f2e9837d0e7c462115839b2d28c7d0e2d16e675431f312800109ec2da1938e423b9a7069c081d2409827a99a425f230928e9a999d5063c3ae252825e0f4818e60c9c6694e90d26f19ab9063c3ae25283f20f4849e0c783f2097818e6ac8242698431f0fc83d212783ae252825e0c7818e17284e60e680366ac98ba0f58d423b7431f0f483f2ad0825e0e2839e0f6818e0a6a7060c743db0fc975e60e90422988ee21939b1d0e7c3d20fc839e127818e0a68e660c797b10e7c3ae60cab062529c650e2c00e994818d0b8c64e04f418f0fc838a0f6818e0c4825e54f82da67c972a22a839e12d958a0b887e60f143db0f483f2a5283150e2c38a57b43d300383ae0f683d2106825e0e68ed2139894a11696626b09ab20f58d4262e93664e5439b0e697b1106c3f20f4841a0f6845a0f49661116c18e0fc441b09789ce16a9a610f4c3da0fc83d2106818e0c5441b0f483da0fc818e0978cae0eb894a5ba933257b43d309783ae25283f20f689ce179841a0949c66296a53a43583d264d441b27383ae252925a60a97d6296a53a4358bbe2bb975d0f6c3ae25283f20f6825e106831211682166efab0671b445b0c491e6014825eac1933232b9a790f6c3da106d7ea60c83ae252982a5ecaa7246aa6f294e825d0f6c41a6ed96a60f6825d106c3f29af825e0c7c00e0ebab0667ca91a0c78a5e10688c20b8894a71b9072071441b7209c664069c45105caf621d43db4969a790ebc4160fc83da0eb96f5105c3f210583da60d4417105800e0fc829a09783da339a706ac19c860659c69105c3f2105831209783da5bd983671f925a6af441700383f2063831d101cc4e35686ad0fcc00e556800e601800e6a3825e0c496c64969bf50fac4c205343c731e9339063c25e77d83ea26d83c60c4818d0f1c25e0fa83c60f6a53a434a6a20a99c7e9559abd0f1ddf609783ea94e90d29a881d20f683c672182a66d443ebb0484c90f6c3da0c4825e068947d0f6c25e06895ee097a73e16b983274097b10f5c6f2435a6762ef90d29a88e3a29889ce43e838639d822e08c86c62c78aee3e4963636e8db22fe975e1bc90d25ca93620b598ba4b281a61dc42a709382a50f4cbbe2bb43c79dd988e60e43af0c49585097c00e6fc83ae6ec825e60b43c3) (packedGroup 6 0x2bd45bf16fa369176cc7a176413726d89f1018ca8204d405f01780611d8cb16221471f1d8871d1cac7621ca47231d887211e7c7622fc418f1f4818d1d4c7c2063474f1f1818d1c4c712063472f238818d1c3c7a2063470b1e9818d1c0c70206347071c2818d1a0c8ee063463723a818d185c7aa0634123048818d04cc13206345e32f2818d16ac70e06345931c1818d15fcbc206344071e7818d0d9c7be063433f2f3818d0c9c7b206343171eb818d044c112063411b046818d0b8c9de06342d31d4818d0abc74e063425327a818d069e796391416b45c99f69da405305a81a601482d2273a866434a6a20949a0661c4253094805205a82d2273a86643481d2069819e0539cd2b049be1094c05205a82d2273a8664358bbe2488a6206982ae0678deea3c82522bb99750abc05206982ae05a42d30c483150abebd661c405306980520cf8169069c05223c816a06982ae0b882d25fe42e30149876252985e94e90d29a8a77609490d62ef89b62988aee5dc42d301482e261d42af05a83120c582ae32f82510abc3120c5894a05a80520ab82d2735a7066f342d305a83120c589ce172a53a4358bbe296805223c894a0ab90d2074814e6f982d24fb8eb6359918e7688dce0d98d423898ce227a8b920c9436700b8a5a39d8c3a41099050b4e53a43481d2053835664142af172816a0c48316273802e252805223c80b613981c69a490d62ef82ae4fb900617284e60b4853636382924dd916a0bbc60a10e42d314a93650abc94a65784ba42d836622241a705a80522f48a6225285aa1a08de6375802e0c4831609ba692a4690d2436857e074a6a23dd80b61cb8d7a14b840658da76aad78d6634d8c963308cba0b482d636c819a069ac3242f8efe47e818d014c5920bb816a01483160ab80b632f88da3b28251164c2ae014831609b8a860bb802e05a89ce3789da22368cbe094819636285926f38a5a9ae82ce0be822a0aa80ea2e69905164cc8e3cb88aa1f289610bbc16a0ab82ee2a18ea201483169d38e5218d8c7a31c81a2ae9822a477859e3f281961598dee1788bee32242ef05a81960ab81a22a18d423628dee1859cd10abc2ee1a080520c58196617816a09082520ab839710b8ec90abc0520c58196617868205aa53a434a6a25fe82ae98d42ef61c83960a481966178a864a785925fe82e6139827e0bb805600b8fe25dc45939cc91aa9bc85910e5c19661786820148316094824205a42af434a6a25fe8c5a32590d29a897fa0aba73261c42af0e5816a27390da3dd90d29a88d8a393a56a0ab822a11e97710e5d29e0a685ae61c97723628ade16e90420e54b9b172835630d84ba0cd83f92b7cae22b78bd60e48b9a73c4c27309a06d0c9e1420c9a2892f6c98aad947bb2f6818d0e8c7ba0e84c8b650995ea28818d0c4c31200b42970a58a01080c20200b43cb13d83ca00b81f211a43cb0f2a52ea134c471448a311f2ce8a29c477b80087761e19ffd1c6c7ca063877a311871a8024c471dd8786801477b1f2818e8e5a00e1dea385309e5021e0a4d9300e51681f878293a4bbb23488be65341178519fa285587ca0454b9317d84e619d4b770dd976206899452dbc16a31b8cb21dc4b6b5ce864e5ad49ef27b818d166c59a2dd4ab31be91162ac48a72d48cb62e444178bca1ae8d2a34e229a3450cdcb860cd845611a8c1e2cc84152c7cb822de88a129ac5ca38b403326280329b94a330b98649119c46611649f3296a231278d7761939755243c68637c8b1e28f82a2829490b3a288f123fc8f22368d864eb48f77f6a1fe1e0a21121fe3be887a1728bb80de6c947cf4518a011dacc7a23c471b8e087828e546c327880da2bc462b83fa0164d6800504ec05e0018f3a3c98aa28ae813a8bb461f142809a2d584c20cc93ea32d8b520368e261478a0117cd77657591722d745db29e88ba1da82f9169c7ce06341eb07a802d163ca8638244f734aa52e89c41e7079802d12dc46a2d082fd0eac1aa3b3a40d0d9cd8e14a82fd0c9de3e2c18b2a2cb872a93c431b322802d0b7ce9e93142a72c78b6e37c887e339428f85ca21e78fa2b5089cb6aa75421737e8981073dff61e0a2bd050c7ca1b0818d04ae46a203a131045c7820634043236a74d00bc39600b9df601040b39c583560b7404301080b20ea802e395839502cc0b23d1a73246aa6f202c802e94e91e6416839502cc396552a732467902a393804200b905a093948a43b91e60b6a75a02c8356448861e3b04043010871a4794043010890e416802d010c04225291e602c811651da93a55241179d69ac652240b351c9516ac19529010c11637380b200b8a8614285ca5948fca0e5828e27c862a093835e0109b6a14f901204a8ce23aa814223d8319045cd8a00b405b31e846900bc0b23b5821600b839654a8ed69dd91aa81a91a2467a67636f8e3a0a983aa47b948a0c982e6073824e25285f208991e629aac2e9d582d20b5a71a565811615594ba16390ba0ba85f654184d213d8d42)) (q (packedGroup 6 0x29685ca0a4850a5d5829a03a81f607689aa08a835e15584de39f80c610a8d4273c8ce20518a02015857e272941d10ad9b248c86de0488a02015941e10a88760bac57e0ba414b0078306067823e0d4821205aa53a4358bbe29689c21588a82252850a052456305a866e5d5401f05a9756007856219bc7b219ad8fa014866725598b1158c01e07f81ea158819e094830608f8352084816a94e90d62ef85ca5d5826e4b092ba63da8a21b88c4210d85d6a02a0063b4a029175c0ee0a8a10e8738f0605583723ce401f175856206782520c1823e0d4821205aa53a4358bbe172801e63da8a21b88c4210d801614fc2a2904401f175856206782520c1823e0d48212281816a94e90da3dd90d62ef8a5a27085ca5d592c24aeac8614f8d4208a801e3a081361e0806a1b7885a176ec4601445d7067825205a857b2348051158c19e094830608f8352084816a94e90d62ef8a5a27085ca5d580ea07d89aa08a853e63d88c6158453fb218ad23508a7e14f4563067816a0c1975609b823e28180eaa0281f207d894a63d808e1b8a5b691743530d4866a0c18cbe05a44d7288866d067c16a135819e05a43371d483ca063419f0678306158a73e60085ae273ab924498276497868e3508b0e19786ca40d9f06b078efa08a97f20cd813694e97ee1b890d29a88e728c845630c197fe6a1837b4968051067c052158816a0678379158c3065ff866605a44d728581a219a44ab1f98681023c08e1c844138d28cfa908426b09a914ea82871202743070c483050deebd65ff4307014816a0c196ae57989565964307579816a13596c227f819e5af894a5ac89b610496aa0c18c960de82350c1c9fe10496aa05a84d65b0819e5af894a5ac84aa44090d62ef90d207483525a085ca10496aa0c1819a14c8c420d5961914cc74a18d88a112ac16a27f819e5af894a5ac84125aa910243590860d4968231288ce2978a0e28488262c2a05235084aa58644d710496aa05a88ce135874a14c96b2a3a90d257986364d88d4a48d44d71358533579826610496aa807a79e5af44d7579816a10496aa50d90d642190d22338a5e5aca052a28838608a8d427c182ce9f38c3a2098a0a9ad441313596c210495e5135c4d605a88d2a8090d29a8a55659644d714c84d5052c14a350ac8514cc72e1f98a8205a88561cb874a4668c961c085325ac44d72a096ae135857a15896b20b8894515ed6ae32a88be05a8ad657944d75ab84d65ac856332a816a14cd33257944d71b796ae1c08dd21cd88be2748789104c16a1048c7a05a8a86176a8065ac94425ab441322a87b200b96ae32a8ad50e2cce20a4853e0da839a00e8ae50dec49e596423f25298fd01ac05294e90d207480ea1a1849a0d4849e08fa7e2359a60a06682d608088aa01a423f0e2823e5d5406b0a880a6829806a3bf8eee3ef8fd64028f3a0de84121358f36837a1028488f6a830447b014886e19a831227f925a05a43d712e83d50c6c7b20c682010e2c66a5f383530c483520e2894a05a800ea4e96b10d4c35205a438b05a876e32f96bd0d4c00e579433743e813635086de40c42bf26d835109dca8636a94261a58d42411a6a29bb8e362368ea105ac2be64082766f697f62678f722018d4208a847a05a9b190bac2ae1d4427726782766c6816a0afc3125ad42b707d834d09dd37a09085d626781322529bca12e835611a84562f19a8230787a22d48c6221d8cca14c8b466f0805215e86e2127a36d090c4ba08fc35666283363d442231d288a105ac0520039d1904bc3560ba82fd003c12e399800d04bc05204b89ce168827605a82220af91de9d0a6ce08a80362a182fa0b3978e69f422316897f294e90ea415a6ce5ea416b014812e168827629e8cbe600816a5fb85da22a802e2618bfe08aa01e5ff416b2738276a8388ce436898608aa01e5ff8dae26c82e2625400f04b800e1f29801003c05204b85a21bc90ea415a6ce150829a4c697aa08f816a29e800d04bc9ce01485a209d812e15891060ad849e3dd8f1643691766758d0a8fb82425f1412f088805203a85a22a1812e9ca82be323822a126849e22a88ce0be8202292911e0f1835662f412f2a189ce16882421f4838a1a588aa233904e3dd9e2208a82fa29283c604b98451f4c242273849a127974e5f1835601687d2a8397b5090c9ce168894a461849e09097bd1f4d0d2436900e4328c2285f93c1088d4e608887cb00d82bd088c052539803653985a20a6838a1a588aa23488c22339046414985661281d29bc87e62a0885694e870208847c7094874a06347c306392ea1d347bf0d58c4209487ba38a46831d2889900bc68200b463718d802d048c12200b413304c802d044c11200b47b3239802d07fc1fe00b41f307c802d078c1e200b41f707d802d047c11e00b44bb12e802d043c10e00b41c3070802d06fc1be00b41db076802d077c1de00b40b39c680b100cca3a00c446f28d846d1ebc9e22d747ab7f284591e9cb6a29544ff39784fd1e8cafe) (packedGroup 6 0x156c70615daad200b8a822178a7222e8a3a1fb8db62e28b7a2e387ce04480c615681e6187c09a11a45f30268c320e04583026802e16f911e16045bf00b81e6160c4aa336457700b87422ba81e612a456f025866d152c6068f345472a08c6a1ce44efb04801d132c8f280788d9130c13208044372d184350c7c64e0c744b323ca28911bcc1274444432af85950eac5f25db438b0e2863602681fe115846a00b82160ea8e963a28b4605e84361428aba4554437244a9ae13743ff588994e1b6976d0f4e6a298d43ab0e2802e02682160ea81ea1c3870a19d82910eaca866f793750e2c1fe026874611a84562d18c1e061871e00a809629e937611042938a2a14287ca4be2c8a0490a2c09a11a93762d18c55096c63219d421707f846a2d182fd06ac66a1aa8d0a33ea48504eca2a014411b7da9ea633e9f85036c1aa192409b036813a89c8b560268186046813a89c80da0968b56026833230f828a280411b0cc811a266a3c1036c13a10d813a89c8b5602681860b884f60d5850a13083321b78c3e6d382663778d42145937628081120a48b760dd83aa08080da08583890eaca5e22a8a9a014834643587ae421a6769e7a86265f438b264867690387169164293111898214f413b1518c7a23c854621284520cc809a0d583122d58c3e113838a0ea82020148c6a04e801e142813e0ff8292147850617f8a0205a927616f85760348d0a15283d10ffcb560268c3e0cc84ca32d84b215f861d0a4c5460cc809a0d583122d58c3e113838a0ea813e1c0884a31e845204e801e11b84ee0a485bd0eac56e04481061f342930cc805200783aa17e8292230831a0ff849e26444ef0d5813a0c48546114838a0148c7a2d5809a30f87fe0cc851228080a2044834609c862a127899217e446f2d5809a30f83321b7a3a649da43291f890e1448ece92e80160be85820c5846d0e2c5462128c7a31a844e114831204e801e0d5809a2d5872a099894a260872e14185160ea84ee19d83891cbc05249d85be23485f9151cb560268c3e04e835614284c21cb84621d4802e014872a151901a2528a4e260879e4838c0d1d4c46204e8c324b4472f04e844607f8a7222ea71614a85122588676192c8f205a454b02684c21e6453f19d816914ddd36080442732d89810b2cc469c6413b10981390a2c09a2d5853e0a2988609685220b2413b04e850a0268b561308c3e9c682e61cb8a52144883a1928446080442704e850a0268b56130833230f82e60c48062331854a1f38356142809a2d584c20cc80d2070854e111842614d90a2206472f142809a2d584c20cc8c3eb0480621ca871304487cd04ec71200b8a72114844e2d5833225e82ae1c08e5e3968a461ff86de23c872e2f98b860c9889604e8d56158413b8efa08204ea1711cbce5a23c871200b8a72114844e01483322938a260268a2a1cba71a091831a336472f0cc8112076957a1f34713293809a2d585461ca46cb2ae801d1adccfa014468f3f1846108fe2fa8d6a336287823d05ae45a286816919bc2661ca466b1aaa47233da479175ceea2364563638813605c42b733d8051037c2b60148982158a3a68b9a16294380de06c456323488be6138c6e72e88065c5453f27b89e61ca4537336819d11ecb861ed442b81e8cfe81d43ff34c864e6b843c70ab818d0d8c602447435f0d584550d4cb7a1ed43070f18a4642642b712e879d090c60234840c70b480c6063423f181801d067c3fe014416b18e801d052c46a2cc87b502cc74a18d874d01accaa535401f007819e14285ee01a8a8636281fa12e8356115846a3078c723a28872246406b067894a007814a08f8a8201a811e043816a12e874211a87ce31d80b105ac10e0478a820cc83621f380b31ca82b501ac01e08f819e11e801e17b894a05a814a0d4830612e83d609083562e793464d29b165f380b211a8052296822a30e862626a806aa96423f06785ee252816a0c1814a27583520718a964358bbe08f82420d59b163109b1108fc1f203a816a0c1814a275819e25281c62a590d62ef85ee0d5835e310823e5fc435f07c80ea067894a05a81c60c197ee08fc6b604b414b06787ba04c85ee0f5401f05298f6067816a0c1975608f801e014835e362990e7688b090d7c19e05a823e5d5801e43e822a05298f648c805210a835d007c14a63d801e0c1819e08f92be0d48212281816a94e90da3dd8a5a27097564b092ba3509cf22e7866614d822a0bd8e8226aa8a201a833e15f805224b8c4a643965217745370678352084816a05298f60078d4273c866625285ca33892ea2e7830608fa53a4368f7641e97564b092ba0d781ea014853610ac63610a4537a2886e217587950d7c19e0d482121728536134816a05298f60079cf2199894a0d78ce24ba823e0c18562a2886e214f4667233805114fc53e80645630678352084835e172801e338814a05a894a5d587c21d2866910ac66663e435f05298f60078306067823e4af83520848dce05aa53a4358bbe)))) (q (q (q (packedGroup 6 0x7405b139801d00fc60219d402f7efa1b21e0a1b900ac60a027402700981fe00a8062016402b00980b607a81f600f802a23c829100ac02607f80b607d803e00a84023a1840900ac67600981fe02d846a11580d220f838a2a081f600f80521ec802e18c88f21a7a7ba00a8e9e0869ea1034c0261ec8cd902dc0b6009838a07f81f600f80521ec802e33688f29ee8e9e034a39280587828ec40d30d5821902dc02607f87b20078cda23c8eda19d80de8df864e00d4063009838a40c8c7a14a80f5011cb5e37ca70628f403f009838a00b8a8200f903231e8d8a35f80f6a31879e07d81fe149852a20d85cd00fc0b60d580b601180621188a82009838a2188c3203d822a0c48b3e0cc80521ec802e1e782460bb803d018c02607a81f60c480b62cf83322a087b200b87fe1138c6a04180620be809214780d20d582a611e851218e83ce17d40d30d58b3e014847a0d48676042a1d6809a4568b3836e848406300980b611381ea07d80462cf83322a0802e2908a3629382e60bc8ab60d587b62b88b82424806203982960a180d902dc02607f8026115846a307843e08a87b275a8c3a0e281f607a88f204f80d205080d60998b9e00980521ec802e6b594b63a798e29a39b6e127864e00785ee02d97c5035c0260e287b2115846a75a814204f8b3230e87422e7802e22a83fa2e1aa4e33284c603541438ad828e2cba4ed035c0526b58e9e32498e29a386861baa2768479e3e87440d300981f623c813e07a87b2115846a75a8b3200b87fe052847a2d6887e05080d67f6a01612480d1050e2ca868848203440d7035a1c211f80d1035c7fe124836e83f80d309c821a214404707f802500ac62e455402700980522a0802a01180d2a0180d612e81422ee80ad050ca82034885e2168a7201184d6062896223c40d72a080d221784d621680960118b3a19b40d3011802a009805212687fe30e8c760348b9e07989f612e844a1ed8b869a3876a05ca172887a3328bb88fa00140d331e8046009805203580d221087e6050831212e810a03480261128a4612e84d608a83121f98c7a011805228c84e600f40d331d804600a8026014849a2a088560c481e627d84ba026844a15b8c7a1ffa71a007820622f88d25c58c6e61380d22fa4207042a4728c2a27a0dfa129042c01e042864e2648c6e1ae88821dc410b0078b0203491b243481d21eb814e58a40d707c8025011c02601185922168b32031c1f211640472a08046217810a031830610b88d9031c04622e8a722a0885e216870200984d608a810a75881e61b787ea1fb8a2e28e802a0fc914603180d6111856285ca21e8ad8b6694840c7260842609488a615f80c5042c5f2216404700987fe31e8046114810a23c867692a8ba212c410b0098a820118856292844a60f854d011ca82009802a0fc8c7a1c080460b981e607c82fa1b787fe23c822a158a172887820682040d70b9854d011c0260c4801e1c08c7a00a83f2014804608a80d60428aa61958bb62fe88c2323410b1b7849a12e809a3b680d2659a53a0e190ea35090563d68695035c0260c4801e1c08c7a30e849a39080d604292f625789b627395fa7948c4d042c02a00783f219380df01488f219d82dd035c02a0fc83120078c7a3b6864e1e986ba2db83e9011c7021b78c7a12e8eda0078052011864e03481366bc9cb22559861034c01e1939971011c01e0118df204d86729c18c4d011cbb604d8b9500ac026336802a079810900aca8233687e6215809a41a402700a8a8221587e6336802500fc2120ea828202d98ca035994d00ecb7a0f987b500ac02600a8c12026845610f802600a8c760bc80960c5ac1e1ca402b1878859009c0d200e8052009891e00a834e31d866e0114027034803a014891e009809a11382c9009c74200e85ce45180d2115804600e822a04e83060c487421ff802600f80a20b4810e080831aab083fa17b80dd0b4c0d211580461d080522478c7604e879e1ed875e466803e009843a17d8bba92e42a732d8b7e2f8403b2a082fa00e8ad20b9809a17341d7104855a10540d3034912e23c41a709482e9046e4de8e38d0a93540d3026805a23c404715d80520fc87422a0891e0468b32151853e113843e08a82f206986de1c1870221083261858202011858a44785620348c0a31441a715d80522478b32151853e10f82f204683f21d08a821ff88560d38a3a30c82d2069820206681d6b0782a6028862a086c05217e80b65d341a704481221018366015821e08681a6a65903a17d42d314f8a822158c320d38576014891e151843e11383f21d0813213085e2075aac233282d20fe84ce1d3453f115809a2b482cb60f82ca144853d15dc19e1da8139108c42200740631d08a8201887cd156cd0a90a4413104a43512ac75a07088990c5c02e2a085760c58ad2215834e60f82f228e8db62de845a02187110c5c55a304802e0c586123368cd212a81da0f143170c582e616043170c5802e9c585be02684560808cda070913d) (packedGroup 6 0x5bc07624e8f35030c2b68a49ff2864a0ba01d858500bc44e11280a200ba25e0e2a25a0309fe61e0863605e81ea0e2a25a7f9a26e0d0a26a82a9dd6776a1823c18f3a97a8e32888816e0bdaa2d05bc90a89b40c3112802e11380a207da25d00bc02e11280a283b80c207d9f99030c44a00b80a283b838a83a878270c80a607aa08900bc44e307844a0288b9e030802e8d6871a8028b4665486c23e98e663bc8406197402f05b844a0e2815600b81ea86c402f055800a2e7844a030838a07881ea00b41e31129c3207a9fbd030c44e11280c20d0a36a113844a03084b63998c1e23480a205b815205582ae0c88fa63bc837e197416f2c59d4d030cb1678f80a21128c1e23482ae2c580c207da1b5030c072113844a0ce81e205ba3a216c9d4e3e6801a99980c10d0ce9212d40c3030807a88a8086015821e8cd8d2e0d884e10abe382078a1b1028c60a0ab80a21128c1e1138342234a0ea8968b1678f81da86c4343028844e307844a18285f222a8b9e1c6883e2d186c208081de83ea266804828f0ef800a2eb41df1ca828eab486c9028c60a0ab8602028861e8e240a312e844607786020d0a0b607c9faa2eb80a202a9d8283443430d0842a2c59e3d10ac34207c84461809fee1e18c2d0d0c4461808342079a18d0d0cb161809d4e0028bae07981f27f341df17c860222a8b9e85a88ba2c59e3e753a21600281de2eb84290abcb9e1b788aa1dd845a07c82ae180860a2c4877611da0f50abc7762c4860a17c844a11da0fa182844e1128b121dd834222a8b9e0ab88e10d0e0fe89b80720d048e330788df2b386c10abc2ae0cd825223642af0ab874a96a48d30f286a72d186c1139c6a675341ef139833e15f81ed10dcb4663187520f640539a38051075c1d6014411b046805102bc0ae014402700984350c7c31e01443ff0ff8051007c02600742170098215233c91e0144187009818521ec02621e41ab06a805104bc02604b406b01a80511c8c0261c8408f009808d1c7c0261c748cb501805110ac42a0144337009833513dc02613d43cb00983c912dc02612d48c73538051174c5d201445c71718051230c0262dd42ff00982fd0e7c0260e740330098031097c25e0144103040805109ec27a01448bf0098f2d0aec2ba01443c30f080510e6c0260e648bb25d805122dcb6201448a70098925224c0262b646431908051222c026a92482b0098829221d102014488324b805121fc02675c486f2c2805108dc23601446930098691071c026071486742b80510ddc0260dd486300997351b6c6da014485f3ac8051216de3601448575a38051214ec22014484b5d3805120bc82e014484352d805120fc026237483b254805120dc02698c481b4a380511ffc026ae047fb9df80511fbc0269e447eb250805105ec02605e47e700987f91f4cca201447cb0099cad1f0d69a01447b3009ac651ebe6ce01447a7009aa290c3c30e01447a30098ddd041c026041479b009abed1e5c026afe478b8d480511dbcf12014476ba9680511d8d71e014475fa0580511d4c026aa0474f9c380511d1c026a6b473ba9c80511cbe556014472b00988911c5ca7601447139b0805102ec02602e470f32680511c2ccae014470732a80511c0cd0201446eb33b80511b5cc4a01446c30098c7d1aac0265c0469f0099c9d1a5c026728467700997d919bc026589466b0098d95192c0266114647009984118ec0266d546330098d5918bcd06014462b22d8051188c8ca014460b3428051180ccfe01445f333c8051178cd0e01445cf344805116fcd1601445932ea8051162cba60144583009993d15dc0262be4567009970d158c02657c455f32c8051156cd1a014449f1278051153cd1e01445470099a6514fc02662f45370099665146c0266b24507009886513fc02661244fb00997b5139e93e35b857e159427f2a1827d093c24e05044cf0099acd130c0264aa44b30278189104c4121ae44830708af10d3c51e141834d11fc76278f447b070914510fc422911443b59c852e5c544130098412356442f2448a8a06f86c1109c22a0aa80ea080441758281a25d1441300885e5102e2ea8b8882283544070d88201100ca862f740470118b010fec3fa0c4867e17fa40d0fec3123b343f302683f21698356265898a26943f302684fa07d81a50a2ce163b1401f0a2801d0fac60214d400f180800d0f9ca6a00743cf28c801d0e5c8fe007438718087ad010c042007437f180abf10dbc4fe007417f05f801d0d9c602246434f157801d0ccc51a007432f2b0801d0c9d0b6007431b2a7801d0c5c6d600743070e5801d0bbcbb200742eb18089150b9c60245542df0cb801d0b4d42200742cb4ef801d0a9d3ae007428f1809d350a1ccce007427318b801d091c602a90421b7a0801d081c9fa007418b153801d052d3760074143980801d042c60230c4107b03801d03dddba00740e79d3801d037c96600740db1808cdd035ce6200740d3396801d02dc646007409f0b9801d018c622)) (q (packedGroup 6 0x30859e1eb80da411405b1c28235011ce6603289821b5841219980ce03883ae3998046167805a21140e3104866629b80feada8a91016ca6e1998a9243690ca2318d5226fa49e36b80e28f881a2016867903fc6d63998982032841219980ce301a8ea43480db9a8872d033ce66027850a01189124f38a7a1e88216041a509032ce660118a6e032841219980da0338c065838ab1033ce6603280da10486660118a6e0338672445831231340db1048e420368d5221b40db29b85e619983122ac40cf29b859e6d38a7a09982e218884122a4871643640cb16783c2030c8f20308e42193831e1d89182464a6a241580ca19fa459032c8f216785ca17087ca9228eba0ad8689030c0c203285ca6be80225f040cb03080ca59c85ea63240cb0309a725f084ee02f9ae5030c6d6199831213b80ca030831223c859e17d8cea92e834e930849a33182c60bf8b320a440cb17285c2430ab9a434a6a268198d1030d5de5958d4659e85ee58440970258721021c096021845902ac2f20bd8835028c11a0ada4cd020c6360f640470118b3602080a20fb879e9ffa7662f8829e0b8891229e8b7e2e088d6142826a26b83120a585fd028c52212d404714884b612e80820c4834614884b612680a20dd88c201183861998c8e3678415028c082260852212d852615584d607981fe14383ce13b869a21f84ea0dd88c219980ad020cd8e3648d76143852217285ee3818e0e38480a212d808217d8169020c87e07981fe0a4867e0bb83c61c7803a4be8081028c52207c84b5020c57a160407b2d086c1019cb3230487522de8a861a8841aa93404b118846a02682564be804a22da15293a8b3e1baa4ee033897275aa1fe34e886a18d81563c180a60d48f320ee8f4a3278409012c46a0269daa4be82561188742012a16e1c086ea1b5a16685c8b3e2de820a1009d6a18d86e20d4aa4e0f884f213186862e5404b11a809a34f92fa0958076208914a07a81f68868d3a3c180a63ce8fba3c9804a30080fd012df7e2cf804a213a2e9012c1b22a88352948403b3098459002c1f207d8009006cb9e001813a1158c121478522ae98399002e3a6858800a11a88ce942809a1c0a4da94081262cf8039002c00a076a209002e162002ab368a9400b858a3a6026844e936a32a77e84723d08ff21284007028802e0ad80c22c5800678f800a858a1720e2a1520c88f9a991845e4ffa0d5002c006030802e028800a006838a012401b028844a113802e03080060d0800a2c59e3e8578f0a3e6a6461178019012c44a113834201284220308b1600b800678f8c1e1f9aad24ff80660c88f9a991845e74a82728314067853a0ca12f8f09012c0c22c5802e0019e3e0ad80a201e806684ca12a84e838a84983223e6a646117804901ec0c22c5800678f844e11284b63a38e9a0d09d867628365019c0c22c5802e0019e3e1138b9e01e859e1a1a9860d280663998fa63d3879a40885b6150824501ec07a0308b1600b800678f80a23c2800a0198f9a847a646117a0d685085720ba407b0308b160019e3e85d8067001802e0308b160289e3e0d28f9a991845e002804b036aad2042820e23c817674a8e8a3a58a51006d3fe833400b2c5834a3ea8f2a78f82b6856838a852808207d84327eb400700181f6001838a00b80c22c582b62e781ea006800a23d804a1e099528238fa67538ef205480da8768066197404b001800a11281ea0e28b9e23d844e0d085920308b167e49fc67f584ae3e9804a99086e235a806739988f1002c02e0ad80c2001838a07a801a2c58636a0980667e49fc27ee84ae01c9d4e3e981520028ef2089849e0368651019cb1665480663ea8f2a13980fe02aa085006cb9e7f4a1fa883a09624083bd001c02e0308b160ad8c1e11280a22e78006080807a12b80723ea8f2a00684e61169d1605ea065006c02e0ad844a0808c1e0288b9e006a82203281de23740cb4c59d15006c02e03082b6112820201e84ae3e98f662c59d4e006807230780a22e7883e2d184c21c786c20258922077823a890407b30780a22e79d66856817a0454007030844e307844a028833a23480ca043813204781da1648b1630ea092882a1f612b9d4e0d08fa63ea81520068162881a6423d0805601e800685e908a0878d6234ba1c5032cc1e23480c22c5844e1128c3a02881da0c4a0928829db287d84ae75383423e68fa63ea8152002801a058815a881a6469908f4201e800685e881e021816e16481461d9877e42280ca3588d6a8668e3e3498e66a0a9f4e0a083a905bc33a0449145030cc1e03088d200b82b611380a2078a29e82ca28e4ffa2560ab816e86242af07680c109ccace09c8e961b041e307d80c300b82b611380c2078838a36081ea4ff887a21a82ae1e09fb67e58ea67f842af894a0ae3a9a185078c0c200b82b61138c1e11280a27fa820277ba29e1e081de1a9a28d030c02e0ad844e307844a0288b9e030820277ba29e116817b07786a5030c02e113838a18d81ea33680c1) (packedGroup 6 0x2f800a19986ba0538f9646b80d5002c0be02386ba273aa12434a6a2002873a196400b02f808e1ae89cea8490d29a8806e002863632187062568ebd002c00a050808e1ae8dca01b8096094806a32180ae076811210f914501ac0be273aa124368f76434908e297870622c806a066873225a84260cd849a2e7886502bc252050809e2a187c602c857e0cf81ee37f8e021d185de0e5842e0db844a080409702f800a034809e02386ba273aa1243690ca2a188da01086fa0868d420628daa0018de9023c00a2a1806e025841236880ae248a01e9bd8d86023809a0e285aa37180ca31b852e1dc40cb1f1842e15f906a08840af02f809601b8c2a2418a6602b86da0ac814e31b87da3e586360f691ae14040af02f809630a89c2299806e104825209b800a050822a1dc852e2158c6e3db90aa0aa893203a86de02c409702fa79e002806e2978cbe0dea91a050822a189859e06583161c988460eb917e0948d420a9828645e857e24f400b02b809602b88f200280ca01b8656036810102bc0be01b80ca09488f20028bb61b580fe31b863602c8436942409723c800a032806e0de888e03680fe34c406f01b80ae025894a032c0be0048599025c0be01b89d602b809603380f603984123508a5ea8487ea43480ca1be40cf01b80ae025803e92e838a9bd80cd025c06e02b88da025a6f63618262026838a13081860e085962b28b3a1f5825a23240af19c8c2a1748845025c4ca05086723238c29023c0be03a800a0f288da9bd867230a8a5e26aa91a038406f02f89221b8809607d81da002808e87d88f2917a1460558e6602b806e40f40970258eda04f80ae236822a0509f0639382ce03c8d8a9f340f302f823208a86e229989222418c3a31c8e9203c871e24a86ce1f8a02a06080ee0a88f3a0dca3ea17b8e6d025c0be1b8829a0258cc60e2887a07f886a04188f287fa05a012a1528e480a60558f061e98f323d281ba1c2847293b87d68c9410702f80ae08a9f060418c3a9f38d4248c8d8a104410702f8e6602b866240b8f4a0a6822a7c182ce0508e4e08c809621e886a0e28cc61b88a6624180f21f8903e8239f9e20b80a606e908221581b503cc0be41d8d71025c0be1b88922025a04e936a14603c88f22368e6602b822a0a88556904903e3868e06057a4ce16580061de40af02f86e2626a0a642a86ba2158771025c09a1c780962b28b3a2d18b4e155838216587d623c80ad040cc8603fc0be38e8a6e1b582521f786422178b9e42091822098e761b78d4250285a5036c0be094863602c84361d740d71ce8771033c41202f829a297894e2ac40bf03380be035864502fc0d602f83121aa40bf03580be0538e4e3e591ae1c4851902fc0be035809e1a59f0608a88061a7851a040830618e40d703580be03680fe0de84cd03fc0da03589ce02f837a9cf9da23788eb646aab5e3ae8db21c1819619b81c622fa53a9ae814243482d608a936204d90fa6dd90cd036c0fe036866e04290fa35081c602f84fe1928a8e01040ff03580be13f80da19b80fe19da53a434a6a20418305042c0be13f80da19ba53a434a6a208a8142041c73a13e40ff00382be038c22a05040db02f819613f40d702f80d619b83120658565035c92203688be03540db02f80da13f824e15840db94e90d20c480fd02fc0be03684ee19b84fa19194ee1cb40bf04180da39980be038853e0de858102fc0ce04180da13b866e02f863a0de8545041c3121aa88a6252866e94e90d203fc85614d40db03f80ce0c4810619186f243a9056036410715880ff0c480ce03f8106376827a16040ff03f810722980ce9c1abb61a740ff0b680ce1938e4203fa7e214e8f860d5902a126861a103845503fc0ce376827a1aa40db1fe84f9035c31215840cf033831215d40cf18c866a0de8505011defa0118a86b1f80ce84780da89d80d690783ca22287fe0e2a022338814a90c8d4219988120a388020c4882a37d88620ac9869035e11e20380d690c40db8fd844e05fa306181a3c61458512ae940d72cb9e3e07aa1d1033ec7e7bd827e22284f1011c012011869213c86660e2a431011c012011a2761a4a11e199a4320e281ea907a1d2013cb2e78f40470da835611487521f28789004ce661b58982011801203380da7c09efe8fda43e19387a6013809e84784ee732879633887b2907a22e20386e20bd80aa90ca62e2cc81fe18d8cd61e2404f399804600480ce03689821b5a43e8fd864e0dd9efe7c0835603f87ee2cc80d6306809e02a804e44c40ff399804600480da260837690e859204c83d5036c0da0338012399986a0c4886221685a26de996e038c4ba0d584b60c940db033801216b80220c495fd033c01210440cb21583ad016c1fe9424013032805a22190d642190d29a8866629b86d620e972a4d89a0248d86ae28382d636e8d261c3882620c86c601d8b260608f3a3cc90f23d2801206e40cb0168886030c856434405baf597c6adb86fa127831258189ce01640473998046))) (q (q (packedGroup 6 0x12a87da13593ce08a908a5da408702f803a18880261158006855a4fe8a58b2a0379e3e880407331c8b4a019406302f8c12188802600e87421d48a8601c85d621d8756018889901cc2021d0808601c8455021c00669aa4ad01cc08a1448a0100ec03a18480261a3803b009803a014c742014824a0989d7606f8481014ca7a04087422a2855613582fa05284aa225899a25faa0a0d9403b004800a0148026040807200e87422a2871e021855613584aa22781da00da8fa16340870028052127800208a80be5f0a8a25ef405302f8026188803a000a3a683b88da02f86228e98b9e3858e02014a96e15b94dd014c0be188871e8e086e220880526164073009803a1d087b602483521d581be0708896018d146135403b2cc8b3e11a402702f801218880021268026325803a2e784ba0d48b3215691429bc943661b8062a4f403b12e801202f80025dd802600e8c962a281e65db889a50d898a43483d21b2403b00480be32586221ca803a5dd83b213581f202e852a1ea81165218c82055898e78fa7ad00ec0be126862230e85be450a6f250d976d009c0be188800207988a2227875a1f687f60098c3a12e84d608a908a4988af25da4027079889e1fc88a21d5800212e801202f8a46135822a5dd92625db8442a289769000c002009803a2cc84ba01c81e60244073009803a000861201c403b000802600e808623c80632de86f6018408700e802600081e62278a222918e2101cc1e6088406316584ba98f403b02f8026000803a18881e614c868213586124be8b3a18580ba6d3874500ec0be000a16200ea4da4be8452112a2a68ca8b2e0579d4d00ec03a0098b3a00081e61a084d6099874500ec0262ce800207984ba024402702f8002009806218881f2079a06e00ea20a858a502055809a0efa2a5018c01202f806211686de1d2818e0b887c600980029e781e61a084d608a808622286927368666829402700980621f188d9018c1f2000402700088da23c81f2079802600f830617d402702f862292ba13e119a1ea16284f678fa285000c0020098062019c0be004800a188846a1158c1e00187ee00da395018c00211a8456001802601c806203780be11a8c72188845600182020f280928a5a15611fa201018c0be000846a115800600980720198e8a2a1862230e8742037820203a811e0438a0203c8c96178913645081d241f879299a806103cca8a040a5ba22889a2015821e1d58aad037c1c23c7913e050406702f862211a874294097a603980660d8889d01cc0be002862211a8c3a1d08d420d084b61afa47e8e9a162940a4ba1a18072019a4329438e0e48a879e8b983f60c0a06d009c74200982021a081120488a22036c7f61f340d711a874223c85d624f81a62364027000801611a8456307874207681be0708362116809e1fb91467c1401711a845630787422a28026234843608081be07080da2bc87fd000c09a004800a02f80021d08a8a137855613584aa00580821a081da02c845a0948b3e121835a16380360a28752095401702fa79e00084d612a855613787422a286220d580de050858e0228016080819aa4a8f8e074913a434888617ea38283b878203540df02f801218880de1b8997e7839965037c01200280368e040932c787b5000c00a02f80920bc851e037862e1ad80021a1819203d880e8fe80f290640f784280f2846400302f82f2000812a03ca44a203a121037c0be02486220bc874203da0ea8db8816037a38903dc0be02486220bc8742202880e83da0e6037c0f217182221fd8479024c0be00280928e983a61a1851e90c4093033844e2d282f60bc80921d08a8a03d80fe23c8e8a0408a521fd847a2289d761d5821e00f80dd040c98a0b040ff23c844e0c6a44e8c5851215240f72a282f20bd80ce03d80f2913800a1a1851e8ff40f32d2875211380f103dc44e2d29e8a20da37203cc03e14482d1033c08e00280be03386861478191033c0ce000408f023a0ed036ca86155836605040d7208854d018c4221f340130048e663b6405b070abbd004ce6623c800a0168e6600486c2305864e1e9879a0bb84b1016c0be00280d6150864e1b5804a85b81fe07981f24bea21a81f809a3c1a4c28ac83823ce9e3e01890022aa84da8f7401302f80d600486d62b380da948800a02f8012036864e0168b3e2cd83e5016c0be01286d694585f201640db2cc8b4212940d702f800a19386d639985f693087a61e6809e0b7a1422c18b322d2a4be8a28006753815e8c740cf02fa12a208a45d032c88602f40c7122849286940af02f81ae1db409707f80c5023c0beac2a39901bc4ba0d580be18a846a1158c3a00185e1002c31202f800a1bf8a5622190d2215863d01ad13616f400b02f800a22a8622199862a1048da21ae8c6e094826e1d2806a1dc870a2159136460806e23c8bb61b58a6e38e8e7658d8d4246aa06a0c2819a08886822b393ca1fc8cb621d857e387406f0948a860cd80d22e787ba07b8e2217e8c3a173406b) (packedGroup 6 0x3290d29a8a636325825e2a1808632381fe07d8742009a8fa280838e3d440275d981fe1d081f6135805a00a8999008c01603290d29a880860028c8e007873a5ef401f0658011002c0120028306236400b004830600480160818c3a0398d42050822a02780d2006801e002802227388820018189008dafa61a870a2158069002c01600480ba2768009007c05600781126be90fab079aed007d7c25f1801602e9125006c8aa0218092000984e0089cb9005c0160c4801a581801e57d809257f80d62a490de44e95de157806e575401f00088aa00583120069606577885246a8e6a57f401b00480160c48dda57f808600695f6000838a9bd95faa3a90d29a895de1c2873a1f48eba0278db236e8e4a7c1822a021a8ea4358bbe26d80d600583124859212829893603c8ac69908095006c312005813a57740170c4801a00580ca43487c259a800218d80122a18016021801a67c814a08a8026044967a00780f69bd966d009c01a00580ca43481fe00087c259a401b00580c203240170c480122189672005801a5c580020e2803e9bd9722000838a015863603a962212ea36d006c0160b69672024810625a896e04a4017005800210e401700488620e2a6f65c8809e7c1822a59c843a215863642a8101004c01607f801607d88f200480160e2801a0358032012964a1764017005803a000801600c80520488115006c03a005c01a30e8016015803202280260e2809a0e0840e00b873615781ae12540270068c3a00988f204740270068c3a009401b005805602b801a009802f00c808a000808e12e8081009c1fe056401b005805602b80320068a8a000838a009813607f8312331807a115839e2d28c122f680aa783806603aa1b28bd848e8e34027015803202280d627190de44e85be1da801602b801a325805600b80020e28a8a1e9803207f831233181f6115839e5928bda0318b4a11b898207380aa25f812e0e8401b00c85d201c401700c808a00980d627190de44e80620068c3a00d8015006c002015838a0c4801a12e8cc6018807a0d74063006805f12e914900cc03202f815207f81e607c88f2858a20a30ba06d00cc0120c4815a30e80be05480322e7854e44d9142074a6f2032802601c806209b96ce00e4033056807e0e281ea07d807a115839e30480322d2815e01d9d3e822a0ea7e6a0da02a81661b1805e029832a058a09a3f3a5ea3c98eee2dc822e03e407701f81ea07d815a0e2807a0e78c12057845601da1c286f9fbe86989824d082520fca19501dc15a01f838a07a81f601e839e304815601d8f32988816223ca301058cbf63ab860e107a2c64dc82428de40770558f060608076801415f8bfa1ba83ca00e15aa3ad01ecc1e113802e1fb807a86ea0f211fa26101fc15a02f81528e9898201f8c1e00b87ee8e5407f3769e8e7a287a622484560268b4a8e080aa08fa22a145807e8e8408f11a809a023415b23c8049054c086024807102fc636000404701180bd012c04a02f400b09d8009051c7be02f400f003800900dc2ba0024013002801200d413b73d80bd04dc0121a4412b43880bd049c82e02f41230048841047d2fa02f411b26e80bd045c8ae02f41139e780bd01fc01201f410b7888009041c30e02f402300880bd040d89a02f40ff1d380bd03de8a202f40f31bb80bd03ac6e202f40df1f880bd036ca6602f40d729780bd033c68600240bb16b800902cc5a200240a320980bd025c012357409318a80bd022c62202f408719980bd020c01265540730049cbd019c01273340630049739015c49e00240530049ae100ec0126bf4027004986d006c0125dd40170049855000c012000801a00584ba5dd401b00e8016006874a00983360b881e61a084d602e87fe0ec402700581e6009403b00581e6005801a025802700584ba00686d214c4017004801a000803a0148016009405300e874200680022a18016014813204481220768a021a0822a1fd8af2015821e03597a6350976e43e9769014c03a11a84561d0820206f81c23c79146050403b1d0801a00e8a8613d8052080845a02c81be0708b3e09491461358a02020835a99640532a1801a022811207680da1a0403b004801a000809a009c02604c9775009c0be004800a006800261b866611680b20a280368e9401b02f80120028622009803a006819e118846a02680521c683ea033814200d40530098002006846a02280622a18051018c0be1888026006846a026874203384d612a8a01014c0120d59775006c0be00e8002188802601c801a01880521c7809202880660d08085028c0be188844e028a39e83ba3828be86e61b8815e5da81820ed8f32072a2c1028c00a02f81aa188868602886e2076976a0f781d5024c00a02f8622000871a1279e4a028401b002a3a691fa5021a1801a90c4063002802600080721d4803a1d08a8a3a28e92021809a01881be070872a2c68056022835a2128719018c0be009800218880721d48e92021844e0268c3a080a446018810e)) (q (packedGroup 4 0x8e342386a375005d1ce5f0400f005801203289ce4368f76008800e0388109008c00a0008212006c5ee006401f005800a000859e02c8212006c01212e87422a1850a36281fa0d586b2017845631c8c663a28dc621ca5ba451810e31782e60b2400b006800200285f6004800200780d20108332050401f23680020fe84ba8df400b0c4800a0e288da00081ea04f80ce01185fe0048a8623680020118356007855219f8526010401f850a1f28a2804e92a400b236800217da4b9000c0160c48012002802a0538f8e44e802200083fe12e805e0d5874230e85ba1158bc6001817200685e1000c012005800a00a814e3e28f7641e8f862ef908640a82da09b800202f88aa27581fe07d8742007802603680ea040811a47e822a35085561658c3a04980a228286ce037ac260608f3a0dc80ee1cf878d009c022009995900ac0225db800a008929600b984e20691a642580fe00a402f008929600081f6009402b04c802700484ba594805e3d4839224f4023005802203290d62ef90d29a880860028c8e27380d6097a732393919695a8da6009822a03d917e26180be350859e61481465d94027005800a03290d29a8873a097808632397ba000838a00580127c1800a) (packedGroup 1 0x280020038006006976e9d68211001c012003801e0028002034809e050833217d82a6039832e02d8006134844a00880560059a71))))) (packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s10742 : Store4 := (N (N (N (N (L 4650039322884967428 127705 66123800 4650039322884967428) (L 78996 31871310509 57408 78996) (L 32797444244 34426189036 32797444244 32797444244) (L 53843595 213919 53843595 53843595)) (N (L 18632199 111313 86080 18632199) (L 45435525 12955629021876272 33341632596 45435525) (L 65368759 220441 65368759 65368759) (L 16383207118022 83502 16383207118022 16383207118022)) (N (L 10615537167 8530729332999330 66148476 10615537167) (L 8175441434724488 31780407 8175441434724488 8175441434724488) (L 97978 211265 97978 97978) (L 124627 65111672 124627 124627)) (N (L 14433815 8671741968485542 28501911606 14433815) (L 15183667759 9024343214502072 15183667759 15183667759) (L 8036632797480068 214359 8036632797480068 8036632797480068) (L 111303 28505319470 111303 111303))) (N (N (L 99975 63051 47737886 99975) (L 38394407950 16317982808236 52486216 38394407950) (L 25684176535 100201590 25684176535 25684176535) (L 16245767640260 211867 16245767640260 16245767640260)) (N (L 70153 54885 86128 70153) (L 24606232199 8813030826419378 26862435352 24606232199) (L 95803 217375 95803 95803) (L 16383071587470 51213370 16383071587470 16383071587470)) (N (L 27686409350 61196997 52465710 27686409350) (L 25144153739 65400503 25144153739 25144153739) (L 42966743088 220481 42966743088 42966743088) (L 6128138514200037396 51204120 6128138514200037396 6128138514200037396)) (N (L 9857674860046344 33481412297 48791610 9857674860046344) (L 91699 63035 91699 91699) (L 54366919 202089 54366919 54366919) (L 126663 86040 126663 126663))) (N (N (L 6836920372497540 108235 55617566 6836920372497540) (L 84643 15195741743 53534796 84643) (L 8668436978558102 67500280 8668436978558102 8668436978558102) (L 106063 219519 106063 106063)) (N (L 71179 124645 47798326 71179) (L 23800925861 66450165 13768878748702 23800925861) (L 33738815147 207143 33738815147 33738815147) (L 23100636305480 99904 23100636305480 23100636305480)) (N (L 11415071251 118375 57390 11415071251) (L 31856089771 127609 31856089771 31856089771) (L 101059 221519 101059 101059) (L 14872050501780 33337176088 14872050501780 14872050501780)) (N (L 8140299 29152811 28502960186 8140299) (L 48064147 65922747 48064147 48064147) (L 5912387943877872708 203659 5912387943877872708 5912387943877872708) (L 31765077 48788504 31765077 31765077))) (N (N (L 51718789 33609585818 88232 51718789) (L 45437605 62770382 54059086 45437605) (L 16257413687 200969 16257413687 16257413687) (L 28105873039 83486 28105873039 28105873039)) (N (L 53288587 118467 54089806 53288587) (L 31319216805 66448085 6274522567693348 31319216805) (L 17205419660442 214327 17205419660442 17205419660442) (L 54893257 83568 54893257 54893257)) (N (L 109205 64869095 47743030 109205) (L 31720821924 9024343486091448 31720821924 31720821924) (L 11428729413 212309 11428729413 11428729413) (L 36375 28505319454 36375 36375)) (N (L 95899 62248619 52465728 95899) (L 24742807700 13378667733375068 24742807700 24742807700) (L 104011 215971 104011 104011) (L 31765017 54041624 31765017 31765017)))) (N (N (N (L 69253 65385161 86046 69253) (L 19657937923086 31869737645 65073216 19657937923086) (L 93751 34022746348 93751 93751) (L 61710027 215421 61710027 61710027)) (N (L 37556871 131801 52514888 37556871) (L 60119717 12955629021863984 33878505556 60119717) (L 33468804777 210207 33468804777 33468804777) (L 14321487285390 99886 14321487285390 14321487285390)) (N (L 37557382 27576869 47737902 37557382) (L 87595 60983 87595 87595) (L 97974 213313 97974 97974) (L 108179 66143868 108179 108179)) (N (L 48049811 119401 47767606 48049811) (L 40831574574 128635 40831574574 40831574574) (L 101959 212315 101959 101959) (L 126681 28505333844 126681 126681))) (N (N (L 83595 38427 48788510 83595) (L 20003 122479 33338486856 20003) (L 33201943223 100201582 33201943223 33201943223) (L 27971130564 213375 27971130564 27971130564)) (N (L 18151607897092 58981 65097848 18151607897092) (L 31052354215 125557 29375512 31052354215) (L 11056284680606746 218399 11056284680606746 11056284680606746) (L 107089 32803 107089 107089)) (N (L 13380115 64346853 53516334 13380115) (L 31590275755 64874167 31590275755 31590275755) (L 42966741040 222127 42966741040 42966741040) (L 6128983214411523092 26894700568 6128983214411523092 6128983214411523092)) (N (L 9857679021583380 33481412265 26892341306 9857679021583380) (L 10774259678340642 66451187 10774259678340642 10774259678340642) (L 60661447 211313 60661447 60661447) (L 102039 88088 102039 102039))) (N (N (L 5509637 128723 57374 5509637) (L 85667 29138479 33339535436 85667) (L 8668024526163094 199939 8668024526163094 8668024526163094) (L 11759150178276366 221567 11759150178276366 11759150178276366)) (N (L 19682827 117443 48846906 19682827) (L 23800925833 65399525 26872942622 23800925833) (L 13081846043802 199979 13081846043802 13081846043802) (L 28105874121 53577292 28105874121 28105874121)) (N (L 11415071237 27577895 65073198 11415071237) (L 31855040165 13237654830239832 31855040165 31855040165) (L 102083 201041 102083 102083) (L 16796599297172 51141662 16796599297172 16796599297172)) (N (L 15482395 62773995 48816186 15482395) (L 63794867 65918651 63794867 63794867) (L 8177645701663940 211321 8177645701663940 8177645701663940) (L 23374361 32792 23374361 23374361))) (N (N (L 3936775 24422989 86062 3936775) (L 30781297317 32139496654 33340059726 30781297317) (L 16255315481 211225 16255315481 16255315481) (L 28105870991 99870 28105870991 28105870991)) (N (L 13904191757451 124651 55662676 13904191757451) (L 24876765833 8883537143515348 24876765833 24876765833) (L 17205014647962 219447 17205014647962 17205014647962) (L 43603 57411 43603 43603)) (N (L 77335 61198023 26891292726 77335) (L 14911036971 9024343486083256 14911036971 14911036971) (L 28642218693 214357 28642218693 28642218693) (L 60951 51175454 60951 60951)) (N (L 49100435 62772907 53516352 49100435) (L 32797451428 13378667733366844 32797451428 32797451428) (L 20748875 201607 20748875 20748875) (L 111317 55617560 111317 111317)))) (N (N (N (L 71301 47643 88094 71301) (L 38394410006 34019318445 66123840 38394410006) (L 10915271776429078 34426185964 10915271776429078 10915271776429078) (L 54367883 219517 54367883 54367883)) (N (L 39657095 131793 53563468 39657095) (L 85543 12955629020815408 65073264 85543) (L 65368745 213279 65368745 65368745) (L 16383207117966 47793718 16383207117966 16383207117966)) (N (L 54075018 62247653 48788526 54075018) (L 10492233332311050 65400563 10492233332311050 10492233332311050) (L 8740172337 215361 8740172337 8740172337) (L 15725791765 66160252 15725791765 15725791765)) (N (L 48049799 16270021193 33333768246 48049799) (L 90796 64123 90796 90796) (L 20746823 207763 20746823 20746823) (L 111255 33337176176 111255 111255))) (N (N (L 99979 63003 32798 99979) (L 22051 29679183 33875359816 22051) (L 25683644055 100199534 25683644055 25683644055) (L 31730014922 215423 31730014922 31730014922)) (N (L 22584560772 118501 66146428 22584560772) (L 31052353159 16808995413 26862443550 31052353159) (L 25684698795 220447 25684698795 25684698795) (L 15187877453 83520 15187877453 15187877453)) (N (L 7400970914441363 62245573 54041646 7400970914441363) (L 31590274699 64868023 31590274699 31590274699) (L 21998972465200 214345 21998972465200 21998972465200) (L 6128982939130169364 28505319448 6128982939130169364 6128982939130169364)) (N (L 9857679021583368 33481411241 27429214266 9857679021583368) (L 10774259677545490 66451179 10774259677545490 10774259677545490) (L 54365831 216433 54365831 54365831) (L 16934037458070 23576 16934037458070 16934037458070))) (N (N (L 51712645 128715 65073182 51712645) (L 87715 62772454 33876408396 87715) (L 94777 206083 94777 94777) (L 11759150178274318 83480 11759150178274318 11759150178274318)) (N (L 40705675 120551 88128 40705675) (L 31319216807 65399509 17344184225822 31319216807) (L 17205419664554 201009 17205419664554 17205419664554) (L 54894285 54101582 54894285 54894285)) (N (L 76435 27037223 66123822 76435) (L 23667758244 13237654830231608 23667758244 23667758244) (L 104131 203089 104131 104131) (L 45591 26221245470 45591 45591)) (N (L 79507 65919723 33334816826 79507) (L 63796915 17351060346042 63796915 63796915) (L 7614145052117128 213369 7614145052117128 7614145052117128) (L 31765065 52465688 31765065 31765065))) (N (N (L 10228231 32815701 47796278 10228231) (L 44386949 15195757161 33876932686 44386949) (L 16257413657 213273 16257413657 16257413657) (L 32132931215 88227 32132931215 32132931215)) (N (L 73231 120515 88176 73231) (L 31321318057 126583 31321318057 31321318057) (L 16794286651 212283 16794286651 16794286651) (L 109267 99952 109267 109267)) (N (L 8139287 61197991 27428165686 8139287) (L 6589009423 8777846451450040 6589009423 6589009423) (L 30789702341 218453 30789702341 30789702341) (L 12041175985327126 33337176094 12041175985327126 12041175985327126)) (N (L 49100427 121453 54041664 49100427) (L 32797451412 13378667731269692 32797451412 32797451412) (L 54368971 211325 54368971 54368971) (L 65385173 57368 65385173 65385173)))) (N (N (N (L 71303 42523 23582 71303) (L 38394409998 17349179197644 28506630216 38394409998) (L 10915271776422934 51303214190 10915271776422934 10915271776422934) (L 105037 210303 105037 105037)) (N (L 43851399 67219664 55660628 43851399) (L 10351220965000198 30729779 66123888 10351220965000198) (L 33334586536 215327 33334586536 33334586536) (L 16383207115918 48842298 16383207115918 16383207115918)) (N (L 54075014 64344805 32814 54075014) (L 10492234942923786 65400551 10492234942923786 10492234942923786) (L 42966743096 219457 42966743096 42966743096) (L 6128983214411523140 51133464 6128983214411523140 6128983214411523140)) (N (L 24467285126 12674634408839240 33870641206 24467285126) (L 90792 32831035 90792 90792) (L 20745735 220075 20745735 20745735) (L 108231 15384 108231 108231))) (N (N (L 99987 12182188888462362 52465694 99987) (L 26147 29679151 28507678796 26147) (L 33201942183 67500793 33201942183 33201942183) (L 31730014916 217471 31730014916 31730014916)) (N (L 26879528068 120549 88110 26879528068) (L 15828072088710 65399539 13768341875742 15828072088710) (L 33738815155 200999 33738815155 33738815155) (L 15187876425 34368 15187876425 15187876425)) (N (L 76309 62245541 55617582 76309) (L 16103487915146 17075645566134 16103487915146 16103487915146) (L 36419 216399 36419 36419) (L 32939281045 51175448 32939281045 32939281045)) (N (L 79387 33481396905 27697650746 79387) (L 49114803 66451131 49114803 49114803) (L 102985 218023 102985 102985) (L 23374409 47737880 23374409 23374409))) (N (N (L 43330181 128667 66123806 43330181) (L 91811 62772430 28508203086 91811) (L 8739122713 222127 8739122713 8739122713) (L 11759150042745870 99864 11759150042745870 11759150042745870)) (N (L 44899979 124647 53565516 44899979) (L 23800924809 66448101 16380774112270 23800924809) (L 17205419664538 199987 17205419664538 17205419664538) (L 54894281 57379 54894281 54894281)) (N (L 76421 62771943 25012237366 76421) (L 31721609898 13237654827085880 31721609898 31721609898) (L 100933 211285 100933 100933) (L 60999 51150878 60999 60999)) (N (L 79499 62248651 33871689786 79499) (L 64309909 129661 64309909 64309909) (L 8177645701663880 214393 8177645701663880 8177645701663880) (L 23368217 53516312 23368217 23368217))) (N (N (L 10231303 32815693 48844858 10231303) (L 60117669 15195757105 55631956 60117669) (L 48590505 214297 48590505 48590505) (L 32132404879 100012 32132404879 32132404879)) (N (L 10611334667 124611 65099896 10611334667) (L 8174891678910600 62071 8174891678910600 8174891678910600) (L 42445339194 199997 42445339194 42445339194) (L 108227 65095288 108227 108227)) (N (L 14430743 62770855 27696602166 14430743) (L 90673 9024343482937528 90673 90673) (L 8036632260609156 221525 8036632260609156 8036632260609156) (L 111315 33874049054 111315 111315)) (N (L 79509 16806894157 55617600 79509) (L 32795871380 34426189044 32795871380 32795871380) (L 61709003 212349 61709003 61709003) (L 111305 65073176 111305 111305)))))
set_option maxRecDepth 524288 in
private def p10742 : Prog := (q (q (packedGroup 6 0x40450f0f88a1511dc04601644632ad846211d850d2adc49615d4697193869503ac0ba154409b03a809900cc49a00c4a2307088a9069c60606981f5071c1c215f851e071452314882f5002ca220a44007001800a0214a270ff836e270470f02289ca28942c302f80d60b0863610689ca27146d315f82961b48682106870d289ca261068a39261c0ba27789861394ab302289ca043841a28940ef0a9837e0f6407703b830a01d4aaf0dd84361074a07146861a28182f513dc27a15f843615684f52aac3f62a9c0b227a4aa3146835a1514a9f10d8a81283c0c22834a9b16186ed1a2c3f21a243270d3834a0b683252a5c2a202c815d2a4c56218245eb17a84310d4c52a0d44a8f03989992a2c3b604246031778601298c2aa0df80f21778431278c23a278466f04c81f519ac4d629844f3020810d138c65a045c726185403b0458039071c29619b861906dc1de0a1415b0568225068c502120419f13c81a2067411b13881b6071866a0464a871498615144c5d2273449f13685b9069c4f212781a6144460f15f860d01ac06a021456f04f856e07d4a0b0da844d278c3f2035460f16a8a0a18343270c280210bdc2f60c9497713e85f90b0c0c2278897500cc0320b044b712d84b20f6417f01484c605f4a830ac83911c2c5ca1c2861127cc58627c871919ac65e19a402b00a82e529fc51e29c8a3929ec9be192402b00a82c129dc2aa10c4a7309a861929bc4c6152467719d867226c86971c686951c1c70617c4a6b03089f616183ba1c64a670b48341298c4da1204a5f0ab8391296c42a18146bb1ae85f1130ca061834157055859a1304a57011805d294c71a02f83b91b3c5561b34a4f0ed85a90bfc2fe1204a4b16581e60e045730fd8571031c57e183409b0318099283ca0e2714a4713e8545290c5d2289c57e184468b08d86890c0c3020c5467f032867d283c72225fc9b2044497b100861e113470302781011bdc0b215d41e315f85ca184409b07880990cac2fa0d042cb0b2832918ec3e6156843a0e5863a26883b628346f315583a109bc5de09b46ef14786191b1c5ca273462700980a2015862618c46c30b482e519fc0c600841db0398a25075c11e075418b04781d9053c116053411b0468189063c11a063439b0dd83990e5c3760e5438f0dd838d189c6f618946431bd867d0eec6f20ee456b1bc86ed107c7021b1841d0eec6c20ee455315f853317480e625f43a31608979067c12a067438709186410afc2a20af43830e08551026c386026415f0de83a1049c12605743fb0ff85310e9c3fa0de80b215a83a528fc2fa0c6470b28285a915cc37a02c85711aec6ba1c24a2702e8a250c4c2fa0da831128ec0ba0424a3719b8295176c6820a445d717685d6120442f10b86051a6c6f21a6471316b86e61c3c7121c38611279c59215889e51b2c5d2271468b16085ad0e4c3760e4429b1a2829918ac12207d42e30ac82e1000c0021b2862928cc0ba03546cf0dd809e0e546bb1b386b928bc5de15885fd1b7c57e147854a18689ca1b5468b035863e1a246db1b786d928ac6820a54a27173857e25f4a2326f8685287c2fa10c4a1b106861114ec43a172857e0dd83e2156853925fc97e0424a170dd855a0e5457315c83a51b4c10a1b482950cec33a00346b319b829114ec3961ac86ba1c086ce1ba87161c285a6183853a17c467b1c08679284c3760ac838d283c6ea16a4a0b27286e5191c712191870e1a5c97610689c51a4c6961a44a071c7869f1b7869d280c3ea13285ad27fc38210c49fb16485b527dc5ca27146ff17286fe25d465b1a5865927cc20a19cc6f219c463f1bc863d162c58e162848126ec5d226e86ff09a89c51b8c6e2042468f1c086fe17e466f19b870d195c6561a3829127bc0f204049eb0de83a526ec0c226e49e709085b5278c98603549df02e89b9276c55e1598481275c1c20a542670778265274c5ce09e85f5273c51e185463b0f9837618e468f1b3868d26dc9b61ac49cb1c4870d271c58618449c30b482ed26fc7021bf49bb03981091adc6f21ad44f717284f618486fe26dc7021c5463b0e580d61ac870218e499b266810926cc6ce19546e30a386d3191866f1c4868113dc5ca17d44e708e83f203644bb13d852905ac4e606c415f12e816a05744bf12f8529190c59210184de16e419f01b819d170c4b212045b316c83c617040fb1b886d103dc0fa03d802118bc47614a4627189800113bc62e19042c30a882c1057c04e05744eb14384ea13b8431199c4e614a465f1bd8665129c65e023c6f619b408b1c48645003c08a003808d00ec03a129814d050c14202b82010efc3be01a807210c49af0da82fa0d149ab09d89a717985e212049a31c086b1267c1220498181266c3b618449970b482fa0d98345264c36e263c2d20d3498b0b4836e0d145330dc844d14bc5de181446b14c846a14b4987191871218d498303985d2043897f184826b19586ce1c8426709a842e099497b0fc823616a49770308109) (q (packedGroup 6 0x5783ea1ed87ca290872226c89de1e743eb057876a0fa87ba15e872226c89de1e843eb1cd87620fd83ea132872e08e8ac10fdca421c889b227787950dfc3f62a5415f1d8872e0df841617b82521da85ea03784020a885fa18487b203f815d184c2da14683a61f145fb10e873617e8779105c4161cd457b174851a185441710089de1968726174857a00784161e2457b15e86111a5c0f21a340ef16480ed17ec27a1b885d603986fa0b6853e17e40ef10080ed0f6c4260f64583070869100ec80a1c2888200e8879031c58203089ba031403b1c4886221a858203087d626e869607180391c4c87e218861e28b89ba219470b1f5885e21a870a07188791c2c882124887d071c23a07146d3027866119dc0c219d820d1b0c64608b8a291acc1c221746931ac8615033ca6601c8ac5007c01200780ce03b464f014898517fc71619285d22a345db1868a29175c6e209e85d916dc3e2156857e1c245b31428601069c23a06989e10bbc4de0bb440702e823a1b442ef10182ed14cc51e14c89d50a4c27a0a4452f07088a5130c81a01f88f50b2c50a14b402723f84c225182ca20889ba2308026247807e1248941130c2ca20885ce1fd89de196872616c889d0b2c8e21308946172882222785b21c5871e1c8872626f869e1b689b21a4893e070851e0b289d61fd887608a822e02e8a3a230884e18c840a077866e24b855617c84fa13f8a3e24742cb0d5854613f891e0dc836a243892e02082c916cc9ce24f44c3130894216ac61e28b44c324f84c222745331868681130c1c608e87f512cc36a1a142930708291009c02621d4493100841718789e5041c5fe16c85b612c85d5009c5ee24f849225088fe1fd8822105864e02e855208e81060fc870e1a086360094493187850a2a4441724f88fe15a857e213823a0fc85aa15581c618f882202e866214c809e00e88e202588c10edc56612285b10afc4920af41771618abd016c17601642db172861609a8a3906ec55a129414f0d0834a0b6808500fc03e06e814d083c58608343b30d986c1043c11204383b20ed841610684c20cb46e70f78a9d1b8c0e6272808a17489991b7c51a18646a31428319190c06e013461b02289ca185861a1068a89163c5e2179866a269858e16e45fb17285f918cca861c8808225f44e70b5834509fc01200682a60218345015c0ba044403702b8101009c0ba08e8a3213981120a3802600d805609f864218c469b08f813207c468f0df8a751a1c2fa0d2460714286050e7c31e0c6839e296466302e89e10b8c2e21fc465702789ed0adc2fa0d982b510bc50a10b8101026c0aa02646270be836617d831a1458a4517dc2fa0d98a6516bc48226989fd0adc2b60c545a70b583d9041c57e1c3810515bc57e1c4453b01e89ad148c71a15a85a50bcc1e226d82f1143c94624682b224a44f729e89d1126c19209d43a301f87ed0d6c1de07c81ca04c81cd013c04e021410b19581090bdc7da07087f90bcc43a143400b09e85ce00285f50b3c0f210c41a70ea8a4d01fc2ce01f81a61fc857e1fe835a28182e302087d9069c2f601f87fa0b887e217780f20c3857e0bc87f60f884f61fa83a21b9849a08a82321f787d2077856e09d802a06984c615585a5126c2d20db83fe1fd83e216a85ae15584c6126852d0e8c57e2728ab20e8861913dc4ca0d787da07086dd0bcc5720bd42e3039857e1748a421c5871a1a6853226083aa0ec807a15c87f62ab82f226287ea132835e0b842f701f88020b3807e0bd87f610f84f607887e21c580f22688702143449b00a849a0b9441f077866d0bdc43e0b3807e078871626f8aaa2ad855627487e10b3c07e1f942370148235093c3f627a42370ff82d20db82e9062c1320934097077868d01fc09601f80d703c80ba1c3863606240c700e869501fc2f602583f2240807e08a823603180d6177857e03c830e21088b21a881de15a856e09d888e069851e155861a169871e131869e00a852223e40d703c88fe1c08539031c07e08d822a198809501fc9020bd841e15f82de02e83f21d7875623f83761a8863e1a183ba03580da23e82ce189835a01f80c51a8c71a1bb888d198c0b222c81de07c8662210468f08f81f9107caaa155841d0bdc09603c8a1623f810202782f623c453b14e89090bdc4360fc8a821c386ad025c09603a88e608e81c622241071b98a01031c51a0bd86a21a7865a1c7810610680c500ac36e0b483fe00a8a251a2c49a12282e51a1c3f215a863e16b80da1318052289454f288894d129c23a107c3f215f8a190e8c07a1458991082c41e192409702e8552234403b08e856a18f86721a283a227884e6082820e153809600e418b1c089e100ec18a129803909cc28e1b88686106868d06dc27606d8271198c13221a40030008661148c35a020852117ac47e11e82aa17a435311c82a611e82aa0d44ac701180851b7c6de1f64ac315f85d21c44abf19d8209286c5aa1b9808a2728a1a28e4abb15f86ed2adc0f2285c0b2) (packedGroup 6 0x24081ca25383a6009806620941cb20989ba12488c5041c1ca240894a20987fa01f84a603a8922155810623941cb253890225287fa20981bb06e81e200940a307781f5004c012028416b0048169005c012005412b004812902dc01202d4127004812505ec01205e41b3004858d06bc01216b4163004867d03dc01203d415f00489a504ec01226a40230048021041c2ca00e40e3004860a0ed840204140a706b803900fc1b200ec86a00f887e1f5880a02e80a6217887a0d5803a172806214781c218c86d621c85460da827d029c87a1ac880a21e873e1ce80ba100803a17285d6016886621880f2164883209183a602681de0038026032885e10e83e601886c618c86ae1c8887205889b204e8112008807a0c2815e09a8345028c34a0d383060f482d62768015010c99617d807a14584e2015403f1f5823a00e85b6093400317283e60dd822e19d820a0b086fe283804212a80a202980e2000803d046c27a0754067172843a0dd80e617f85d609e81ca0b6867a01981190a0c70e18d866109ac2d626a40170928015097ca8609a810d093c25e00941e307884a61c6855618f86d2093425f20287d621a8aaa15584a5096c4fe1ae8049072c1ca277425315f855a14881e107fc63a009415f0d1834a0b584b904bc3e60e540c303089f227d4013004815d048c12e0488161062c12e18a415b07f818a07e412b04a8159005c01619a85b9089c43a25d421f1578a49046c5d209540670198119086c4c2241421714488a5075c0ba075421301e8055082c58629489f5073c1ce1f341f320d851e214415705583c228241eb1728691075c0e604241cf0e887fd072c0e608241a313c852629c419f1b1888d065c80e0708825063c1de0594153071880d024c092241401f0078325003c56600340171788015032c0ca0548225060c5ca03e880d05eca1e17989a616285a505dc59209085b905cc23e107416305881f5056c1960648482008859a056416f0d58a6d05ac0b60c7831a0ae82fd059c13219b81631b381f1055c36a0ca414f0f389ad04dc9ca2a688a9049c0ca19f80f612640ff14785ca16040fb147858102dc506068409314b8949023c36a28f4087070888501cc4fe150406b10a8315018c51e186405b271822e28d404f1778275007c2a60aa8342007404b10d814d011c46a017802900cc46e18b401b214884a13f8859005c1ea0e0400f092849d001c01a005800e0c881be01e804a0b782d2001830e0be82b60d985f614581ce072804e0bb82820a1844627b85a20ba838609181762b1816605b825203c82060ec831a0278556018816a07782ae13e81b6128822617180b60098046016854218983621aa86a603e84ce11484561218031016c6161c5872226889b20e681120f98955011c6d6272861500cc08e19781d60638971001c00e01282d20068016001836e28984460b98126011805a11d816e0cf806a0a089ee03f868a00c837a0df404f07286a2188404b0a1828203c804a00681ce188823e1778171012c006295801a11180160ba81ca073824626785ba013821a012404f07381ca03c804e05c405f116845e14a404f004800e098825e0f682260b5816201389a5012c132060401b0a1801a003804a0cc828201c837a0b3401b07382820178122005804a0ce800e0cd815600489a604d81c9004c0120068085017c00e0128336005805e05e8092060821a08783d905ec442012405f012800600380460db805d05cc1ce07281b604c819e03f414f0f78a11024c21208583d901cc04a110800e0da828207281ce0a18016077813208f866e02480fe01c846103fc1ca06c864203f412729989c20c28ac503fc1ce072801606c817606040730ba85bd013c49606c404b00382820a1804a11383c20f183ca077822601380720ef834217984bd01bc06e021409303c85de180819e09d404b0a1823e07340170a0835a03f81ce05e81ca0498286005812a01b82620968196021868e01282260d482a1005c3e20d6800e0fa80fe005842606d4017073817207281b212284320df836a0dc809205382d600589a50fac0fe10a81b50d4c17a0d443e3073817207284ae05ac52a12e81690d6c1ce05e82820d682850dfc43213a85de0a043730da83410d4c48e19b42eb16482850a8c596170427f00e887a13f886d05dc06e2b140930aa8091057c35200740ef0308175024c27e007c76203b809201f80ee0578696171809216882ea0df876a11f84721cf8372167801e1d984420a882aa0c5437311f85a211985761e281de0dc83e202e81ba18c87c10f8c5b61e6437308a823a19b87910baca62057c15e1d440ef05787aa03b8a621ef40ef0df80921eb815e1ea876a1ec855a0f8869617180ee0dc860d03bc23a1e340931cd878202480ee02d815e1da8752298878a17286321d140931d1876a020801211c801a024876a11e85360a182e90dcc5261e942eb149896d057c15e0fa87621cd82a20a9807e0ff87660dc82ea193872d057c15e1e043eb))) (q (packedGroup 6 0x628192112801e1ab86d600f805600680c213784d220f809a077812a008401b013840200281761318016001805e05c883607c801a0708541017c8da20f80821b94057090814613680a220f403f090818a050817600f82ae0af8392134809e05a81e607e403f01a831e0c0831608780b6058842212d40370e9804d007c09a022861a1b78062015851601e801e226400b013803600385ca01183a600983e610e8556001800a222881607d806223786ae1be85f20e384fa13f82ae0c488d9002c04e00383a6009843a1558016011800a017819500dc04e01183a600983e6003843a090800600d8732048874201886ad00dc1de03c843a159809a15589ee00d809e07b812a04b827600f86b617184fa1c1405f13d89dd013c046005803200181c6203801606e800d012c02600ac2060e980b200c86f2056401302780b207f400f0048032003824a216400f0038032004c90a22a80060718045003c8aa00388ee25385121c889b201189de20b400f216800e233894e0118136242822e1a089d622a400f03c894e1e1890a16481de032882e22a854e018851e1ab86d601c840224e800e00a84c6135854a04e84ba0d5806e004402b22a882e01c893a10080460e980f205d855601381b601b802a0538a1d00ac02624a802a01280c1013c0260f980ba1e185c610a815e18582d61c889b228e8112102807a0e3898a26b850d00ec026011803202a881900cc82a001803224d851a01c88a500cc046241803223280921b0403302b890614580e223a80f21df80920178032176822a215803a05c803602681de1bd85de049804d02bc0e223a80462418006035892602488a61b0806223286ae215803a02c802610d83e602b40e30118006277865a1c98215020c09e02040d70788622055408304c823e080407307d841a02081f613c81a210486520eb8071030c91223c80c20708891030c89201180c203588f20e985aa24480e224685ca01688b5038c91a1b18716268884600983e610e80ad030c0c22588966174895203588f2016895e25680fa09e849225a40c323588f217580d61b886820a5822a246856206280c1035c7ea20780d624580ea23540d71fa88f220780d624540bf158824a03040970928105010c9f608b80be27c402f00b86661a1402f0be84e5008c0f204e401705e802205e80962408402005804222c4017240802e23d84fe10f85ca206801615585f204586f9025c8fa05b809500bc02e23e810e025402f240836a011817a25e890a038881a00b8a39038c17a206890201180ba038807a00b8111038c0e623480de10085ee02588fa1d6811d010c04620685ca1bf8a0e103807a038804226b88f20b183ee29a40e320686fe10286461be86ae18d89ba234804602e85ca23d84fe17c85562a980260f980e21958391038c0260f982ae0e2816608d80d1025c90a172881a07d888d00bc65a1c9819d005c84205e8016008c16e2424017005818e234401705e8242164875a077809603280221d6809605e8242028802e16481de03280f604f840200580e206681b5063c046223881a277865a1c986c6240417b043890a01189062068902188821a0fe81da23c88d213283f20948179043c10e063419310089f9043c16e241857e01183e60dd881a04380ba23d89022238a7e1bb841a1c6872218c83ba26c88fa0b1853a044416f16a88d220689ba12488b1045c062223410f206807e24140ef011822e20e40cf01180ba02f881101cc69e0cb404703b88021f685ca1f980060bd851e1b187161c789be1b6810e1fb843e01c84fe131854617c8aa20d5835e15587f21fa8aaa0118a26033898d043c7e603b8802043827a1f880f200187da1b1871626885ca1ca8102285809e00987ce10e82f207d87fe1fc836a0be81160c583aa297410f03b88021f980060bd87da14781e903bc7e604387de1f3828626e87e203c826e07480ee08c85aa1ff410f04385921f987da00182f614787ce18685da1b5822a100861e25e816e16f410f1f687fe001851e2ae87ce1c889b207381e21fc82e2043418f15c802505ecab6009411728f81aa06482fa03c817a06b807a0b581120ca865a145811505ec402047c9ae02383d60f3819205e40e306281b1030c61e03840af08f818d000c3e602b822e030829e047800107dc082149825d02bc6fe103820902ac23a16d402302b80aa008403b0778039059c02623c82b223d412b164824205981de098821e049c12604a41670778222099816605841e3019808d00ec69a00e416b05a8039056c15a00e418f063803904ac12a00e40b702d803905cc17200e41270498039075c5b200e41cb10b8039050c14200e41ab140803904cc13200e41931418039051c14600e41670648039041c16600e40771818039019c50a00e400704187fa01987761dc876e24083a616a802625385ca20980ba00088c616481de090809a27b80ae21480ca228802218c893200e813206481aa099800601d40031728002016406723987fa) (q (packedGroup 4 0x15b817e036400b000800a003c49200c400b01180060548015000c046005800e00780020048031000c00a0008812033800e00185ca0e9801a009855610e8022022861a1b7811214588be01e899212c80c209688b9008c00e10e801e01186ae195812d007c00a0008812011801600388ae277808a1a080060a48885000c046005800e27d80421c5871a07489a215a800200a802600e843a0f980962014003011801600389f61c6856a01081d20008049006c0462aa80260028016003801a0078022172803608a80ee0a28132080809e00f88ba22186c607d872222f89b20da808e084802d00fc00e172800a0f980ba13f888607d806214788be18d86ae1b5854203486e6131805228980c100dc016002853222140230058026000800d007c016003800200288c5004c23a00489ed006c02600183e602e8016006810a037801e1c08299007c00a005800e08b80fe221401b00680ba003843a005828e09c868214f8619006c016002822e021400b005800e013804600285ce09e801a277811a039864a06f867a26f825606183a60098226029401b0018016003800a09e8181002c00a006881605c8805006c04e011800e001800a1008036009843a0f9824205d8142) (packedGroup 3 0x1803200085aa0024007000800a17780f201180160fc800607580660408076112831e027839e15582ae009839a1af89a213b86ea06940070018046005800e071819601f8895003c406054400b00280460058002004800e006803201f828212988da0278556072401b1248001003c04602e8002154800d004c04600280160018002004803200689ba1d280be20e401b0058006011800a0048032000874e02f883d004c0ba071855203188ad002c04600580021cc8816174800a20480ce08b86ca016871a06f857218f8672201802608380be04c83e60528032))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10742 : (runProg 5 (evenMask 217) (s10742,get4 s10742 0) p10742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h16 h20 h22 h31 h63 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xac:=zu 27 1 [26,25,59] (by decide)
  have Xad:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xae:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xag:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xai:=zs 28 (by decide)
  have Xaj:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xak:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xal:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xao:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xap:=zs 38 (by decide)
  have Xaq:=zu 28 1 [30,20,60] (by decide)
  have Xas:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xat:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xav:=zu 27 0 [26,31,59] (by decide)
  have Xaw:=zl 28 1 [29,30,20,12,60] (by decide)
  have Xax:=zu 33 0 [35,37,41] (by decide)
  have Xaz:=zl 25 1 [24,27,29,17,9] (by decide)
  have XaA:=zs 36 (by decide)
  have XaC:=zs 26 (by decide)
  have XaE:=zu 27 1 [26,19,59] (by decide)
  have XaF:=zl 38 1 [39,36,34,46,6] (by decide)
  have XaG:=zl 30 1 [31,26,22,14,62] (by decide)
  have XaI:=zs 34 (by decide)
  have XaK:=zu 26 1 [27,30,58] (by decide)
  have XaL:=zl 37 1 [36,39,33,45,5] (by decide)
  have XaM:=zl 28 0 [29,30,20,12,60] (by decide)
  have XaN:=zs 39 (by decide)
  have XaO:=zl 31 0 [30,27,23,15,63] (by decide)
  have XaP:=zc 11 (by decide)
  have XaQ:=zl 41 0 [40,43,45,57,9] (by decide)
  have XaT:=zl 26 1 [27,24,18,10,58] (by decide)
  have XaU:=zl 38 0 [39,36,46,54,6] (by decide)
  have XaV:=zl 28 1 [29,30,24,20,12] (by decide)
  have XaW:=zu 39 1 [38,37,35] (by decide)
  have XaY:=zl 41 1 [40,43,45,57,9] (by decide)
  have XaZ:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xbb:=zu 27 0 [26,11,59] (by decide)
  have Xbc:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xbe:=zu 33 1 [35,37,41] (by decide)
  have Xbg:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xbi:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xbk:=zu 27 1 [25,19,59] (by decide)
  have Xbl:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xbm:=zu 31 0 [29,27,23] (by decide)
  have Xbn:=zu 41 0 [33,57,9] (by decide)
  have Xbq:=zu 26 1 [30,18,10] (by decide)
  have Xbr:=zl 37 1 [36,39,45,53,5] (by decide)
  have Xbs:=zu 28 1 [30,24,20] (by decide)
  have Xbt:=zu 39 0 [38,37,55] (by decide)
  have Xbv:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xbw:=zs 27 (by decide)
  have Xbx:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xby:=zl 28 1 [29,30,24,20,60] (by decide)
  have XbB:=zl 35 1 [34,33,39,43,3] (by decide)
  have XbD:=zu 27 0 [31,11,59] (by decide)
  have XbE:=zu 38 1 [39,54,6] (by decide)
  have XbF:=zu 29 0 [28,31,61] (by decide)
  have XbH:=zu 33 1 [35,37,49] (by decide)
  have XbI:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XbJ:=zl 25 1 [24,27,29,9,57] (by decide)
  have XbM:=zl 26 0 [27,30,18,10,58] (by decide)
  have XbN:=zs 37 (by decide)
  have XbO:=zl 27 1 [26,31,19,11,59] (by decide)
  have XbP:=zl 38 1 [39,34,46,54,6] (by decide)
  have XbQ:=zl 31 0 [30,29,27,15,63] (by decide)
  have XbR:=zl 41 0 [40,43,45,33,57] (by decide)
  have XbT:=zl 37 1 [39,33,45,53,5] (by decide)
  have XbU:=zu 28 1 [30,24,60] (by decide)
  have XbV:=zu 39 0 [37,35,55] (by decide)
  have XbX:=zu 41 1 [33,57,9] (by decide)
  have XbY:=zs 35 (by decide)
  have Xca:=zu 27 0 [26,31,11] (by decide)
  have Xcb:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xcc:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xcd:=zs 33 (by decide)
  have Xcf:=zu 25 1 [17,9,57] (by decide)
  have Xcg:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xci:=zu 27 1 [26,25,19] (by decide)
  have Xcj:=zu 38 1 [36,54,6] (by decide)
  have Xck:=zl 29 0 [28,25,21,13,61] (by decide)
  have Xcm:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xco:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xcq:=zc 7 (by decide)
  have Xcr:=zu 23 0 [22,31,55] (by decide)
  have Xcs:=zc 6 (by decide)
  have Xct:=zu 20 1 [21,28,4] (by decide)
  have Xcu:=zs 24 (by decide)
  have Xcv:=zu 21 1 [20,23,53] (by decide)
  have Xcw:=zu 24 1 [25,26,8] (by decide)
  have Xcx:=zc 2 (by decide)
  have Xcy:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xcz:=zc 8 (by decide)
  have XcA:=zs 20 (by decide)
  have XcB:=zl 23 0 [22,21,19,7,55] (by decide)
  have XcC:=zu 20 1 [21,28,52] (by decide)
  have XcD:=zl 24 0 [25,26,28,16,56] (by decide)
  have XcE:=zu 21 1 [20,17,53] (by decide)
  have XcF:=zu 24 1 [25,26,56] (by decide)
  have XcG:=zu 19 1 [23,27,3] (by decide)
  have XcH:=zu 22 0 [23,20,54] (by decide)
  have XcI:=zc 1 (by decide)
  have XcJ:=zl 20 0 [21,22,16,4,52] (by decide)
  have XcK:=zl 23 1 [22,21,31,7,55] (by decide)
  have XcL:=zc 4 (by decide)
  have XcM:=zu 20 1 [28,4,52] (by decide)
  have XcN:=zl 24 0 [25,28,16,8,56] (by decide)
  have XcO:=zl 21 1 [20,23,17,29,5] (by decide)
  have XcP:=zu 24 1 [25,28,56] (by decide)
  have XcQ:=zu 19 1 [23,27,51] (by decide)
  have XcR:=zu 22 0 [23,18,6] (by decide)
  have XcS:=zl 20 0 [21,16,28,4,52] (by decide)
  have XcT:=zl 23 1 [22,19,31,7,55] (by decide)
  have XcU:=zc 10 (by decide)
  have XcV:=zl 20 1 [21,22,16,4,52] (by decide)
  have XcW:=zu 24 1 [25,26,28] (by decide)
  have XcX:=zl 21 1 [20,23,29,5,53] (by decide)
  have XcY:=zl 19 1 [18,17,23,3,51] (by decide)
  have XcZ:=zs 23 (by decide)
  have Xda:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xdb:=zl 13 1 [12,9,5,29,45] (by decide)
  have Xdc:=zu 53 1 [52,37,21] (by decide)
  have Xdd:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xdf:=zu 17 1 [21,25,1] (by decide)
  have Xdg:=zl 55 0 [54,53,51,63,23] (by decide)
  have Xdh:=zb 11 5 (by decide)
  have Xdi:=zu 6 0 [14,22,38] (by decide)
  have Xdj:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xdm:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xdn:=zl 59 1 [57,63,51,43,27] (by decide)
  have Xdq:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xdr:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xds:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xdt:=zs 3 (by decide)
  have Xdv:=zu 18 1 [19,26,2] (by decide)
  have Xdw:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xdx:=zb 14 3 (by decide)
  have Xdy:=zl 6 1 [4,2,14,22,38] (by decide)
  have XdB:=zl 11 0 [10,9,15,3,43] (by decide)
  have XdC:=zu 51 1 [50,59,35] (by decide)
  have XdE:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XdH:=zu 54 0 [55,38,22] (by decide)
  have XdI:=zl 63 1 [62,61,59,55,31] (by decide)
  have XdJ:=zs 4 (by decide)
  have XdL:=zu 19 1 [18,17,23] (by decide)
  have XdM:=zu 57 1 [59,61,25] (by decide)
  have XdN:=zb 18 4 (by decide)
  have XdO:=zu 9 0 [8,11,41] (by decide)
  have XdP:=zs 50 (by decide)
  have XdQ:=zs 59 (by decide)
  have XdV:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XdW:=zu 17 1 [19,21,25] (by decide)
  have XdX:=zl 54 1 [55,50,62,38,22] (by decide)
  have XdY:=zb 3 1 (by decide)
  have Xeb:=zu 19 1 [17,23,51] (by decide)
  have Xec:=zu 57 1 [61,41,25] (by decide)
  have Xed:=zu 9 1 [13,25,41] (by decide)
  have Xef:=zl 59 1 [58,57,63,51,27] (by decide)
  have Xeg:=zu 12 1 [13,28,44] (by decide)
  have Xei:=zl 61 0 [60,63,57,53,45] (by decide)
  have Xel:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xem:=zu 53 1 [49,37,21] (by decide)
  have Xen:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xep:=zu 17 1 [21,25,49] (by decide)
  have Xeq:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xer:=zb 14 0 (by decide)
  have Xes:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xew:=zs 51 (by decide)
  have Xex:=zs 60 (by decide)
  have XeB:=zs 54 (by decide)
  have XeC:=zl 62 0 [63,60,54,46,30] (by decide)
  have XeD:=zl 3 0 [2,1,7,19,35] (by decide)
  have XeF:=zu 18 1 [19,26,50] (by decide)
  have XeG:=zs 57 (by decide)
  have XeH:=zb 14 4 (by decide)
  have XeL:=zl 11 0 [10,9,15,27,43] (by decide)
  have XeM:=zu 51 1 [50,59,19] (by decide)
  have XeR:=zu 54 0 [62,38,22] (by decide)
  have XeS:=zb 0 1 (by decide)
  have XeV:=zu 19 1 [18,23,3] (by decide)
  have XeW:=zu 57 1 [59,49,25] (by decide)
  have XeX:=zb 20 1 (by decide)
  have XeY:=zu 9 0 [11,1,41] (by decide)
  have Xfa:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xfg:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xfh:=zb 11 0 (by decide)
  have Xfi:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xfk:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xfm:=zl 59 1 [58,57,63,43,27] (by decide)
  have Xfp:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xfs:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xft:=zu 53 1 [61,37,21] (by decide)
  have Xfu:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xfw:=zs 18 (by decide)
  have Xfx:=zl 55 0 [54,51,63,39,23] (by decide)
  have Xfy:=zb 14 1 (by decide)
  have Xfz:=zl 6 1 [7,4,14,22,38] (by decide)
  have XfD:=zu 51 0 [55,59,35] (by decide)
  have XfI:=zu 54 0 [55,62,38] (by decide)
  have XfJ:=zl 62 0 [63,58,54,46,30] (by decide)
  have XfK:=zl 3 1 [2,1,7,11,19] (by decide)
  have XfM:=zu 18 1 [26,2,50] (by decide)
  have XfN:=zu 57 0 [59,61,41] (by decide)
  have XfO:=zb 14 5 (by decide)
  have XfP:=zl 8 1 [9,10,12,24,40] (by decide)
  have XfS:=zl 11 0 [10,15,3,27,43] (by decide)
  have XfT:=zu 51 1 [49,59,19] (by decide)
  have XfY:=zl 54 1 [55,52,50,62,22] (by decide)
  have XfZ:=zb 0 4 (by decide)
  have Xgb:=zu 19 1 [18,23,51] (by decide)
  have Xgc:=zu 57 1 [59,41,25] (by decide)
  have Xgd:=zb 23 1 (by decide)
  have Xge:=zu 9 1 [8,13,25] (by decide)
  have Xgg:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xgh:=zu 12 1 [13,8,44] (by decide)
  have Xgl:=zu 17 1 [19,25,1] (by decide)
  have Xgm:=zu 55 0 [54,53,51] (by decide)
  have Xgn:=zb 11 1 (by decide)
  have Xgo:=zs 6 (by decide)
  have Xgq:=zs 58 (by decide)
  have Xgt:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xgv:=zs 53 (by decide)
  have Xgw:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xgz:=zl 14 0 [15,12,6,30,46] (by decide)
  have XgA:=zl 53 1 [52,55,49,61,37] (by decide)
  have XgB:=zl 62 0 [63,60,58,54,46] (by decide)
  have XgD:=zl 18 0 [19,16,22,2,50] (by decide)
  have XgF:=zb 14 2 (by decide)
  have XgG:=zl 6 1 [7,2,14,22,38] (by decide)
  have XgJ:=zl 51 0 [50,49,59,35,19] (by decide)
  have XgM:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XgO:=zu 54 0 [55,62,22] (by decide)
  have XgP:=zl 3 1 [2,1,7,11,35] (by decide)
  have XgR:=zl 18 1 [19,16,22,2,50] (by decide)
  have XgS:=zu 57 1 [56,59,25] (by decide)
  have XgT:=zb 18 1 (by decide)
  have XgU:=zs 9 (by decide)
  have XgW:=zs 12 (by decide)
  have XgX:=zu 51 1 [59,35,19] (by decide)
  have Xhc:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xhf:=zu 19 1 [17,23,3] (by decide)
  have Xhg:=zu 57 1 [61,49,25] (by decide)
  have Xhh:=zb 24 1 (by decide)
  have Xhi:=zu 9 1 [13,1,25] (by decide)
  have Xhk:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xhl:=zu 12 1 [13,4,44] (by decide)
  have Xhn:=zs 61 (by decide)
  have Xhq:=zu 17 1 [19,25,49] (by decide)
  have Xhr:=zu 55 0 [54,53,23] (by decide)
  have Xhs:=zb 11 2 (by decide)
  have Xht:=zu 6 0 [4,14,38] (by decide)
  have Xhy:=zl 59 1 [58,63,51,43,27] (by decide)
  have Xhz:=zu 13 1 [12,15,9] (by decide)
  have XhA:=zu 53 0 [55,61,37] (by decide)
  have XhB:=zl 61 1 [60,63,57,45,29] (by decide)
  have XhC:=zc 5 (by decide)
  have XhD:=zc 0 (by decide)
  have XhE:=zc 3 (by decide)
  have XhF:=zl 19 1 [18,17,27,3,51] (by decide)
  have XhG:=zu 26 1 [27,30,10] (by decide)
  have XhH:=zl 37 1 [36,39,33,45,53] (by decide)
  have XhI:=zl 39 0 [38,37,35,47,7] (by decide)
  have XhJ:=zu 38 1 [39,36,6] (by decide)
  have XhK:=zu 39 1 [37,35,47] (by decide)
  have XhL:=zu 38 1 [39,34,6] (by decide)
  have XhN:=zl 31 0 [29,27,23,15,63] (by decide)
  have XhO:=zl 41 0 [40,43,33,57,9] (by decide)
  have XhP:=zu 39 1 [38,37,47] (by decide)
  have XhR:=zu 26 1 [30,18,58] (by decide)
  have XhS:=zu 39 1 [38,35,47] (by decide)
  have XhU:=zu 37 0 [36,39,5] (by decide)
  have XhW:=zs 40 (by decide)
  have XhX:=zu 55 0 [53,51,23] (by decide)
  have XhY:=zu 59 1 [57,63,51] (by decide)
  have XhZ:=zu 37 1 [36,33,53] (by decide)
  have Xia:=zu 53 0 [52,55,37] (by decide)
  have Xib:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xie:=zb 5 4 (by decide)
  have Xif:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xig:=zu 26 1 [24,30,58] (by decide)
  have Xih:=zu 57 1 [59,61,49] (by decide)
  have Xii:=zs 31 (by decide)
  have Xij:=zu 45 1 [44,37,13] (by decide)
  have Xik:=zu 35 0 [33,51,3] (by decide)
  have Xil:=zu 39 0 [38,47,55] (by decide)
  have Xim:=zu 54 0 [50,62,22] (by decide)
  have Xio:=zs 32 (by decide)
  have Xiq:=zu 63 1 [61,59,31] (by decide)
  have Xir:=zb 18 5 (by decide)
  have Xis:=zu 37 0 [39,45,5] (by decide)
  have Xit:=zu 28 0 [29,20,60] (by decide)
  have Xiu:=zu 59 1 [57,43,27] (by decide)
  have Xiv:=zu 33 1 [35,41,1] (by decide)
  have Xix:=zu 37 1 [33,45,53] (by decide)
  have Xiy:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xiz:=zl 26 0 [27,24,30,18,10] (by decide)
  have XiA:=zl 41 1 [40,45,33,57,9] (by decide)
  have XiB:=zl 29 0 [28,31,25,21,13] (by decide)
  have XiE:=zb 6 2 (by decide)
  have XiF:=zl 53 1 [55,49,61,37,21] (by decide)
  have XiH:=zl 47 0 [46,45,43,39,15] (by decide)
  have XiI:=zu 61 1 [63,57,53] (by decide)
  have XiJ:=zl 35 0 [34,39,43,51,3] (by decide)
  have XiL:=zu 39 0 [35,47,55] (by decide)
  have XiM:=zu 27 1 [26,19,11] (by decide)
  have XiN:=zl 63 1 [62,61,55,47,31] (by decide)
  have XiO:=zb 20 3 (by decide)
  have XiP:=zu 37 0 [33,53,5] (by decide)
  have XiR:=zs 41 (by decide)
  have XiS:=zs 56 (by decide)
  have XiU:=zl 33 1 [32,35,37,41,1] (by decide)
  have XiW:=zl 37 1 [36,33,45,53,5] (by decide)
  have XiX:=zu 53 1 [52,61,37] (by decide)
  have XiZ:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xja:=zl 29 0 [31,25,21,13,61] (by decide)
  have Xjd:=zb 9 2 (by decide)
  have Xje:=zu 54 0 [55,50,38] (by decide)
  have Xjf:=zu 31 1 [30,23,15] (by decide)
  have Xjh:=zu 35 1 [33,39,51] (by decide)
  have Xji:=zu 51 0 [50,55,35] (by decide)
  have Xjj:=zb 17 2 (by decide)
  have Xjk:=zu 27 1 [25,31,11] (by decide)
  have Xjl:=zu 59 0 [58,57,27] (by decide)
  have Xjn:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xjo:=zb 22 5 (by decide)
  have Xjp:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xjr:=zl 56 0 [57,58,60,40,24] (by decide)
  have Xjt:=zb 5 0 (by decide)
  have Xju:=zu 38 0 [36,34,6] (by decide)
  have Xjv:=zu 53 1 [49,61,21] (by decide)
  have Xjw:=zu 26 1 [27,30,18] (by decide)
  have Xjx:=zu 57 1 [56,59,41] (by decide)
  have Xjy:=zl 30 1 [31,28,26,14,62] (by decide)
  have XjA:=zu 61 0 [57,45,29] (by decide)
  have XjB:=zu 35 0 [34,51,3] (by decide)
  have XjD:=zu 39 0 [38,37,47] (by decide)
  have XjE:=zl 27 0 [26,25,31,19,11] (by decide)
  have XjF:=zs 43 (by decide)
  have XjH:=zu 31 1 [27,23,63] (by decide)
  have XjJ:=zu 35 1 [33,51,3] (by decide)
  have XjK:=zl 51 0 [50,49,55,35,19] (by decide)
  have XjL:=zb 18 0 (by decide)
  have XjM:=zl 39 1 [38,37,35,47,55] (by decide)
  have XjN:=zu 55 0 [54,51,39] (by decide)
  have XjO:=zu 27 1 [25,11,59] (by decide)
  have XjQ:=zu 33 0 [37,41,1] (by decide)
  have XjR:=zl 51 1 [49,55,59,35,19] (by decide)
  have XjS:=zb 23 4 (by decide)
  have XjT:=zu 37 0 [36,33,5] (by decide)
  have XjU:=zu 55 0 [53,39,23] (by decide)
  have XjV:=zu 28 0 [29,24,20] (by decide)
  have XjW:=zu 59 1 [57,63,27] (by decide)
  have XjX:=zs 49 (by decide)
  have XjY:=zu 37 1 [39,33,45] (by decide)
  have XjZ:=zu 53 0 [52,61,37] (by decide)
  have Xka:=zu 26 0 [27,24,18] (by decide)
  have Xkb:=zu 57 0 [56,59,61] (by decide)
  have Xkd:=zl 34 0 [35,32,38,50,2] (by decide)
  have Xke:=zb 5 5 (by decide)
  have Xkf:=zu 57 1 [59,61,41] (by decide)
  have Xkg:=zu 45 1 [44,61,13] (by decide)
  have Xkh:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xki:=zu 35 0 [39,51,3] (by decide)
  have Xkj:=zu 39 0 [37,35,47] (by decide)
  have Xkk:=zu 27 1 [26,25,11] (by decide)
  have Xkn:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xko:=zl 63 1 [62,61,59,55,47] (by decide)
  have Xkp:=zb 20 0 (by decide)
  have Xkq:=zu 37 0 [39,53,5] (by decide)
  have Xkr:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xks:=zu 59 1 [63,51,43] (by decide)
  have Xkt:=zu 33 1 [37,41,49] (by decide)
  have Xku:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xkv:=zl 26 0 [27,24,30,18,58] (by decide)
  have Xkx:=zu 57 0 [59,49,41] (by decide)
  have Xky:=zl 29 0 [28,31,25,21,61] (by decide)
  have Xkz:=zs 45 (by decide)
  have XkB:=zb 6 4 (by decide)
  have XkD:=zu 57 1 [61,49,41] (by decide)
  have XkE:=zl 47 0 [46,45,43,63,15] (by decide)
  have XkF:=zu 61 1 [63,53,45] (by decide)
  have XkG:=zl 35 0 [33,39,43,51,3] (by decide)
  have XkI:=zl 39 0 [38,37,35,55,7] (by decide)
  have XkJ:=zl 54 1 [55,52,50,38,22] (by decide)
  have XkK:=zl 63 1 [62,59,55,47,31] (by decide)
  have XkL:=zl 35 1 [33,39,43,51,3] (by decide)
  have XkM:=zu 51 1 [49,35,19] (by decide)
  have XkN:=zb 20 4 (by decide)
  have XkO:=zl 37 0 [36,39,33,45,53] (by decide)
  have XkQ:=zu 41 0 [45,33,57] (by decide)
  have XkS:=zu 28 1 [30,24,12] (by decide)
  have XkU:=zl 33 1 [32,35,37,49,1] (by decide)
  have XkW:=zb 3 2 (by decide)
  have XkX:=zu 53 1 [52,61,21] (by decide)
  have XkY:=zl 26 0 [24,30,18,10,58] (by decide)
  have XkZ:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xla:=zu 30 1 [31,28,26] (by decide)
  have Xlb:=zu 35 0 [34,33,51] (by decide)
  have Xld:=zb 9 3 (by decide)
  have Xle:=zu 54 0 [55,50,22] (by decide)
  have Xlf:=zu 31 1 [30,23,63] (by decide)
  have Xlg:=zu 35 1 [33,39,3] (by decide)
  have Xlh:=zu 51 0 [49,55,35] (by decide)
  have Xli:=zb 17 3 (by decide)
  have Xlj:=zu 39 1 [38,37,7] (by decide)
  have Xlk:=zu 27 1 [25,31,59] (by decide)
  have Xlm:=zu 59 0 [57,51,27] (by decide)
  have Xln:=zu 33 0 [35,37,1] (by decide)
  have Xlo:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xlp:=zb 23 0 (by decide)
  have Xlq:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xlr:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xlt:=zu 28 1 [24,20,12] (by decide)
  have Xlv:=zb 5 1 (by decide)
  have Xlw:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xly:=zu 35 0 [33,39,51] (by decide)
  have Xlz:=zu 54 0 [52,62,38] (by decide)
  have XlA:=zl 27 0 [26,25,31,19,59] (by decide)
  have XlD:=zu 31 1 [27,15,63] (by decide)
  have XlF:=zu 35 1 [39,43,3] (by decide)
  have XlG:=zl 39 1 [38,37,47,55,7] (by decide)
  have XlH:=zu 55 0 [54,51,23] (by decide)
  have XlI:=zu 27 1 [31,19,59] (by decide)
  have XlK:=zl 59 0 [57,63,51,43,27] (by decide)
  have XlL:=zl 33 0 [32,35,37,49,1] (by decide)
  have XlN:=zb 0 3 (by decide)
  have XlO:=zs 52 (by decide)
  have XlP:=zb 23 5 (by decide)
  have XlQ:=zu 37 0 [39,33,53] (by decide)
  have XlT:=zu 55 0 [51,39,23] (by decide)
  have XlU:=zu 28 0 [29,24,12] (by decide)
  have XlV:=zu 59 1 [57,51,43] (by decide)
  have XlW:=zu 33 1 [35,37,1] (by decide)
  have XlY:=zu 37 1 [39,33,53] (by decide)
  have XlZ:=zu 26 0 [27,18,10] (by decide)
  have Xma:=zu 57 0 [56,59,41] (by decide)
  have Xmd:=zb 6 0 (by decide)
  have Xme:=zu 38 1 [39,36,54] (by decide)
  have Xmf:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xmg:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xmh:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xmj:=zu 61 1 [60,63,53] (by decide)
  have Xml:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xmn:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xmo:=zu 51 1 [50,35,19] (by decide)
  have Xmp:=zu 37 0 [33,45,53] (by decide)
  have Xmr:=zu 59 1 [63,51,27] (by decide)
  have Xms:=zu 33 1 [37,41,1] (by decide)
  have Xmu:=zl 37 1 [36,39,33,53,5] (by decide)
  have Xmv:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xmx:=zu 57 0 [61,49,41] (by decide)
  have Xmy:=zl 29 0 [28,31,25,13,61] (by decide)
  have XmA:=zb 9 0 (by decide)
  have XmB:=zu 54 0 [55,52,62] (by decide)
  have XmC:=zl 26 1 [27,30,18,10,58] (by decide)
  have XmE:=zu 31 1 [30,27,15] (by decide)
  have XmF:=zl 47 0 [46,45,39,63,15] (by decide)
  have XmG:=zu 61 1 [57,53,45] (by decide)
  have XmH:=zu 35 1 [34,33,51] (by decide)
  have XmI:=zb 17 0 (by decide)
  have XmJ:=zl 39 0 [38,35,47,55,7] (by decide)
  have XmK:=zu 27 1 [26,11,59] (by decide)
  have XmM:=zl 63 1 [61,59,55,47,31] (by decide)
  have XmN:=zb 20 5 (by decide)
  have XmO:=zl 37 0 [36,39,33,45,5] (by decide)
  have XmS:=zb 3 4 (by decide)
  have XmT:=zu 26 1 [27,24,30] (by decide)
  have XmU:=zl 57 0 [59,61,49,41,25] (by decide)
  have XmV:=zl 30 1 [31,28,26,22,14] (by decide)
  have XmW:=zu 61 0 [60,57,29] (by decide)
  have XmX:=zu 35 0 [34,33,3] (by decide)
  have XmY:=zb 9 4 (by decide)
  have Xna:=zu 31 1 [30,15,63] (by decide)
  have Xnb:=zu 35 1 [33,43,51] (by decide)
  have Xnc:=zb 17 4 (by decide)
  have Xnd:=zu 39 1 [38,35,7] (by decide)
  have Xne:=zu 55 0 [54,53,39] (by decide)
  have Xnf:=zu 27 1 [25,19,11] (by decide)
  have Xng:=zu 33 0 [35,41,49] (by decide)
  have Xni:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xnj:=zu 37 1 [36,39,33] (by decide)
  have Xnk:=zu 41 1 [43,33,57] (by decide)
  have Xnn:=zb 5 2 (by decide)
  have Xno:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xnp:=zu 26 1 [24,30,18] (by decide)
  have Xnr:=zu 57 1 [56,61,41] (by decide)
  have Xns:=zu 45 1 [44,41,13] (by decide)
  have Xnt:=zl 61 0 [60,63,57,53,29] (by decide)
  have Xnu:=zu 35 0 [33,39,3] (by decide)
  have Xnv:=zb 11 4 (by decide)
  have Xnw:=zu 39 0 [38,35,47] (by decide)
  have Xnx:=zu 54 0 [52,62,22] (by decide)
  have Xny:=zl 27 0 [26,25,19,11,59] (by decide)
  have XnA:=zu 31 1 [23,15,63] (by decide)
  have XnC:=zu 35 1 [39,51,3] (by decide)
  have XnD:=zl 51 0 [50,55,59,35,19] (by decide)
  have XnE:=zb 18 2 (by decide)
  have XnF:=zl 39 1 [38,35,47,55,7] (by decide)
  have XnG:=zu 55 0 [54,39,23] (by decide)
  have XnH:=zu 27 1 [19,11,59] (by decide)
  have XnJ:=zu 59 1 [58,57,63] (by decide)
  have XnK:=zl 33 0 [32,35,41,49,1] (by decide)
  have XnL:=zl 36 1 [37,38,32,52,4] (by decide)
  have XnN:=zb 24 0 (by decide)
  have XnO:=zu 37 0 [39,33,5] (by decide)
  have XnR:=zl 55 0 [54,53,51,63,39] (by decide)
  have XnS:=zu 28 0 [29,20,12] (by decide)
  have XnT:=zu 59 1 [57,51,27] (by decide)
  have XnU:=zu 33 1 [35,41,49] (by decide)
  have XnW:=zu 37 1 [39,45,53] (by decide)
  have XnX:=zu 53 0 [49,61,37] (by decide)
  have XnY:=zu 26 0 [27,18,58] (by decide)
  have XnZ:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xoa:=zu 57 0 [56,61,41] (by decide)
  have Xod:=zb 6 1 (by decide)
  have Xoe:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xof:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xoh:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xoi:=zu 61 1 [60,57,53] (by decide)
  have Xoj:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xok:=zu 39 0 [37,47,55] (by decide)
  have Xol:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xom:=zu 27 1 [26,31,59] (by decide)
  have Xop:=zl 63 1 [62,61,59,47,31] (by decide)
  have Xoq:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xor:=zu 51 1 [49,59,35] (by decide)
  have Xos:=zb 20 2 (by decide)
  have Xot:=zu 37 0 [33,45,5] (by decide)
  have Xou:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xov:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xox:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xoy:=zl 33 1 [32,35,37,41,49] (by decide)
  have XoA:=zb 3 0 (by decide)
  have XoB:=zl 53 0 [55,49,61,37,21] (by decide)
  have XoC:=zl 26 0 [27,24,18,10,58] (by decide)
  have XoD:=zl 57 0 [56,59,61,49,25] (by decide)
  have XoH:=zb 9 1 (by decide)
  have XoI:=zu 54 0 [55,52,38] (by decide)
  have XoK:=zu 31 1 [30,27,63] (by decide)
  have XoL:=zl 47 0 [46,43,39,63,15] (by decide)
  have XoM:=zl 61 1 [60,63,57,53,29] (by decide)
  have XoN:=zu 35 1 [34,51,3] (by decide)
  have XoO:=zb 17 1 (by decide)
  have XoP:=zl 39 0 [37,35,47,55,7] (by decide)
  have XoQ:=zu 27 1 [25,31,19] (by decide)
  have XoS:=zu 59 0 [58,57,51] (by decide)
  have XoT:=zb 0 0 (by decide)
  have XoU:=zl 51 1 [50,49,55,59,35] (by decide)
  have XoV:=zb 22 3 (by decide)
  have XoW:=zl 37 0 [36,39,33,53,5] (by decide)
  have XoY:=zu 28 1 [30,20,12] (by decide)
  have Xpb:=zb 3 5 (by decide)
  have Xpc:=zu 38 0 [39,54,6] (by decide)
  have Xpd:=zu 53 1 [49,61,37] (by decide)
  have Xpe:=zu 26 1 [27,24,18] (by decide)
  have Xpf:=zu 57 1 [56,59,61] (by decide)
  have Xpg:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xph:=zu 61 0 [57,53,29] (by decide)
  have Xpi:=zu 35 0 [34,39,51] (by decide)
  have Xpk:=zu 39 0 [38,37,35] (by decide)
  have Xpl:=zu 31 1 [27,23,15] (by decide)
  have Xpn:=zu 35 1 [33,43,3] (by decide)
  have Xpo:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xpp:=zb 17 5 (by decide)
  have Xpq:=zu 39 1 [37,35,7] (by decide)
  have Xps:=zu 33 0 [37,41,49] (by decide)
  have Xpt:=zb 0 2 (by decide)
  have Xpu:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xpv:=zb 23 2 (by decide)
  have Xpw:=zu 37 1 [36,39,53] (by decide)
  have Xpx:=zu 53 0 [52,55,61] (by decide)
  have XpB:=zb 5 3 (by decide)
  have XpC:=zu 26 1 [24,30,10] (by decide)
  have XpD:=zu 57 1 [56,61,25] (by decide)
  have XpE:=zl 30 1 [28,26,22,14,62] (by decide)
  have XpG:=zu 35 0 [33,43,51] (by decide)
  have XpH:=zu 39 0 [38,35,55] (by decide)
  have XpI:=zu 54 0 [50,62,38] (by decide)
  have XpJ:=zu 27 1 [26,25,31] (by decide)
  have XpK:=zl 31 1 [30,29,27,23,63] (by decide)
  have XpM:=zu 35 1 [43,51,3] (by decide)
  have XpN:=zl 51 0 [49,55,59,35,19] (by decide)
  have XpO:=zl 39 1 [37,35,47,55,7] (by decide)
  have XpP:=zu 55 0 [53,51,39] (by decide)
  have XpR:=zu 59 1 [58,63,51] (by decide)
  have XpS:=zl 33 0 [32,37,41,49,1] (by decide)
  have XpV:=zp true [7,11,61] [] 0 0 (by decide)
  have XpW:=zp true [7,31,55] [] 0 0 (by decide)
  have XpX:=zp true [7,19,31] [] 0 0 (by decide)
  have XpY:=zp true [7,41,59] [] 0 0 (by decide)
  have XpZ:=zp true [7,21,61] [] 0 0 (by decide)
  have Xqa:=zb 31 0 (by decide)
  have Xqb:=zp true [7,59] [32] 0 1 (by decide)
  have Xqc:=zp true [7,26,41] [] 0 0 (by decide)
  have Xqd:=zb 42 2 (by decide)
  have Xqe:=zp true [22,41] [32] 0 1 (by decide)
  have Xqf:=zp true [7,14,26] [] 0 0 (by decide)
  have Xqg:=zp true [7,35,55] [] 0 0 (by decide)
  have Xqh:=zp true [7,19,55] [] 0 0 (by decide)
  have Xqi:=zp true [11,14,35] [] 0 0 (by decide)
  have Xqj:=zp true [7,28] [32] 0 1 (by decide)
  have Xqk:=zb 31 5 (by decide)
  have Xql:=zp true [7,28,31] [] 0 0 (by decide)
  have Xqm:=zb 51 2 (by decide)
  have Xqn:=zp true [7,11,19] [] 0 0 (by decide)
  have Xqo:=zp true [7,14,41] [] 0 0 (by decide)
  have Xqp:=zp true [7,37,55] [] 0 0 (by decide)
  have Xqq:=zb 62 4 (by decide)
  have Xqr:=zp true [7,21,26] [] 0 0 (by decide)
  have Xqs:=zp true [14,28,35] [] 0 0 (by decide)
  have Xqt:=zp true [7,31] [32] 0 1 (by decide)
  have Xqu:=zp true [7,22,55] [] 0 0 (by decide)
  have Xqv:=zb 38 5 (by decide)
  have Xqw:=zp true [11,59] [32] 0 1 (by decide)
  have Xqx:=zp true [7,28,41] [] 0 0 (by decide)
  have Xqy:=zp true [7,11,28] [] 0 0 (by decide)
  have Xqz:=zp true [7,19,21] [] 0 0 (by decide)
  have XqA:=zp true [7,38,55] [] 0 0 (by decide)
  have XqB:=zp true [7,21,38] [] 0 0 (by decide)
  have XqC:=zb 26 2 (by decide)
  have XqD:=zp true [7,26,31] [] 0 0 (by decide)
  have XqE:=zb 41 1 (by decide)
  have XqF:=zp true [14,41] [32] 0 1 (by decide)
  have XqG:=zp true [7,31,35] [] 0 0 (by decide)
  have XqH:=zp true [7,14,19] [] 0 0 (by decide)
  have XqI:=zp true [7,31,59] [] 0 0 (by decide)
  have XqJ:=zp true [7,41,61] [] 0 0 (by decide)
  have XqK:=zp true [7,22] [32] 0 1 (by decide)
  have XqL:=zp true [7,22,26] [] 0 0 (by decide)
  have XqM:=zb 31 1 (by decide)
  have XqN:=zp true [7,26,55] [] 0 0 (by decide)
  have XqO:=zb 44 1 (by decide)
  have XqP:=zp true [41,55] [32] 0 1 (by decide)
  have XqQ:=zp true [7,14,28] [] 0 0 (by decide)
  have XqR:=zp true [7,35,59] [] 0 0 (by decide)
  have XqS:=zb 62 1 (by decide)
  have XqT:=zp true [7,19,59] [] 0 0 (by decide)
  have XqU:=zp true [11,14,55] [] 0 0 (by decide)
  have XqV:=zp true [11,35] [32] 0 1 (by decide)
  have XqW:=zp true [7,28,35] [] 0 0 (by decide)
  have XqX:=zb 55 0 (by decide)
  have XqY:=zp true [7,14,55] [] 0 0 (by decide)
  have XqZ:=zp true [7,37,59] [] 0 0 (by decide)
  have Xra:=zb 62 5 (by decide)
  have Xrb:=zp true [7,21,28] [] 0 0 (by decide)
  have Xrc:=zp true [14,35,55] [] 0 0 (by decide)
  have Xrd:=zp true [7,22,59] [] 0 0 (by decide)
  have Xre:=zb 39 1 (by decide)
  have Xrf:=zp true [14,22] [32] 0 1 (by decide)
  have Xrg:=zp true [7,28,55] [] 0 0 (by decide)
  have Xrh:=zb 59 0 (by decide)
  have Xri:=zp true [7,19,22] [] 0 0 (by decide)
  have Xrj:=zu 17 1 [19,21,49] (by decide)
  have Xrk:=zp true [7,14] [32] 0 1 (by decide)
  have Xrl:=zp true [7,21,41] [] 0 0 (by decide)
  have Xrm:=zb 26 4 (by decide)
  have Xrn:=zp true [7,55] [32] 0 0 (by decide)
  have Xro:=zs 10 (by decide)
  have Xrp:=zp true [7,26,35] [] 0 0 (by decide)
  have Xrq:=zp true [14,55] [32] 0 1 (by decide)
  have Xrr:=zp true [7,11,41] [] 0 0 (by decide)
  have Xrs:=zp true [7,14,21] [] 0 0 (by decide)
  have Xrt:=zp true [7,31,61] [] 0 0 (by decide)
  have Xru:=zb 61 4 (by decide)
  have Xrv:=zp true [7,19,37] [] 0 0 (by decide)
  have Xrw:=zp true [7,55,59] [] 0 0 (by decide)
  have Xrx:=zp true [7,22,28] [] 0 0 (by decide)
  have Xry:=zb 31 2 (by decide)
  have Xrz:=zp true [7,61] [32] 0 1 (by decide)
  have XrA:=zp true [7,26,59] [] 0 0 (by decide)
  have XrB:=zp true [55,59] [32] 0 1 (by decide)
  have XrC:=zp true [7,14,31] [] 0 0 (by decide)
  have XrD:=zp true [7,35,61] [] 0 0 (by decide)
  have XrE:=zb 62 2 (by decide)
  have XrF:=zp true [7,19,61] [] 0 0 (by decide)
  have XrG:=zp true [14,22,35] [] 0 0 (by decide)
  have XrH:=zb 35 2 (by decide)
  have XrI:=zp true [11,41] [32] 0 1 (by decide)
  have XrJ:=zp true [7,28,37] [] 0 0 (by decide)
  have XrK:=zb 55 3 (by decide)
  have XrL:=zp true [7,11,22] [] 0 0 (by decide)
  have XrM:=zp true [7,14,59] [] 0 0 (by decide)
  have XrN:=zp true [7,37,61] [] 0 0 (by decide)
  have XrO:=zp true [7,11] [16] 1 0 (by decide)
  have XrQ:=zp true [7,21,31] [] 0 0 (by decide)
  have XrR:=zp true [14,35,61] [] 0 0 (by decide)
  have XrS:=zp true [7,38] [32] 0 1 (by decide)
  have XrT:=zp true [7,22,61] [] 0 0 (by decide)
  have XrU:=zp true [14,28] [32] 0 1 (by decide)
  have XrV:=zp true [7,28,59] [] 0 0 (by decide)
  have XrW:=zb 59 1 (by decide)
  have XrX:=zp true [7,19,26] [] 0 0 (by decide)
  have XrY:=zp true [7,21,55] [] 0 0 (by decide)
  have XrZ:=zb 28 1 (by decide)
  have Xsa:=zp true [7,55] [32] 0 1 (by decide)
  have Xsb:=zp true [7,26,37] [] 0 0 (by decide)
  have Xsc:=zb 41 4 (by decide)
  have Xsd:=zp true [14,59] [32] 0 1 (by decide)
  have Xse:=zb 61 0 (by decide)
  have Xsf:=zp true [7,11,55] [] 0 0 (by decide)
  have Xsg:=zp true [7,14,22] [] 0 0 (by decide)
  have Xsh:=zp true [7,35,41] [] 0 0 (by decide)
  have Xsi:=zb 62 0 (by decide)
  have Xsj:=zp true [7,19,41] [] 0 0 (by decide)
  have Xsk:=zp true [7,55,61] [] 0 0 (by decide)
  have Xsl:=zb 31 4 (by decide)
  have Xsm:=zp true [11,14] [32] 0 1 (by decide)
  have Xsn:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xso:=zp true [7,26,61] [] 0 0 (by decide)
  have Xsp:=zp true [7,11,14] [] 0 0 (by decide)
  have Xsq:=zp true [7,14,35] [] 0 0 (by decide)
  have Xsr:=zp true [7,37,41] [] 0 0 (by decide)
  have Xss:=zb 62 3 (by decide)
  have Xst:=zp true [7,21,22] [] 0 0 (by decide)
  have Xsu:=zp true [14,26,35] [] 0 0 (by decide)
  have Xsv:=zp true [7,22,41] [] 0 0 (by decide)
  have Xsw:=zb 38 3 (by decide)
  have Xsx:=zp true [11,55] [32] 0 1 (by decide)
  have Xsy:=zc 9 (by decide)
  have Xsz:=zp true [7,11,26] [] 0 0 (by decide)
  have XsA:=zp true [7,14,61] [] 0 0 (by decide)
  have XsB:=zp true [7,11] [32] 0 1 (by decide)
  have XsC:=zp true [7,21,37] [] 0 0 (by decide)
  have XsD:=zp false [6,30,54] [] 0 0 (by decide)
  have XsE:=zp true [7,26,28] [] 0 0 (by decide)
  have XsF:=zb 41 0 (by decide)
  have XsG:=zp true [14,31] [32] 0 1 (by decide)
  have XsH:=zp true [7,28,61] [] 0 0 (by decide)
  have XsI:=zb 59 2 (by decide)
  have XsJ:=zp true [7,11,37] [] 0 0 (by decide)
  have XsK:=zp true [7,19,28] [] 0 0 (by decide)
  have XsL:=zp true [7,41,55] [] 0 0 (by decide)
  have XsM:=zp true [7,21,59] [] 0 0 (by decide)
  have XsN:=zb 29 1 (by decide)
  have XsO:=zp true [14,61] [32] 0 1 (by decide)
  have XsP:=zp true [7,31,41] [] 0 0 (by decide)
  have XsQ:=zb 61 1 (by decide)
  have XsR:=zp true [7,11,59] [] 0 0 (by decide)
  have XsT:=zl 3 0 [2,1,11,19,35] (by decide)
  have XsU:=zl 24 1 [26,28,16,8,56] (by decide)
  have XsV:=zl 7 1 [6,5,3,23,39] (by decide)
  have XsW:=zl 20 1 [22,16,28,4,52] (by decide)
  have XsX:=zl 3 1 [2,1,7,19,35] (by decide)
  have XsY:=zu 9 1 [8,11,25] (by decide)
  have XsZ:=zs 17 (by decide)
  have Xtb:=zu 22 0 [23,6,54] (by decide)
  have Xtc:=zl 5 0 [4,7,1,13,21] (by decide)
  have Xtd:=zl 23 1 [22,21,19,31,55] (by decide)
  have Xte:=zu 6 1 [7,2,38] (by decide)
  have Xtf:=zu 11 1 [9,15,43] (by decide)
  have Xth:=zl 20 0 [21,22,16,28,4] (by decide)
  have Xti:=zu 3 1 [2,7,35] (by decide)
  have Xtj:=zu 25 1 [24,17,9] (by decide)
  have Xtl:=zu 15 1 [13,11,7] (by decide)
  have Xtm:=zu 21 1 [23,17,53] (by decide)
  have Xtn:=zu 9 1 [11,13,41] (by decide)
  have Xto:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xtp:=zu 22 0 [18,6,54] (by decide)
  have Xtq:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xts:=zu 19 1 [17,23,27] (by decide)
  have Xtt:=zu 3 1 [1,7,35] (by decide)
  have Xtu:=zu 25 1 [27,17,57] (by decide)
  have Xty:=zu 9 1 [13,1,41] (by decide)
  have Xtz:=zs 2 (by decide)
  have XtA:=zl 23 0 [22,21,19,31,7] (by decide)
  have XtB:=zu 11 0 [9,3,27] (by decide)
  have XtD:=zu 7 1 [6,3,39] (by decide)
  have XtE:=zu 19 1 [17,27,51] (by decide)
  have XtG:=zl 20 1 [21,22,16,28,4] (by decide)
  have XtH:=zu 3 1 [7,19,35] (by decide)
  have XtJ:=zu 22 0 [23,20,6] (by decide)
  have XtL:=zl 23 0 [21,19,31,7,55] (by decide)
  have XtM:=zl 6 0 [7,4,2,14,22] (by decide)
  have XtN:=zl 11 0 [10,9,3,27,43] (by decide)
  have XtO:=zu 19 1 [18,17,27] (by decide)
  have XtP:=zu 3 0 [1,11,35] (by decide)
  have XtQ:=zu 24 1 [25,28,8] (by decide)
  have XtR:=zu 7 1 [3,15,23] (by decide)
  have XtS:=zu 19 1 [23,3,51] (by decide)
  have XtU:=zl 19 1 [18,23,27,3,51] (by decide)
  have XtV:=zl 3 0 [2,7,11,19,35] (by decide)
  have XtW:=zu 25 1 [24,27,17] (by decide)
  have XtX:=zs 8 (by decide)
  have XtZ:=zu 21 1 [20,23,17] (by decide)
  have Xua:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xub:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xud:=zu 22 0 [20,18,6] (by decide)
  have Xue:=zl 5 0 [4,7,1,13,37] (by decide)
  have Xug:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xui:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xuj:=zu 11 1 [15,3,27] (by decide)
  have Xul:=zl 20 0 [21,22,16,28,52] (by decide)
  have Xum:=zu 3 1 [2,11,19] (by decide)
  have Xun:=zu 25 1 [24,17,57] (by decide)
  have Xup:=zu 15 1 [13,11,31] (by decide)
  have Xur:=zu 9 1 [11,1,25] (by decide)
  have Xus:=zl 22 0 [23,20,30,6,54] (by decide)
  have Xut:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xuu:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xuv:=zu 3 1 [1,11,19] (by decide)
  have Xuw:=zu 25 1 [27,9,57] (by decide)
  have Xuz:=zl 23 0 [22,21,19,31,55] (by decide)
  have XuA:=zu 6 0 [2,14,22] (by decide)
  have XuB:=zu 11 0 [3,27,43] (by decide)
  have XuC:=zl 18 1 [19,16,26,2,50] (by decide)
  have XuD:=zl 2 1 [3,6,10,18,34] (by decide)
  have XuE:=zu 7 1 [6,15,23] (by decide)
  have XuF:=zu 19 1 [17,3,51] (by decide)
  have XuH:=zl 20 1 [21,22,16,28,52] (by decide)
  have XuI:=zu 3 1 [11,19,35] (by decide)
  have XuJ:=zl 9 0 [8,11,13,1,25] (by decide)
  have XuM:=zu 18 0 [22,26,50] (by decide)
  have XuO:=zu 23 1 [21,19,31] (by decide)
  have XuP:=zl 6 0 [7,4,2,14,38] (by decide)
  have XuQ:=zu 19 1 [18,17,3] (by decide)
  have XuR:=zl 3 0 [2,1,7,11,19] (by decide)
  have XuS:=zu 7 1 [3,15,39] (by decide)
  have XuT:=zu 13 1 [15,9,45] (by decide)
  have XuU:=zu 19 1 [27,3,51] (by decide)
  have XuW:=zl 19 1 [17,23,27,3,51] (by decide)
  have XuX:=zl 3 0 [1,7,11,19,35] (by decide)
  have XuY:=zu 25 1 [24,27,9] (by decide)
  have Xva:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xvb:=zu 9 1 [8,13,41] (by decide)
  have Xvc:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xve:=zu 22 0 [20,18,54] (by decide)
  have Xvf:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xvh:=zl 18 0 [16,22,26,2,50] (by decide)
  have Xvj:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xvk:=zl 11 1 [10,9,3,27,43] (by decide)
  have Xvl:=zu 19 1 [18,27,51] (by decide)
  have Xvn:=zu 3 1 [2,11,35] (by decide)
  have Xvo:=zu 25 1 [24,9,57] (by decide)
  have Xvq:=zu 15 1 [13,7,31] (by decide)
  have Xvr:=zs 1 (by decide)
  have Xvs:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xvu:=zu 9 1 [11,25,41] (by decide)
  have Xvv:=zu 17 1 [19,21,1] (by decide)
  have Xvx:=zs 11 (by decide)
  have Xvy:=zl 18 1 [19,16,22,26,2] (by decide)
  have XvA:=zu 7 1 [6,3,15] (by decide)
  have XvB:=zu 20 1 [21,4,52] (by decide)
  have XvC:=zu 3 1 [1,11,35] (by decide)
  have XvE:=zl 21 1 [23,17,29,5,53] (by decide)
  have XvF:=zu 9 1 [1,25,41] (by decide)
  have XvG:=zu 6 0 [2,14,38] (by decide)
  have XvH:=zl 18 1 [16,22,26,2,50] (by decide)
  have XvI:=zu 7 1 [6,15,39] (by decide)
  have XvJ:=zl 9 0 [8,13,1,25,41] (by decide)
  have XvN:=zl 18 0 [19,16,22,26,2] (by decide)
  have XvP:=zu 23 1 [21,19,7] (by decide)
  have XvQ:=zl 6 0 [7,4,2,22,38] (by decide)
  have XvR:=zu 11 1 [10,9,3] (by decide)
  have XvS:=zu 19 1 [18,17,51] (by decide)
  have XvT:=zl 3 0 [2,1,7,11,35] (by decide)
  have XvU:=zu 24 1 [25,8,56] (by decide)
  have XvV:=zu 7 1 [3,23,39] (by decide)
  have XvW:=zl 19 1 [18,17,23,27,3] (by decide)
  have XvY:=zu 3 1 [2,7,19] (by decide)
  have XvZ:=zu 25 1 [24,27,57] (by decide)
  have Xwa:=zl 14 0 [12,10,6,30,46] (by decide)
  have Xwb:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xwc:=zu 9 1 [11,13,25] (by decide)
  have Xwd:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xwe:=zu 22 0 [20,6,54] (by decide)
  have Xwf:=zl 5 0 [4,7,13,21,37] (by decide)
  have Xwi:=zu 19 1 [18,3,51] (by decide)
  have Xwk:=zu 3 1 [1,7,19] (by decide)
  have Xwl:=zu 25 1 [27,17,9] (by decide)
  have Xwn:=zl 15 1 [14,11,7,31,47] (by decide)
  have Xwp:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xwr:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xws:=zu 6 0 [4,14,22] (by decide)
  have Xwt:=zu 11 0 [10,9,3] (by decide)
  have Xwu:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xww:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xwx:=zu 7 1 [6,3,23] (by decide)
  have Xwy:=zu 19 1 [17,27,3] (by decide)
  have XwA:=zu 3 1 [7,11,35] (by decide)
  have XwC:=zu 22 0 [23,20,18] (by decide)
  have XwD:=zl 17 1 [16,19,21,1,49] (by decide)
  have XwF:=zl 23 0 [22,21,31,7,55] (by decide)
  have XwG:=zu 3 0 [2,11,35] (by decide)
  have XwH:=zu 7 1 [6,23,39] (by decide)
  have XwJ:=zl 20 1 [21,16,28,4,52] (by decide)
  have XwK:=zl 9 0 [11,13,1,25,41] (by decide)
  have XwM:=zu 22 0 [23,18,54] (by decide)
  have XwO:=zl 18 0 [19,16,22,26,50] (by decide)
  have XwP:=zu 23 1 [21,31,7] (by decide)
  have XwQ:=zu 6 1 [7,4,38] (by decide)
  have XwR:=zu 11 1 [9,15,3] (by decide)
  have XwS:=zu 19 1 [18,23,27] (by decide)
  have XwT:=zu 24 1 [26,28,56] (by decide)
  have XwU:=zu 7 1 [15,23,39] (by decide)
  have XwV:=zl 19 1 [18,17,23,27,51] (by decide)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u14 := (R u78 (zs 13 (by decide)) 78)
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xab:=bk109.1.1.2.1.2
  have Xaf:=bk107.1.2.1.2.1.1
  have Xah:=bk107.1.2.2.2.1.2
  have Xam:=bk107.1.1.2.1.2.2
  have Xan:=bk107.1.2.1.2.2.2
  have Xar:=bk65.2.1.2.2.1.1
  have Xau:=bk43.2.1.2.2.1.1
  have Xay:=bk43.1.2.1.2.2.1
  have XaB:=bk43.2.2.1.1.1
  have XaD:=bk109.1.1.2.2.2.2
  have XaH:=bk107.1.2.1.2.1.2
  have XaJ:=bk107.2.1.1.1.1
  have XaR:=bk107.1.1.2.2.2.2
  have XaS:=bk107.1.2.1.2.2.1
  have XaX:=bk65.2.1.2.2.1.2
  have Xba:=bk43.2.1.2.1.1
  have Xbd:=bk43.1.2.1.1.2.1
  have Xbf:=bk43.2.1.1.2.1.2
  have Xbh:=bk45.1.1.2.2.1
  have Xbj:=bk109.1.1.2.2.2.1
  have Xbo:=bk43.1.1.2.1.2.2
  have Xbp:=bk107.1.2.2.2.1.1
  have Xbu:=bk107.1.1.2.2.2.1
  have Xbz:=bk65.2.1.2.2.2.1
  have XbA:=bk43.1.2.2.2.1.1
  have XbC:=bk43.2.1.1.2.2.2
  have XbG:=bk107.1.2.1.1.2.1
  have XbK:=bk109.1.1.2.1.1
  have XbL:=bk107.2.1.2.2.1.1
  have XbS:=bk107.1.2.2.1.2.1
  have XbW:=bk1.2.1.2.2.1.2
  have XbZ:=bk43.2.1.2.1.2.1
  have Xce:=bk43.1.2.1.2.2.2
  have Xch:=bk43.2.1.1.2.2.1
  have Xcl:=bk107.1.2.1.1.2.2
  have Xcn:=bk107.1.2.2.2.2.1
  have Xcp:=bk109.1.1.2.2.1
  have Xde:=bk1.2.1.1.1.2.2
  have Xdk:=bk43.2.2.2.1.2.1
  have Xdl:=bk43.1.1.1.2.2.1
  have Xdo:=bk65.1.1.2.1.1
  have Xdp:=bk45.1.2.1.2.2.1
  have Xdu:=bk49.1.1.1.2.1
  have Xdz:=bk113.1.2.1.2.2.2
  have XdA:=bk107.2.2.2.1.2.1
  have XdD:=bk45.2.2.2.2.1.2
  have XdF:=bk109.1.2.1.2.2.2
  have XdG:=bk65.1.2.2.2.1.2
  have XdK:=bk113.1.1.1.2.2.2
  have XdR:=bk45.1.1.1.2.2.2
  have XdS:=bk49.2.2.1.2.1
  have XdT:=bk109.2.2.1.2.2.1
  have XdU:=bk65.1.2.2.2.1.1
  have XdZ:=bk65.2.2.2.1.1
  have Xea:=bk113.1.1.2.1.2.1
  have Xee:=bk113.2.1.2.2.1
  have Xeh:=bk113.2.2.1.1.1
  have Xej:=bk65.1.1.1.1.2.1
  have Xek:=bk107.2.1.1.2.2.2
  have Xeo:=bk65.2.1.2.1.2.2
  have Xet:=bk49.1.2.1.2.1
  have Xeu:=bk43.2.2.2.2.2.1
  have Xev:=bk107.1.1.2.1.2.1
  have Xey:=bk65.1.1.2.2.1.1
  have Xez:=bk45.1.2.1.2.1
  have XeA:=bk1.1.2.2.2.2.1
  have XeE:=bk49.1.1.1.2.2.1
  have XeI:=bk1.2.2.2.2.1.2
  have XeJ:=bk113.1.2.2.2.2.1
  have XeK:=bk107.2.2.1.2.2.2
  have XeN:=bk109.2.2.2.1.2.1
  have XeO:=bk1.1.2.1.2.2.1
  have XeP:=bk109.1.2.2.1.1
  have XeQ:=bk65.1.2.2.2.2.1
  have XeT:=bk1.2.2.1.1.1
  have XeU:=bk113.1.1.1.1.2.2
  have XeZ:=bk49.2.1.1.2.2.2
  have Xfb:=bk45.1.1.1.2.2.1
  have Xfc:=bk113.2.2.1.2.1
  have Xfd:=bk109.2.2.1.2.1
  have Xfe:=bk1.2.1.2.1.2.2
  have Xff:=bk45.2.1.2.2.1
  have Xfj:=bk113.1.2.1.1.1
  have Xfl:=bk113.2.1.2.1.2.1
  have Xfn:=bk109.1.1.1.2.2.2
  have Xfo:=bk113.2.2.1.2.2.1
  have Xfq:=bk65.1.1.1.2.1
  have Xfr:=bk45.1.2.2.1.2.2
  have Xfv:=bk65.2.1.1.2.1.1
  have XfA:=bk113.1.2.2.1.1
  have XfB:=bk107.2.2.2.2.1.1
  have XfC:=bk107.1.1.1.2.2.2
  have XfE:=bk45.2.2.2.2.1.1
  have XfF:=bk65.1.1.2.2.1.2
  have XfG:=bk45.2.1.1.2.2.2
  have XfH:=bk1.1.2.2.2.2.2
  have XfL:=bk113.1.1.1.2.1
  have XfQ:=bk113.1.2.2.2.1
  have XfR:=bk107.2.2.1.2.2.1
  have XfU:=bk109.2.2.2.1.1
  have XfV:=bk65.1.2.1.2.1.1
  have XfW:=bk109.1.2.1.2.1
  have XfX:=bk65.1.2.2.2.2.2
  have Xga:=bk113.1.1.2.1.2.2
  have Xgf:=bk49.2.1.1.1.1
  have Xgi:=bk113.2.2.1.1.2.2
  have Xgj:=bk1.2.1.2.1.1
  have Xgk:=bk45.2.1.2.2.2.1
  have Xgp:=bk113.1.1.2.2.2.2
  have Xgr:=bk43.1.1.1.1.1
  have Xgs:=bk113.2.1.2.1.1
  have Xgu:=bk109.1.1.1.2.2.1
  have Xgx:=bk65.1.1.2.1.2.1
  have Xgy:=bk45.1.2.1.2.2.2
  have XgC:=bk65.2.1.1.2.1.2
  have XgE:=bk49.2.2.2.1.1
  have XgH:=bk113.1.2.2.1.2.1
  have XgI:=bk107.2.2.2.1.2.2
  have XgK:=bk45.2.2.2.1.1
  have XgL:=bk65.1.2.1.1.1
  have XgN:=bk1.2.1.1.1.1
  have XgQ:=bk113.1.1.1.2.2.1
  have XgV:=bk113.1.2.2.1.2.2
  have XgY:=bk109.2.2.1.2.2.2
  have XgZ:=bk65.1.2.2.1.2.2
  have Xha:=bk109.2.1.2.1.1
  have Xhb:=bk65.2.1.1.1.1
  have Xhd:=bk65.2.2.1.2.2.2
  have Xhe:=bk113.1.1.2.2.1
  have Xhj:=bk113.2.1.2.1.2.2
  have Xhm:=bk113.2.2.1.1.2.1
  have Xho:=bk1.2.1.1.2.1.2
  have Xhp:=bk45.2.1.2.1.2.1
  have Xhu:=bk113.1.2.1.1.2.2
  have Xhv:=bk43.2.2.2.2.1.2
  have Xhw:=bk43.1.1.1.1.2.2
  have Xhx:=bk113.2.1.1.1.2.2
  have XhM:=bk107.2.1.2.1.2.2
  have XhQ:=bk43.1.1.2.2.2.1
  have XhT:=bk107.2.1.2.2.2.1
  have XhV:=bk49.2.1.2.2.2.2
  have Xic:=bk109.1.2.1.2.2.1
  have Xid:=bk43.1.1.2.2.2.2
  have Xin:=bk43.2.2.1.2.2.1
  have Xip:=bk49.1.2.1.1.2.1
  have Xiw:=bk49.1.2.1.2.2.1
  have XiC:=bk107.1.1.2.2.1.1
  have XiD:=bk113.1.2.2.2.2.2
  have XiG:=bk107.1.2.2.1.1
  have XiK:=bk113.2.1.1.2.2.2
  have XiQ:=bk113.2.2.2.1.1
  have XiT:=bk109.1.2.2.2.1
  have XiV:=bk49.1.2.2.1.2.1
  have XiY:=bk43.1.2.2.1.1
  have Xjb:=bk45.2.2.1.1.2.2
  have Xjc:=bk49.2.1.2.1.2.2
  have Xjg:=bk49.1.1.1.1.2.2
  have Xjm:=bk45.1.1.2.2.2.1
  have Xjq:=bk113.2.1.2.2.2.1
  have Xjs:=bk109.2.1.1.2.2.2
  have Xjz:=bk109.2.1.2.2.1
  have XjC:=bk49.2.1.1.2.2.1
  have XjG:=bk43.2.2.2.1.1
  have XjI:=bk49.1.1.2.1.2.1
  have XjP:=bk107.2.2.1.1.1
  have Xkc:=bk45.2.2.2.2.2.2
  have Xkl:=bk43.2.1.2.2.2.1
  have Xkm:=bk1.2.1.2.2.1.1
  have Xkw:=bk43.1.2.2.2.1.2
  have XkA:=bk113.1.2.1.2.1
  have XkC:=bk107.2.1.1.1.2.2
  have XkH:=bk113.2.1.1.1.2.1
  have XkP:=bk113.2.2.1.2.2.2
  have XkR:=bk49.2.2.2.1.2.1
  have XkT:=bk109.2.1.1.1.1
  have XkV:=bk49.1.2.2.2.2.2
  have Xlc:=bk49.2.1.2.1.1
  have Xll:=bk107.2.1.2.1.1
  have Xls:=bk113.2.2.2.1.2.1
  have Xlu:=bk109.2.1.1.1.2
  have Xlx:=bk109.2.1.2.2.2.1
  have XlB:=bk43.2.1.2.1.2.2
  have XlC:=bk43.2.2.1.2.2.2
  have XlE:=bk49.1.1.2.1.2.2
  have XlJ:=bk45.1.2.2.2.2.1
  have XlM:=bk113.1.1.2.2.2.1
  have XlR:=bk49.2.1.2.2.2.1
  have XlS:=bk43.1.2.1.2.1.1
  have XlX:=bk49.1.2.1.2.2.2
  have Xmb:=bk109.1.2.1.1.2
  have Xmc:=bk45.2.2.2.2.2.1
  have Xmi:=bk107.2.2.1.1.2.2
  have Xmk:=bk113.2.1.1.2.2.1
  have Xmm:=bk43.2.1.2.2.2.2
  have Xmq:=bk109.1.2.2.2.2.2
  have Xmt:=bk49.1.2.2.2.1
  have Xmw:=bk43.2.1.1.1.1
  have Xmz:=bk45.2.2.1.1.2.1
  have XmD:=bk107.2.1.1.2.1.1
  have XmL:=bk113.1.1.1.1.2.1
  have XmP:=bk49.2.2.2.1.2.2
  have XmQ:=bk109.1.2.2.1.2
  have XmR:=bk49.1.2.2.2.2.1
  have XmZ:=bk107.2.1.1.2.1.2
  have Xnh:=bk113.1.1.2.1.1
  have Xnl:=bk113.2.2.2.2.2.2
  have Xnm:=bk43.1.1.2.2.1.2
  have Xnq:=bk107.1.2.2.2.2.2
  have Xnz:=bk43.2.2.2.2.2.2
  have XnB:=bk49.1.1.2.1.1
  have XnI:=bk45.1.2.2.2.1
  have XnM:=bk49.2.2.1.1.2.2
  have XnP:=bk49.2.1.2.2.1
  have XnQ:=bk43.1.2.1.2.1.2
  have XnV:=bk49.1.2.2.1.1
  have Xob:=bk107.1.1.2.2.1.2
  have Xoc:=bk113.2.1.1.1.1
  have Xog:=bk107.1.2.2.1.2.2
  have Xon:=bk43.2.1.2.2.1.2
  have Xoo:=bk1.2.1.2.2.2.1
  have Xow:=bk109.1.2.2.2.2.1
  have Xoz:=bk49.1.2.2.1.2.2
  have XoE:=bk45.2.2.1.1.1
  have XoF:=bk107.1.2.1.1.1
  have XoG:=bk49.2.1.2.1.2.1
  have XoJ:=bk107.2.1.1.1.2.1
  have XoR:=bk107.2.1.2.1.2.1
  have XoX:=bk113.2.1.2.2.2.2
  have XoZ:=bk109.2.1.1.2.1
  have Xpa:=bk49.1.2.1.1.2.2
  have Xpj:=bk49.2.1.1.1.2.1
  have Xpm:=bk49.1.1.1.1.1
  have Xpr:=bk107.2.1.1.2.2.1
  have Xpy:=bk45.2.2.2.1.2.2
  have Xpz:=bk43.1.1.2.2.1.1
  have XpA:=bk113.1.2.1.2.2.1
  have XpF:=bk109.2.1.2.1.2
  have XpL:=bk49.1.1.2.2.2.2
  have XpQ:=bk45.2.1.1.1.1
  have XpT:=bk113.1.2.1.1.2.1
  have XpU:=bk49.2.2.1.1.1
  by_cases h112 : (∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
    have u76 := (R u112 (R u80 (R u78 (zu 15 1 [13,11,47] (by decide)) 78) 80) 112)
    have u72 := (R u112 (R u80 (R u78 (zu 15 1 [13,7,47] (by decide)) 78) 80) 112)
    have u96 := (R u112 (R u80 (R u78 (zu 15 1 [13,31,47] (by decide)) 78) 80) 112)
    have u110 := (R u112 (R u109 (R u78 (zu 45 1 [44,47,13] (by decide)) 78) 109) 112)
    have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
    have u48 := (R u112 (zs 47 (by decide)) 112)
    have good : Claims4 f s10742 := ⟨⟨⟨⟨⟨(R u1 Xda 1),(R u112 bk107.2.1.2.2.2.2 112),(R (R (R XpV u8 8) u72 72) u76 76),(R u1 Xda 1)⟩,⟨(R (R (R u78 (R Xdb u70 70) 78) u94 94) u110 110),Xdc,(R (R (R (R XpW u8 8) u72 72) u96 96) u120 120),(R (R (R u78 (R Xdb u70 70) 78) u94 94) u110 110)⟩,⟨(R (R u90 Xaa 90) u94 94),(R (R Xdd u94 94) u110 110),(R (R u90 Xaa 90) u94 94),(R (R u90 Xaa 90) u94 94)⟩,⟨Xab,Xcq,Xab,Xab⟩⟩,⟨⟨Xde,(R u112 (R u80 (zu 47 1 [43,39,15] (by decide)) 80) 112),(R (R (R (R XpX u8 8) u20 20) u72 72) u96 96),Xde⟩,⟨(R u90 Xdf 90),(R Xdg u64 64),(R (R XpY u8 8) u72 72),(R u90 Xdf 90)⟩,⟨(R u90 Xac 90),Xdh,(R u90 Xac 90),(R u90 Xac 90)⟩,⟨(R Xad u111 111),(R (R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72) u87 87),(R Xad u111 111),(R Xad u111 111)⟩⟩,⟨⟨Xdi,(R u113 Xdj 113),(R (R (R XpZ u8 8) u22 22) u72 72),Xdi⟩,⟨XhF,Xdk,XhF,XhF⟩,⟨(R (R (R (R Xae u79 79) u87 87) u96 96) u127 127),Xqa,(R (R (R (R Xae u79 79) u87 87) u96 96) u127 127),(R (R (R (R Xae u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u109 Xaf 109),(R (R Xqb u8 8) u72 72),(R u109 Xaf 109),(R u109 Xaf 109)⟩⟩,⟨⟨Xdl,Xdm,(R (R Xqc u8 8) u72 72),Xdl⟩,⟨Xcr,Xdn,Xcr,Xcr⟩,⟨Xag,Xqd,Xag,Xag⟩,⟨Xah,(R Xqe u87 87),Xah,Xah⟩⟩⟩,⟨⟨⟨Xdo,Xdp,(R (R (R Xqf u8 8) u72 72) u79 79),Xdo⟩,⟨(R (R (R Xdq u16 16) u31 31) u47 47),(R Xdr u120 120),(R (R (R Xqg u8 8) u72 72) u120 120),(R (R (R Xdq u16 16) u31 31) u47 47)⟩,⟨XhG,(R (R u63 (R (R Xds u31 31) u47 47) 63) u64 64),XhG,XhG⟩,⟨(R XhH u110 110),Xcs,(R XhH u110 110),(R XhH u110 110)⟩⟩,⟨⟨Xdt,Xdu,(R (R (R (R Xqh u8 8) u20 20) u72 72) u120 120),Xdt⟩,⟨Xdv,Xdw,(R (R Xqi u76 76) u79 79),Xdv⟩,⟨Xai,Xdx,Xai,Xai⟩,⟨(R Xaj u111 111),(R (R Xqj u8 8) u72 72),(R Xaj u111 111),(R Xaj u111 111)⟩⟩,⟨⟨(R (R Xdy u79 79) u87 87),Xdz,(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R (R Xdy u79 79) u87 87)⟩,⟨Xct,XdA,Xct,Xct⟩,⟨(R (R (R Xak u16 16) u31 31) u64 64),Xqk,(R (R (R Xak u16 16) u31 31) u64 64),(R (R (R Xak u16 16) u31 31) u64 64)⟩,⟨Xal,(R (R (zp true [11,19] [32] 0 1 (by decide)) u20 20) u76 76),Xal,Xal⟩⟩,⟨⟨(R XdB u16 16),XdC,(R (R (R Xql u8 8) u72 72) u96 96),(R XdB u16 16)⟩,⟨Xcu,(R u63 XdD 63),Xcu,Xcu⟩,⟨Xam,Xqm,Xam,Xam⟩,⟨Xan,(R (R (R (R Xqn u8 8) u20 20) u72 72) u76 76),Xan,Xan⟩⟩⟩,⟨⟨⟨(R u65 XdE 65),XdF,(R (R (R Xqo u8 8) u72 72) u79 79),(R u65 XdE 65)⟩,⟨(R u113 XdG 113),XdH,(R (R (R Xqp u8 8) u72 72) u120 120),(R u113 XdG 113)⟩,⟨Xao,(R (R (R XdI u96 96) u120 120) u127 127),Xao,Xao⟩,⟨Xap,Xqq,Xap,Xap⟩⟩,⟨⟨XdJ,XdK,(R (R (R Xqr u8 8) u22 22) u72 72),XdJ⟩,⟨XdL,(R u90 XdM 90),(R Xqs u79 79),XdL⟩,⟨Xaq,XdN,Xaq,Xaq⟩,⟨(R (R XhI u8 8) u48 48),(R (R (R Xqt u8 8) u72 72) u96 96),(R (R XhI u8 8) u48 48),(R (R XhI u8 8) u48 48)⟩⟩,⟨⟨XdO,XdP,(R (R (R (R Xqu u8 8) u72 72) u87 87) u120 120),XdO⟩,⟨Xcv,XdQ,Xcv,Xcv⟩,⟨(R u113 Xar 113),Xqv,(R u113 Xar 113),(R u113 Xar 113)⟩,⟨(R Xas u110 110),(R Xqw u76 76),(R Xas u110 110),(R Xas u110 110)⟩⟩,⟨⟨XdR,XdS,(R (R Xqx u8 8) u72 72),XdR⟩,⟨(R u90 Xcw 90),XdT,(R u90 Xcw 90),(R u90 Xcw 90)⟩,⟨Xat,Xcx,Xat,Xat⟩,⟨Xau,(R (R (R Xqy u8 8) u72 72) u76 76),Xau,Xau⟩⟩⟩,⟨⟨⟨XdU,(R (R (R u109 XdV 109) u110 110) u111 111),(R (R (R (R Xqz u8 8) u20 20) u22 22) u72 72),XdU⟩,⟨(R u90 XdW 90),(R (R (R XdX u87 87) u120 120) u127 127),(R (R (R XqA u8 8) u72 72) u120 120),(R u90 XdW 90)⟩,⟨Xav,XdY,Xav,Xav⟩,⟨XhJ,(R (R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72) u79 79),XhJ,XhJ⟩⟩,⟨⟨XdZ,Xea,(R (R (R XqB u8 8) u22 22) u72 72),XdZ⟩,⟨Xeb,(R u90 Xec 90),(zp false [17,20,24] [] 0 0 (by decide)),Xeb⟩,⟨(R Xaw u94 94),XqC,(R Xaw u94 94),(R Xaw u94 94)⟩,⟨(R u112 XhK 112),(R (R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72) u120 120),(R u112 XhK 112),(R u112 XhK 112)⟩⟩,⟨⟨(R u90 (R u78 Xed 78) 90),Xee,(R (R (R XqD u8 8) u72 72) u96 96),(R u90 (R u78 Xed 78) 90)⟩,⟨(R (R Xcy u70 70) u94 94),Xef,(R (R Xcy u70 70) u94 94),(R (R Xcy u70 70) u94 94)⟩,⟨Xax,XqE,Xax,Xax⟩,⟨Xay,(R XqF u79 79),Xay,Xay⟩⟩,⟨⟨(R u109 (R u78 Xeg 78) 109),Xeh,(R (R (R XqG u8 8) u72 72) u96 96),(R u109 (R u78 Xeg 78) 109)⟩,⟨(R (R u90 Xaz 90) u94 94),(R Xei u64 64),(R (R u90 Xaz 90) u94 94),(R (R u90 Xaz 90) u94 94)⟩,⟨XaA,Xcz,XaA,XaA⟩,⟨XaB,(R (R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72) u76 76),XaB,XaB⟩⟩⟩⟩,⟨⟨⟨⟨Xej,Xek,(R (R (R (R XqH u8 8) u20 20) u72 72) u79 79),Xej⟩,⟨(R (R Xel u16 16) u47 47),Xem,(R (R (R XqI u8 8) u72 72) u96 96),(R (R Xel u16 16) u47 47)⟩,⟨XaC,(R (R Xen u94 94) u110 110),XaC,XaC⟩,⟨XaD,(zb 61 2 (by decide)),XaD,XaD⟩⟩,⟨⟨Xeo,(R u112 (R u80 (zu 47 1 [43,63,15] (by decide)) 80) 112),(R (R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u20 20) u72 72),Xeo⟩,⟨(R u90 Xep 90),(R Xeq u64 64),(R (R XqJ u8 8) u72 72),(R u90 Xep 90)⟩,⟨XaE,Xer,XaE,XaE⟩,⟨(R XaF u111 111),(R (R (R XqK u8 8) u72 72) u87 87),(R XaF u111 111),(R XaF u111 111)⟩⟩,⟨⟨(R (R (R Xes u72 72) u79 79) u87 87),Xet,(R (R (R XqL u8 8) u72 72) u87 87),(R (R (R Xes u72 72) u79 79) u87 87)⟩,⟨XcA,(R u63 Xeu 63),XcA,XcA⟩,⟨(R (R (R (R XaG u79 79) u87 87) u96 96) u127 127),XqM,(R (R (R (R XaG u79 79) u87 87) u96 96) u127 127),(R (R (R (R XaG u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u109 XaH 109),(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),(R u109 XaH 109),(R u109 XaH 109)⟩⟩,⟨⟨Xev,Xew,(R (R (R XqN u8 8) u72 72) u120 120),Xev⟩,⟨(R (R (R XcB u8 8) u20 20) u22 22),Xex,(R (R (R XcB u8 8) u20 20) u22 22),(R (R (R XcB u8 8) u20 20) u22 22)⟩,⟨XaI,XqO,XaI,XaI⟩,⟨XaJ,(R XqP u120 120),XaJ,XaJ⟩⟩⟩,⟨⟨⟨Xey,Xez,(R (R (R XqQ u8 8) u72 72) u79 79),Xey⟩,⟨(R u49 XeA 49),XeB,(R (R XqR u8 8) u72 72),(R u49 XeA 49)⟩,⟨XaK,(R (R u63 (R (R XeC u31 31) u47 47) 63) u64 64),XaK,XaK⟩,⟨(R (R XaL u70 70) u110 110),XqS,(R (R XaL u70 70) u110 110),(R (R XaL u70 70) u110 110)⟩⟩,⟨⟨(R (R XeD u8 8) u20 20),XeE,(R (R (R XqT u8 8) u20 20) u72 72),(R (R XeD u8 8) u20 20)⟩,⟨XeF,XeG,(R (R (R XqU u76 76) u79 79) u120 120),XeF⟩,⟨(R XaM u31 31),XeH,(R XaM u31 31),(R XaM u31 31)⟩,⟨XaN,(R (R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72) u96 96),XaN,XaN⟩⟩,⟨⟨XeI,XeJ,(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72) u87 87),XeI⟩,⟨XcC,XeK,XcC,XcC⟩,⟨(R (R (R XaO u16 16) u31 31) u64 64),XaP,(R (R (R XaO u16 16) u31 31) u64 64),(R (R (R XaO u16 16) u31 31) u64 64)⟩,⟨XaQ,(R XqV u76 76),XaQ,XaQ⟩⟩,⟨⟨(R XeL u16 16),XeM,(R (R XqW u8 8) u72 72),(R XeL u16 16)⟩,⟨(R XcD u26 26),XeN,(R XcD u26 26),(R XcD u26 26)⟩,⟨XaR,XqX,XaR,XaR⟩,⟨XaS,(R (R (R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72) u76 76),XaS,XaS⟩⟩⟩,⟨⟨⟨XeO,XeP,(R (R (R (R XqY u8 8) u72 72) u79 79) u120 120),XeO⟩,⟨(R u113 XeQ 113),(R u63 XeR 63),(R (R XqZ u8 8) u72 72),(R u113 XeQ 113)⟩,⟨XaT,XeS,XaT,XaT⟩,⟨(R XaU u47 47),Xra,(R XaU u47 47),(R XaU u47 47)⟩⟩,⟨⟨XeT,XeU,(R (R (R Xrb u8 8) u22 22) u72 72),XeT⟩,⟨XeV,(R u90 XeW 90),(R (R Xrc u79 79) u120 120),XeV⟩,⟨(R XaV u94 94),XeX,(R XaV u94 94),(R XaV u94 94)⟩,⟨XaW,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),XaW,XaW⟩⟩,⟨⟨XeY,XeZ,(R (R (R Xrd u8 8) u72 72) u87 87),XeY⟩,⟨XcE,(R Xfa u64 64),XcE,XcE⟩,⟨(R u113 XaX 113),Xre,(R u113 XaX 113),(R u113 XaX 113)⟩,⟨(R XaY u110 110),(R (R Xrf u79 79) u87 87),(R XaY u110 110),(R XaY u110 110)⟩⟩,⟨⟨Xfb,Xfc,(R (R (R Xrg u8 8) u72 72) u120 120),Xfb⟩,⟨(R u90 XcF 90),Xfd,(R u90 XcF 90),(R u90 XcF 90)⟩,⟨XaZ,Xrh,XaZ,XaZ⟩,⟨Xba,(R (R (R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72) u76 76) u96 96),Xba,Xba⟩⟩⟩,⟨⟨⟨Xfe,Xff,(R (R (R (R Xri u8 8) u20 20) u72 72) u87 87),Xfe⟩,⟨Xrj,(R (R Xfg u87 87) u127 127),(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),Xrj⟩,⟨Xbb,Xfh,Xbb,Xbb⟩,⟨XhL,(R (R (R Xrk u8 8) u72 72) u79 79),XhL,XhL⟩⟩,⟨⟨(R Xfi u70 70),Xfj,(R (R (R Xrl u8 8) u22 22) u72 72),(R Xfi u70 70)⟩,⟨XcG,Xfk,XcG,XcG⟩,⟨(R Xbc u94 94),Xrm,(R Xbc u94 94),(R Xbc u94 94)⟩,⟨(R u45 Xbd 45),(R (R (R Xrn u8 8) u72 72) u120 120),(R u45 Xbd 45),(R u45 Xbd 45)⟩⟩,⟨⟨Xro,Xfl,(R (R Xrp u8 8) u72 72),Xro⟩,⟨XcH,Xfm,XcH,XcH⟩,⟨Xbe,(zb 41 2 (by decide)),Xbe,Xbe⟩,⟨Xbf,(R (R Xrq u79 79) u120 120),Xbf,Xbf⟩⟩,⟨⟨Xfn,Xfo,(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72) u96 96),Xfn⟩,⟨(R (R u90 Xbg 90) u94 94),(R Xfp u64 64),(R (R u90 Xbg 90) u94 94),(R (R u90 Xbg 90) u94 94)⟩,⟨Xbh,XcI,Xbh,Xbh⟩,⟨(R u112 XhM 112),(R (R (R Xrr u8 8) u72 72) u76 76),(R u112 XhM 112),(R u112 XhM 112)⟩⟩⟩⟩,⟨⟨⟨⟨Xfq,Xfr,(R (R (R (R Xrs u8 8) u22 22) u72 72) u79 79),Xfq⟩,⟨(R (R (R Xfs u16 16) u31 31) u47 47),Xft,(R (R (R Xrt u8 8) u72 72) u96 96),(R (R (R Xfs u16 16) u31 31) u47 47)⟩,⟨(R Xbi u31 31),(R (R Xfu u94 94) u110 110),(R Xbi u31 31),(R Xbi u31 31)⟩,⟨Xbj,Xru,Xbj,Xbj⟩⟩,⟨⟨Xfv,(R u112 (R u80 (zu 47 1 [39,63,15] (by decide)) 80) 112),(R (R (R Xrv u8 8) u20 20) u72 72),Xfv⟩,⟨Xfw,(R Xfx u64 64),(R (R (R Xrw u8 8) u72 72) u120 120),Xfw⟩,⟨(R u90 Xbk 90),Xfy,(R u90 Xbk 90),(R u90 Xbk 90)⟩,⟨(R Xbl u111 111),(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(R Xbl u111 111),(R Xbl u111 111)⟩⟩,⟨⟨(R (R (R Xfz u72 72) u79 79) u87 87),XfA,(R (R (R Xrx u8 8) u72 72) u87 87),(R (R (R Xfz u72 72) u79 79) u87 87)⟩,⟨(R XcJ u22 22),XfB,(R XcJ u22 22),(R XcJ u22 22)⟩,⟨Xbm,Xry,Xbm,Xbm⟩,⟨Xbn,(R (R Xrz u8 8) u72 72),Xbn,Xbn⟩⟩,⟨⟨XfC,XfD,(R (R XrA u8 8) u72 72),XfC⟩,⟨(R (R (R (R XcK u72 72) u87 87) u96 96) u120 120),(R u63 XfE 63),(R (R (R (R XcK u72 72) u87 87) u96 96) u120 120),(R (R (R (R XcK u72 72) u87 87) u96 96) u120 120)⟩,⟨Xbo,XcL,Xbo,Xbo⟩,⟨Xbp,(R XrB u120 120),Xbp,Xbp⟩⟩⟩,⟨⟨⟨XfF,XfG,(R (R (R (R XrC u8 8) u72 72) u79 79) u96 96),XfF⟩,⟨(R u49 XfH 49),(R u63 XfI 63),(R (R XrD u8 8) u72 72),(R u49 XfH 49)⟩,⟨Xbq,(R (R u63 (R (R XfJ u31 31) u47 47) 63) u64 64),Xbq,Xbq⟩,⟨(R (R Xbr u70 70) u110 110),XrE,(R (R Xbr u70 70) u110 110),(R (R Xbr u70 70) u110 110)⟩⟩,⟨⟨(R (R XfK u72 72) u76 76),XfL,(R (R (R XrF u8 8) u20 20) u72 72),(R (R XfK u72 72) u76 76)⟩,⟨XfM,XfN,(R (R XrG u79 79) u87 87),XfM⟩,⟨Xbs,XfO,Xbs,Xbs⟩,⟨Xbt,(R (R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72) u96 96),Xbt,Xbt⟩⟩,⟨⟨XfP,XfQ,(R (R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72) u87 87),XfP⟩,⟨XcM,XfR,XcM,XcM⟩,⟨(R (R XhN u16 16) u64 64),XrH,(R (R XhN u16 16) u64 64),(R (R XhN u16 16) u64 64)⟩,⟨XhO,(R XrI u76 76),XhO,XhO⟩⟩,⟨⟨(R XfS u16 16),XfT,(R (R XrJ u8 8) u72 72),(R XfS u16 16)⟩,⟨(R XcN u26 26),XfU,(R XcN u26 26),(R XcN u26 26)⟩,⟨Xbu,XrK,Xbu,Xbu⟩,⟨(R (R u107 Xbv 107) u111 111),(R (R (R (R XrL u8 8) u72 72) u76 76) u87 87),(R (R u107 Xbv 107) u111 111),(R (R u107 Xbv 107) u111 111)⟩⟩⟩,⟨⟨⟨XfV,XfW,(R (R (R XrM u8 8) u72 72) u79 79),XfV⟩,⟨(R u113 XfX 113),(R (R (R XfY u87 87) u120 120) u127 127),(R (R XrN u8 8) u72 72),(R u113 XfX 113)⟩,⟨Xbw,XfZ,Xbw,Xbw⟩,⟨(R Xbx u47 47),(R (R (R XrO u8 8) u72 72) u76 76),(R Xbx u47 47),(R Xbx u47 47)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,Xga,(R (R (R (R XrQ u8 8) u22 22) u72 72) u96 96),bk65.2.2.1.2.2.1⟩,⟨Xgb,(R u90 Xgc 90),(R XrR u79 79),Xgb⟩,⟨(R Xby u94 94),Xgd,(R Xby u94 94),(R Xby u94 94)⟩,⟨(R u112 XhP 112),(R (R XrS u8 8) u72 72),(R u112 XhP 112),(R u112 XhP 112)⟩⟩,⟨⟨(R u90 (R u78 Xge 78) 90),Xgf,(R (R (R XrT u8 8) u72 72) u87 87),(R u90 (R u78 Xge 78) 90)⟩,⟨(R (R XcO u70 70) u94 94),(R Xgg u64 64),(R (R XcO u70 70) u94 94),(R (R XcO u70 70) u94 94)⟩,⟨(R u113 Xbz 113),(zb 39 2 (by decide)),(R u113 Xbz 113),(R u113 Xbz 113)⟩,⟨XbA,(R XrU u79 79),XbA,XbA⟩⟩,⟨⟨(R u109 (R u78 Xgh 78) 109),Xgi,(R (R XrV u8 8) u72 72),(R u109 (R u78 Xgh 78) 109)⟩,⟨(R u90 XcP 90),(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127),(R u90 XcP 90),(R u90 XcP 90)⟩,⟨XbB,XrW,XbB,XbB⟩,⟨XbC,(R (R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72) u76 76),XbC,XbC⟩⟩⟩,⟨⟨⟨Xgj,Xgk,(R (R (R XrX u8 8) u20 20) u72 72),Xgj⟩,⟨(R u90 Xgl 90),Xgm,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xgl 90)⟩,⟨XbD,Xgn,XbD,XbD⟩,⟨XbE,(R (R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22) u72 72),XbE,XbE⟩⟩,⟨⟨Xgo,Xgp,(R (R (R (R XrY u8 8) u22 22) u72 72) u120 120),Xgo⟩,⟨XcQ,Xgq,XcQ,XcQ⟩,⟨XbF,XrZ,XbF,XbF⟩,⟨(R u109 XbG 109),(R (R (R Xsa u8 8) u72 72) u120 120),(R u109 XbG 109),(R u109 XbG 109)⟩⟩,⟨⟨Xgr,Xgs,(R (R Xsb u8 8) u72 72),Xgr⟩,⟨XcR,Xgt,XcR,XcR⟩,⟨XbH,Xsc,XbH,XbH⟩,⟨(R (R u43 XbI 43) u47 47),(R Xsd u79 79),(R (R u43 XbI 43) u47 47),(R (R u43 XbI 43) u47 47)⟩⟩,⟨⟨Xgu,Xgv,(R (R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72) u96 96),Xgu⟩,⟨(R (R u90 XbJ 90) u94 94),(R Xgw u64 64),(R (R u90 XbJ 90) u94 94),(R (R u90 XbJ 90) u94 94)⟩,⟨XbK,Xse,XbK,XbK⟩,⟨XbL,(R (R (R (R Xsf u8 8) u72 72) u76 76) u120 120),XbL,XbL⟩⟩⟩⟩,⟨⟨⟨⟨Xgx,Xgy,(R (R (R (R Xsg u8 8) u72 72) u79 79) u87 87),Xgx⟩,⟨(R (R (R Xgz u16 16) u31 31) u47 47),(R XgA u120 120),(R (R Xsh u8 8) u72 72),(R (R (R Xgz u16 16) u31 31) u47 47)⟩,⟨(R XbM u31 31),(R (R u63 (R XgB u47 47) 63) u64 64),(R XbM u31 31),(R XbM u31 31)⟩,⟨XbN,Xsi,XbN,XbN⟩⟩,⟨⟨XgC,(R u112 (R (R (zl 47 1 [46,45,43,39,63] (by decide)) u110 110) u111 111) 112),(R (R (R Xsj u8 8) u20 20) u72 72),XgC⟩,⟨(R XgD u20 20),XgE,(R (R (R Xsk u8 8) u72 72) u120 120),(R XgD u20 20)⟩,⟨(R (R XbO u76 76) u96 96),XgF,(R (R XbO u76 76) u96 96),(R (R XbO u76 76) u96 96)⟩,⟨(R XbP u111 111),(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),(R XbP u111 111),(R XbP u111 111)⟩⟩,⟨⟨(R (R (R XgG u72 72) u79 79) u87 87),XgH,(R (R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72) u87 87) u96 96),(R (R (R XgG u72 72) u79 79) u87 87)⟩,⟨(R XcS u22 22),XgI,(R XcS u22 22),(R XcS u22 22)⟩,⟨(R (R (R XbQ u16 16) u31 31) u64 64),Xsl,(R (R (R XbQ u16 16) u31 31) u64 64),(R (R (R XbQ u16 16) u31 31) u64 64)⟩,⟨XbR,(R (R Xsm u76 76) u79 79),XbR,XbR⟩⟩,⟨⟨(R (R Xsn u76 76) u79 79),(R XgJ u20 20),(R (R Xso u8 8) u72 72),(R (R Xsn u76 76) u79 79)⟩,⟨(R (R (R (R XcT u72 72) u87 87) u96 96) u120 120),XgK,(R (R (R (R XcT u72 72) u87 87) u96 96) u120 120),(R (R (R (R XcT u72 72) u87 87) u96 96) u120 120)⟩,⟨XhQ,XcU,XhQ,XhQ⟩,⟨XbS,(R (R (R (R Xsp u8 8) u72 72) u76 76) u79 79),XbS,XbS⟩⟩⟩,⟨⟨⟨XgL,(R (R u45 XgM 45) u47 47),(R (R (R Xsq u8 8) u72 72) u79 79),XgL⟩,⟨(R u49 XgN 49),(R u63 XgO 63),(R (R Xsr u8 8) u72 72),(R u49 XgN 49)⟩,⟨XhR,(R u112 (zu 63 1 [61,59,47] (by decide)) 112),XhR,XhR⟩,⟨(R (R XbT u70 70) u110 110),Xss,(R (R XbT u70 70) u110 110),(R (R XbT u70 70) u110 110)⟩⟩,⟨⟨(R (R XgP u72 72) u76 76),XgQ,(R (R (R (R Xst u8 8) u22 22) u72 72) u87 87),(R (R XgP u72 72) u76 76)⟩,⟨(R XgR u87 87),(R u90 XgS 90),(R Xsu u79 79),(R XgR u87 87)⟩,⟨XbU,XgT,XbU,XbU⟩,⟨XbV,(R (R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72) u96 96),XbV,XbV⟩⟩,⟨⟨XgU,XgV,(R (R (R Xsv u8 8) u72 72) u87 87),XgU⟩,⟨(R XcV u87 87),(R (zl 58 1 [59,56,62,50,26] (by decide)) u127 127),(R XcV u87 87),(R XcV u87 87)⟩,⟨(R u49 XbW 49),Xsw,(R u49 XbW 49),(R u49 XbW 49)⟩,⟨XbX,(R (R Xsx u76 76) u120 120),XbX,XbX⟩⟩,⟨⟨XgW,XgX,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),XgW⟩,⟨(R u90 XcW 90),XgY,(R u90 XcW 90),(R u90 XcW 90)⟩,⟨XbY,Xsy,XbY,XbY⟩,⟨XbZ,(R (R (R Xsz u8 8) u72 72) u76 76),XbZ,XbZ⟩⟩⟩,⟨⟨⟨XgZ,Xha,(R (R (R XsA u8 8) u72 72) u79 79),XgZ⟩,⟨(R u113 Xhb 113),(R (R (R Xhc u87 87) u120 120) u127 127),(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),(R u113 Xhb 113)⟩,⟨Xca,XaP,Xca,Xca⟩,⟨(R Xcb u47 47),(R (R (R XsB u8 8) u72 72) u76 76),(R Xcb u47 47),(R Xcb u47 47)⟩⟩,⟨⟨Xhd,Xhe,(R (R (R XsC u8 8) u22 22) u72 72),Xhd⟩,⟨Xhf,(R u90 Xhg 90),(R XsD u31 31),Xhf⟩,⟨(R Xcc u94 94),Xhh,(R Xcc u94 94),(R Xcc u94 94)⟩,⟨(R u112 XhS 112),(R (R (R (zp true [7,55] [16] 0 0 (by decide)) u8 8) u72 72) u120 120),(R u112 XhS 112),(R u112 XhS 112)⟩⟩,⟨⟨(R u90 (R u78 Xhi 78) 90),Xhj,(R (R XsE u8 8) u72 72),(R u90 (R u78 Xhi 78) 90)⟩,⟨(R (R XcX u70 70) u94 94),(R Xhk u64 64),(R (R XcX u70 70) u94 94),(R (R XcX u70 70) u94 94)⟩,⟨Xcd,XsF,Xcd,Xcd⟩,⟨Xce,(R (R XsG u79 79) u96 96),Xce,Xce⟩⟩,⟨⟨(R u109 (R u78 Xhl 78) 109),Xhm,(R (R XsH u8 8) u72 72),(R u109 (R u78 Xhl 78) 109)⟩,⟨(R u90 Xcf 90),Xhn,(R u90 Xcf 90),(R u90 Xcf 90)⟩,⟨Xcg,XsI,Xcg,Xcg⟩,⟨Xch,(R (R (R XsJ u8 8) u72 72) u76 76),Xch,Xch⟩⟩⟩,⟨⟨⟨Xho,Xhp,(R (R (R XsK u8 8) u20 20) u72 72),Xho⟩,⟨(R u90 Xhq 90),Xhr,(R (R (R XsL u8 8) u72 72) u120 120),(R u90 Xhq 90)⟩,⟨(R u90 Xci 90),Xhs,(R u90 Xci 90),(R u90 Xci 90)⟩,⟨Xcj,(R (R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22) u72 72),Xcj,Xcj⟩⟩,⟨⟨Xht,Xhu,(R (R (R XsM u8 8) u22 22) u72 72),Xht⟩,⟨XcY,(R u63 Xhv 63),XcY,XcY⟩,⟨(R (R (R Xck u14 14) u22 22) u26 26),XsN,(R (R (R Xck u14 14) u22 22) u26 26),(R (R (R Xck u14 14) u22 22) u26 26)⟩,⟨(R u109 Xcl 109),(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),(R u109 Xcl 109),(R u109 Xcl 109)⟩⟩,⟨⟨Xhw,Xhx,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Xhw⟩,⟨XcZ,Xhy,XcZ,XcZ⟩,⟨Xcm,(zb 41 5 (by decide)),Xcm,Xcm⟩,⟨Xcn,(R XsO u79 79),Xcn,Xcn⟩⟩,⟨⟨(R u80 (R u78 Xhz 78) 80),XhA,(R (R (R XsP u8 8) u72 72) u96 96),(R u80 (R u78 Xhz 78) 80)⟩,⟨(R (R u90 Xco 90) u94 94),(R (R XhB u94 94) u110 110),(R (R u90 Xco 90) u94 94),(R (R u90 Xco 90) u94 94)⟩,⟨Xcp,XsQ,Xcp,Xcp⟩,⟨(R u112 XhT 112),(R (R (R XsR u8 8) u72 72) u76 76),(R u112 XhT 112),(R u112 XhT 112)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p10742 ok10742)
  · have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s36851 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 24 2 (by decide)),(zp false [3,20,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨XcY,(R XqP u120 120),(R (zp false [27,30,53] [] 0 0 (by decide)) u31 31),XcY⟩,⟨XhU,(R (zp true [14,28,61] [] 0 0 (by decide)) u79 79),XhU,XhU⟩,⟨XhV,(R (zp true [31,37,55] [] 0 0 (by decide)) u120 120),XhV,XhV⟩⟩,⟨⟨(R XsT u20 20),(zb 51 0 (by decide)),(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),(R XsT u20 20)⟩,⟨XsU,(R (R Xsv u8 8) u87 87),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),XsU⟩,⟨XhW,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u20 20) u112 112),XhW,XhW⟩,⟨XhX,(zp false [3,27] [46] 0 1 (by decide)),XhX,XhX⟩⟩,⟨⟨(R XsV u70 70),(R (R Xsa u8 8) u120 120),(zp false [6,39,51] [] 0 0 (by decide)),(R XsV u70 70)⟩,⟨Xai,(R (R XqU u79 79) u120 120),Xai,Xai⟩,⟨Xfr,(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),Xfr,Xfr⟩,⟨XhY,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),XhY,XhY⟩⟩,⟨⟨(R (R (R Xfs u16 16) u31 31) u47 47),(R (zp true [21,38] [32] 0 0 (by decide)) u22 22),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R (R (R Xfs u16 16) u31 31) u47 47)⟩,⟨Xbe,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Xbe,Xbe⟩,⟨(R u113 Xdj 113),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u87 87) u120 120),(R u113 Xdj 113),(R u113 Xdj 113)⟩,⟨XcL,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),XcL,XcL⟩⟩⟩,⟨⟨⟨Xdo,XhC,(R (zp false [3,30,39] [] 0 0 (by decide)) u31 31),Xdo⟩,⟨(R XsW u87 87),(R (R XrL u8 8) u87 87),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),(R XsW u87 87)⟩,⟨XhZ,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u112 112),XhZ,XhZ⟩,⟨Xia,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Xia,Xia⟩⟩,⟨⟨XsX,(zb 55 4 (by decide)),(R (R (R (zp false [5,30,63] [] 0 0 (by decide)) u31 31) u64 64) u70 70),XsX⟩,⟨XaC,(R XrJ u8 8),XaC,XaC⟩,⟨Xib,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u20 20) u120 120),Xib,Xib⟩,⟨XeG,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),XeG,XeG⟩⟩,⟨⟨(R u90 XsY 90),(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),(zp false [9,39,54] [] 0 0 (by decide)),(R u90 XsY 90)⟩,⟨(R Xcc u94 94),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R Xcc u94 94),(R Xcc u94 94)⟩,⟨Xic,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u22 22) u120 120),Xic,Xic⟩,⟨XgK,(zp false [20,27] [40] 1 0 (by decide)),XgK,XgK⟩⟩,⟨⟨XsZ,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(R (zp false [23,27,30] [] 0 0 (by decide)) u31 31),XsZ⟩,⟨Xid,(R (zp true [11,55,61] [] 0 0 (by decide)) u120 120),Xid,Xid⟩,⟨XeJ,(zp true [26,31,61] [] 0 0 (by decide)),XeJ,XeJ⟩,⟨Xie,(R (zp false [30,54] [46] 0 1 (by decide)) u31 31),Xie,Xie⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 0 (by decide)),(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨Xtb,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u79 79),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Xtb⟩,⟨(R Xbx u47 47),(R (R (zp true [19,21,26] [] 0 0 (by decide)) u20 20) u22 22),(R Xbx u47 47),(R Xbx u47 47)⟩,⟨(R Xif u120 120),(R (zp true [35,55,61] [] 0 0 (by decide)) u120 120),(R Xif u120 120),(R Xif u120 120)⟩⟩,⟨⟨(R (R (R Xtc u8 8) u14 14) u22 22),Xse,(zp false [6,17,23] [] 0 0 (by decide)),(R (R (R Xtc u8 8) u14 14) u22 22)⟩,⟨Xig,(R (R Xqg u8 8) u120 120),Xig,Xig⟩,⟨XaJ,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u22 22) u87 87),XaJ,XaJ⟩,⟨Xih,(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),Xih,Xih⟩⟩,⟨⟨Xdl,(R XsG u79 79),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xdl⟩,⟨Xii,(zp true [11,26,28] [] 0 0 (by decide)),Xii,Xii⟩,⟨(R u109 (R u78 Xij 78) 109),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u112 112),(R u109 (R u78 Xij 78) 109),(R u109 (R u78 Xij 78) 109)⟩,⟨(R Xgw u64 64),(R (zp false [23,30] [46] 0 1 (by decide)) u31 31),(R Xgw u64 64),(R Xgw u64 64)⟩⟩,⟨⟨(R XgD u20 20),(zp true [28,59] [32] 0 1 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R XgD u20 20)⟩,⟨Xik,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u22 22) u79 79),Xik,Xik⟩,⟨Xfl,(R (zp true [26,55,59] [] 0 0 (by decide)) u120 120),Xfl,Xfl⟩,⟨Xer,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),Xer,Xer⟩⟩⟩,⟨⟨⟨Xeo,(zb 44 0 (by decide)),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),Xeo⟩,⟨(R (R Xtd u87 87) u120 120),(R (R XqT u8 8) u20 20),(R (R (zp false [30,53,63] [] 0 0 (by decide)) u31 31) u64 64),(R (R Xtd u87 87) u120 120)⟩,⟨Xil,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u20 20) u87 87),Xil,Xil⟩,⟨(R u63 Xim 63),(R (zp true [38,55,59] [] 0 0 (by decide)) u120 120),(R u63 Xim 63),(R u63 Xim 63)⟩⟩,⟨⟨Xte,(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u79 79),(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Xte⟩,⟨(R u90 Xci 90),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u112 112),(R u90 Xci 90),(R u90 Xci 90)⟩,⟨Xba,(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),Xba,Xba⟩,⟨Xin,(zp false [9,20] [40] 1 0 (by decide)),Xin,Xin⟩⟩,⟨⟨(R u80 Xtf 80),(R (zp true [19,28] [32] 0 0 (by decide)) u20 20),(zp false [18,23,39] [] 0 0 (by decide)),(R u80 Xtf 80)⟩,⟨Xio,(zp true [11,28,61] [] 0 0 (by decide)),Xio,Xio⟩,⟨Xip,(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),Xip,Xip⟩,⟨Xiq,(zp false [24,57] [40] 1 0 (by decide)),Xiq,Xiq⟩⟩,⟨⟨XeV,(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),XeV⟩,⟨XaZ,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u87 87) u112 112),XaZ,XaZ⟩,⟨XdC,(R (zp true [28,37,47] [] 0 0 (by decide)) u112 112),XdC,XdC⟩,⟨Xir,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Xir,Xir⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.1.2.2.2,XqC,(zp false [3,23,54] [] 0 0 (by decide)),bk1.1.1.1.2.2.2⟩,⟨(R Xth u22 22),(R (R (zp true [47,55] [16] 0 0 (by decide)) u112 112) u120 120),(zp false [27,33,39] [] 0 0 (by decide)),(R Xth u22 22)⟩,⟨Xis,(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),Xis,Xis⟩,⟨Xfc,(zp true [31,38,61] [] 0 0 (by decide)),Xfc,Xfc⟩⟩,⟨⟨Xti,(zb 51 4 (by decide)),(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Xti⟩,⟨(R u90 Xtj 90),(R (R XrT u8 8) u87 87),(zp false [51,53,54] [] 0 0 (by decide)),(R u90 Xtj 90)⟩,⟨(R u109 XbG 109),(R (zp true [19,31,37] [] 0 0 (by decide)) u20 20),(R u109 XbG 109),(R u109 XbG 109)⟩,⟨(R Xdg u64 64),(zp false [3,39] [40] 0 0 (by decide)),(R Xdg u64 64),(R Xdg u64 64)⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [11,14] [16] 0 0 (by decide)) u79 79),(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),bk1.2.2.2.1.2.1⟩,⟨Xit,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u20 20) u87 87),Xit,Xit⟩,⟨XfG,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u22 22) u120 120),XfG,XfG⟩,⟨Xiu,(zp false [18,24] [40] 1 0 (by decide)),Xiu,Xiu⟩⟩,⟨⟨(R u80 (R u78 Xtl 78) 80),(R (R (zp true [21,55] [32] 0 0 (by decide)) u22 22) u120 120),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u80 (R u78 Xtl 78) 80)⟩,⟨Xiv,(zp true [11,38,41] [] 0 0 (by decide)),Xiv,Xiv⟩,⟨Xiw,(zp true [26,28,37] [] 0 0 (by decide)),Xiw,Xiw⟩,⟨XcU,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),XcU,XcU⟩⟩⟩,⟨⟨⟨XgL,Xsl,(zp false [3,33,51] [] 0 0 (by decide)),XgL⟩,⟨Xtm,(R Xrr u8 8),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u31 31) u94 94),Xtm⟩,⟨Xix,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),Xix,Xix⟩,⟨(R Xiy u22 22),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R Xiy u22 22),(R Xiy u22 22)⟩⟩,⟨⟨XdJ,(zb 57 2 (by decide)),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),XdJ⟩,⟨(R Xiz u31 31),(R XrV u8 8),(R Xiz u31 31),(R Xiz u31 31)⟩,⟨XiA,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u20 20) u120 120),XiA,XiA⟩,⟨XfN,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),XfN,XfN⟩⟩,⟨⟨(R u78 Xtn 78),(R Xsx u120 120),(zp false [17,18,33] [] 0 0 (by decide)),(R u78 Xtn 78)⟩,⟨(R (R (R XiB u14 14) u22 22) u26 26),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R (R (R XiB u14 14) u22 22) u26 26),(R (R (R XiB u14 14) u22 22) u26 26)⟩,⟨(R u109 XdV 109),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),(R u109 XdV 109),(R u109 XdV 109)⟩,⟨XeN,(zp false [20,33] [40] 1 0 (by decide)),XeN,XeN⟩⟩,⟨⟨(R (R Xto u22 22) u26 26),(zp true [26,31] [32] 0 1 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),(R (R Xto u22 22) u26 26)⟩,⟨XiC,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u20 20) u79 79),XiC,XiC⟩,⟨XiD,(zp true [26,35,61] [] 0 0 (by decide)),XiD,XiD⟩,⟨XiE,(zp false [33,39] [40] 1 0 (by decide)),XiE,XiE⟩⟩⟩,⟨⟨⟨XgZ,(zb 38 2 (by decide)),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),XgZ⟩,⟨Xtp,(R (R XrM u8 8) u79 79),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Xtp⟩,⟨Xcj,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u20 20) u22 22),Xcj,Xcj⟩,⟨(R XiF u120 120),(R (zp true [37,41,55] [] 0 0 (by decide)) u120 120),(R XiF u120 120),(R XiF u120 120)⟩⟩,⟨⟨(R (R Xtq u14 14) u22 22),(zb 61 5 (by decide)),(zp false [6,17,54] [] 0 0 (by decide)),(R (R Xtq u14 14) u22 22)⟩,⟨Xao,(R Xsr u8 8),Xao,Xao⟩,⟨XiG,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u22 22) u87 87),XiG,XiG⟩,⟨(R u90 Xgc 90),(zp false [6,20] [40] 1 0 (by decide)),(R u90 Xgc 90),(R u90 Xgc 90)⟩⟩,⟨⟨Xev,(R XqF u79 79),(zp false [17,33,54] [] 0 0 (by decide)),Xev⟩,⟨(R (R (R Xak u16 16) u31 31) u64 64),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R (R (R Xak u16 16) u31 31) u64 64),(R (R (R Xak u16 16) u31 31) u64 64)⟩,⟨(R (R XiH u16 16) u47 47),(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),(R (R XiH u16 16) u47 47),(R (R XiH u16 16) u47 47)⟩,⟨XiI,(zp false [23,53] [40] 1 0 (by decide)),XiI,XiI⟩⟩,⟨⟨XeF,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),XeF⟩,⟨XiJ,(R (R (zp true [14,21,38] [] 0 0 (by decide)) u22 22) u79 79),XiJ,XiJ⟩,⟨XiK,(zp true [28,31,37] [] 0 0 (by decide)),XiK,XiK⟩,⟨XeH,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),XeH,XeH⟩⟩⟩,⟨⟨⟨Xfv,(zb 47 0 (by decide)),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Xfv⟩,⟨Xcu,(R (R Xrb u8 8) u22 22),(zp false [33,39,53] [] 0 0 (by decide)),Xcu⟩,⟨XiL,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u20 20) u87 87),XiL,XiL⟩,⟨(R (R (R XfY u87 87) u120 120) u127 127),(R (zp true [41,55,59] [] 0 0 (by decide)) u120 120),(R (R (R XfY u87 87) u120 120) u127 127),(R (R (R XfY u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R XgG u79 79) u87 87),(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),(R (R XgG u79 79) u87 87)⟩,⟨XiM,(R (zp true [7,59,61] [] 0 0 (by decide)) u8 8),XiM,XiM⟩,⟨XbC,(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),XbC,XbC⟩,⟨XeK,(zp false [17,20] [40] 1 0 (by decide)),XeK,XeK⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (R (zp true [19,55] [32] 0 1 (by decide)) u20 20) u120 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk45.1.1.2.1.1⟩,⟨(R u113 Xar 113),(zp true [11,31,41] [] 0 0 (by decide)),(R u113 Xar 113),(R u113 Xar 113)⟩,⟨XdK,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),XdK,XdK⟩,⟨(R (R (R XiN u112 112) u120 120) u127 127),(R (zp false [27,30] [46] 0 1 (by decide)) u31 31),(R (R (R XiN u112 112) u120 120) u127 127),(R (R (R XiN u112 112) u120 120) u127 127)⟩⟩,⟨⟨Xts,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R (R (zp false [24,30,63] [] 0 0 (by decide)) u31 31) u64 64),Xts⟩,⟨Xcg,(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),Xcg,Xcg⟩,⟨XfT,(zp true [28,41,61] [] 0 0 (by decide)),XfT,XfT⟩,⟨XiO,(zp false [3,6,54] [] 0 0 (by decide)),XiO,XiO⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xda 1),(zb 27 3 (by decide)),(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),(R u1 Xda 1)⟩,⟨Xct,(R (zp true [47,61] [16] 0 0 (by decide)) u112 112),(zp false [27,39,51] [] 0 0 (by decide)),Xct⟩,⟨XiP,(R (zp true [14,31,61] [] 0 0 (by decide)) u79 79),XiP,XiP⟩,⟨XiQ,(zp true [31,41,61] [] 0 0 (by decide)),XiQ,XiQ⟩⟩,⟨⟨Xtt,(zb 53 3 (by decide)),(R (R (R (zp false [5,29,30] [] 0 0 (by decide)) u31 31) u70 70) u94 94),Xtt⟩,⟨(R u90 Xtu 90),(R Xsb u8 8),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R u90 Xtu 90)⟩,⟨XiR,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u20 20) u120 120),XiR,XiR⟩,⟨XiS,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),XiS,XiS⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,28] [32] 0 0 (by decide)),(zp false [9,17,23] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Xbs,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u20 20) u112 112),Xbs,Xbs⟩,⟨XiT,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u112 112),XiT,XiT⟩,⟨Xef,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Xef,Xef⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(zp false [20,33,39] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨XiU,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),XiU,XiU⟩,⟨XiV,(zp true [26,28,61] [] 0 0 (by decide)),XiV,XiV⟩,⟨XdY,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),XdY,XdY⟩⟩⟩,⟨⟨⟨XeO,(zb 33 1 (by decide)),(zp false [3,39,53] [] 0 0 (by decide)),XeO⟩,⟨(R (R XcX u70 70) u94 94),(R XpV u8 8),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R (R XcX u70 70) u94 94)⟩,⟨(R XiW u70 70),(R (zp true [14,41,61] [] 0 0 (by decide)) u79 79),(R XiW u70 70),(R XiW u70 70)⟩,⟨XiX,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),XiX,XiX⟩⟩,⟨⟨bk1.2.2.1.2.1.1,Xrh,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk1.2.2.1.2.1.1⟩,⟨(R XbM u31 31),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u112 112),(R XbM u31 31),(R XbM u31 31)⟩,⟨XiY,(R (zp true [19,41,59] [] 0 0 (by decide)) u20 20),XiY,XiY⟩,⟨(R XiZ u26 26),(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),(R XiZ u26 26),(R XiZ u26 26)⟩⟩,⟨⟨(R u78 Xty 78),(R (R (zp true [14,19] [16] 1 0 (by decide)) u20 20) u79 79),(zp false [17,23,51] [] 0 0 (by decide)),(R u78 Xty 78)⟩,⟨(R (R (R Xja u14 14) u22 22) u26 26),(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),(R (R (R Xja u14 14) u22 22) u26 26),(R (R (R Xja u14 14) u22 22) u26 26)⟩,⟨Xjb,(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),Xjb,Xjb⟩,⟨Xfd,(zp false [20,54] [40] 1 0 (by decide)),Xfd,Xfd⟩⟩,⟨⟨(R u90 Xhq 90),(R (zp true [26,55] [16] 0 0 (by decide)) u120 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u90 Xhq 90)⟩,⟨XbY,(R (R (zp true [14,19,37] [] 0 0 (by decide)) u20 20) u79 79),XbY,XbY⟩,⟨Xjc,(zp true [26,38,41] [] 0 0 (by decide)),Xjc,Xjc⟩,⟨Xjd,(zp false [39,51] [40] 1 0 (by decide)),Xjd,Xjd⟩⟩⟩,⟨⟨⟨Xtz,Xre,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),Xtz⟩,⟨(R (R (R XtA u8 8) u20 20) u22 22),(R (R XrX u8 8) u20 20),(R (zp false [30,33,39] [] 0 0 (by decide)) u31 31),(R (R (R XtA u8 8) u20 20) u22 22)⟩,⟨XbP,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u20 20) u22 22) u120 120),XbP,XbP⟩,⟨Xje,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Xje,Xje⟩⟩,⟨⟨Xht,XrE,(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),Xht⟩,⟨Xca,(R XrN u8 8),Xca,Xca⟩,⟨Xan,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u22 22) u87 87) u120 120),Xan,Xan⟩,⟨Xfk,(zp false [6,27] [46] 0 1 (by decide)),Xfk,Xfk⟩⟩,⟨⟨XtB,(R (R Xrq u79 79) u120 120),(zp false [17,39,57] [] 0 0 (by decide)),XtB⟩,⟨(R u80 Xjf 80),(zp true [11,28,31] [] 0 0 (by decide)),(R u80 Xjf 80),(R u80 Xjf 80)⟩,⟨Xjg,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u120 120),Xjg,Xjg⟩,⟨(R XhB u94 94),(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),(R XhB u94 94),(R XhB u94 94)⟩⟩,⟨⟨(R XgR u87 87),(R (zp true [31,55] [32] 0 0 (by decide)) u120 120),(zp false [23,39,57] [] 0 0 (by decide)),(R XgR u87 87)⟩,⟨Xjh,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u79 79),Xjh,Xjh⟩,⟨Xji,(R (zp true [28,31,55] [] 0 0 (by decide)) u120 120),Xji,Xji⟩,⟨Xjj,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Xjj,Xjj⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 4 (by decide)),(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk65.2.1.1.1.2.2⟩,⟨(R XcN u26 26),(R (R XqB u8 8) u22 22),(zp false [33,51,57] [] 0 0 (by decide)),(R XcN u26 26)⟩,⟨XaW,(R (zp true [19,26,41] [] 0 0 (by decide)) u20 20),XaW,XaW⟩,⟨(R (R Xfg u87 87) u127 127),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u120 120),(R (R Xfg u87 87) u127 127),(R (R Xfg u87 87) u127 127)⟩⟩,⟨⟨XtD,(R XrS u8 8),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),XtD⟩,⟨(R u90 Xjk 90),(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),(R u90 Xjk 90),(R u90 Xjk 90)⟩,⟨XbL,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u22 22) u120 120),XbL,XbL⟩,⟨Xjl,(zp false [17,27] [46] 0 1 (by decide)),Xjl,Xjl⟩⟩,⟨⟨(R u109 (R u78 Xhl 78) 109),(R (zp true [21,26] [16] 0 0 (by decide)) u22 22),(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Xhl 78) 109)⟩,⟨Xax,(zp true [11,31,61] [] 0 0 (by decide)),Xax,Xax⟩,⟨Xhe,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Xhe,Xhe⟩,⟨XhD,(zp false [27,51] [40] 1 0 (by decide)),XhD,XhD⟩⟩,⟨⟨XtE,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),XtE⟩,⟨Xjm,(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79),Xjm,Xjm⟩,⟨(R Xjn u120 120),(R (zp true [28,55,59] [] 0 0 (by decide)) u120 120),(R Xjn u120 120),(R Xjn u120 120)⟩,⟨Xjo,(zp false [3,17,18] [] 0 0 (by decide)),Xjo,Xjo⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,XsN,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨(R XtG u87 87),(R (zp true [55,61] [32] 0 1 (by decide)) u120 120),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),(R XtG u87 87)⟩,⟨Xjp,(R (R Xrc u79 79) u120 120),Xjp,Xjp⟩,⟨Xjq,(R (zp true [31,55,59] [] 0 0 (by decide)) u120 120),Xjq,Xjq⟩⟩,⟨⟨XtH,(zb 54 5 (by decide)),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),XtH⟩,⟨(R (R u90 Xbg 90) u94 94),(R XrA u8 8),(R (R u90 Xbg 90) u94 94),(R (R u90 Xbg 90) u94 94)⟩,⟨Xal,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u20 20) u112 112),Xal,Xal⟩,⟨Xjr,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Xjr,Xjr⟩⟩,⟨⟨XeY,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),XeY⟩,⟨Xaq,(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),Xaq,Xaq⟩,⟨Xjs,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),Xjs,Xjs⟩,⟨Xdn,(zp false [18,53] [40] 1 0 (by decide)),Xdn,Xdn⟩⟩,⟨⟨(R u113 XdG 113),(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),(R u113 XdG 113)⟩,⟨XaI,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u112 112) u120 120),XaI,XaI⟩,⟨XfA,(zp true [26,31,41] [] 0 0 (by decide)),XfA,XfA⟩,⟨Xjt,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Xjt,Xjt⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 5 (by decide)),(zp false [3,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨XtJ,(R (R Xqf u8 8) u79 79),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),XtJ⟩,⟨Xju,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u79 79) u120 120),Xju,Xju⟩,⟨Xjv,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u112 112) u120 120),Xjv,Xjv⟩⟩,⟨⟨XdZ,(zb 59 4 (by decide)),(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),XdZ⟩,⟨Xjw,(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),Xjw,Xjw⟩,⟨(R (R u43 XbI 43) u47 47),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u20 20) u112 112),(R (R u43 XbI 43) u47 47),(R (R u43 XbI 43) u47 47)⟩,⟨Xjx,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),Xjx,Xjx⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [14,26] [16] 1 0 (by decide)) u79 79),(R (zp false [17,27,30] [] 0 0 (by decide)) u31 31),bk43.1.1.1.1.2.1⟩,⟨(R (R Xjy u79 79) u127 127),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R Xjy u79 79) u127 127),(R (R Xjy u79 79) u127 127)⟩,⟨Xjz,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),Xjz,Xjz⟩,⟨XjA,(zp false [23,24] [46] 0 1 (by decide)),XjA,XjA⟩⟩,⟨⟨Xfw,(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [23,30,39] [] 0 0 (by decide)) u31 31),Xfw⟩,⟨XjB,(R (R (R (zp true [14,19,55] [] 0 0 (by decide)) u20 20) u79 79) u120 120),XjB,XjB⟩,⟨XjC,(zp true [26,41,59] [] 0 0 (by decide)),XjC,XjC⟩,⟨Xgn,(zp false [53,54] [40] 1 0 (by decide)),Xgn,Xgn⟩⟩⟩,⟨⟨⟨Xho,(zb 41 3 (by decide)),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Xho⟩,⟨(R (R (R XtL u8 8) u20 20) u22 22),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u20 20),(R (zp false [30,39,53] [] 0 0 (by decide)) u31 31),(R (R (R XtL u8 8) u20 20) u22 22)⟩,⟨XjD,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u20 20) u87 87),XjD,XjD⟩,⟨XdH,(zp true [38,41,61] [] 0 0 (by decide)),XdH,XdH⟩⟩,⟨⟨(R XtM u8 8),(zp true [59] [16,32] 0 1 (by decide)),(zp false [6,23,33] [] 0 0 (by decide)),(R XtM u8 8)⟩,⟨(R (R XjE u20 20) u26 26),(R (R XsL u8 8) u120 120),(R (R XjE u20 20) u26 26),(R (R XjE u20 20) u26 26)⟩,⟨XjF,(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),XjF,XjF⟩,⟨(R u63 XjG 63),(zp false [6,39] [40] 0 0 (by decide)),(R u63 XjG 63),(R u63 XjG 63)⟩⟩,⟨⟨XtN,(R (R (zp true [19,21] [16] 1 0 (by decide)) u20 20) u22 22),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),XtN⟩,⟨XjH,(zp true [11,28,41] [] 0 0 (by decide)),XjH,XjH⟩,⟨XjI,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),XjI,XjI⟩,⟨(R (R u63 (R XgB u47 47) 63) u64 64),(R (zp false [24,30] [46] 0 1 (by decide)) u31 31),(R (R u63 (R XgB u47 47) 63) u64 64),(R (R u63 (R XgB u47 47) 63) u64 64)⟩⟩,⟨⟨XtO,(zp true [35,37] [32] 0 1 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),XtO⟩,⟨XjJ,(R (R XrG u79 79) u87 87),XjJ,XjJ⟩,⟨(R XjK u20 20),(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),(R XjK u20 20),(R XjK u20 20)⟩,⟨XjL,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),XjL,XjL⟩⟩⟩,⟨⟨⟨XtP,(zb 48 2 (by decide)),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),XtP⟩,⟨(R u90 XtQ 90),(R (R XsM u8 8) u22 22),(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),(R u90 XtQ 90)⟩,⟨(R (R XjM u112 112) u120 120),(R (zp true [19,28,31] [] 0 0 (by decide)) u20 20),(R (R XjM u112 112) u120 120),(R (R XjM u112 112) u120 120)⟩,⟨XjN,(zp false [3,17] [46] 0 1 (by decide)),XjN,XjN⟩⟩,⟨⟨(R u80 XtR 80),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u112 112),(R (R (zp false [6,30,63] [] 0 0 (by decide)) u31 31) u64 64),(R u80 XtR 80)⟩,⟨(R u90 XjO 90),(R (zp true [11,14,37] [] 0 0 (by decide)) u79 79),(R u90 XjO 90),(R u90 XjO 90)⟩,⟨XjP,(R (zp true [21,31,38] [] 0 0 (by decide)) u22 22),XjP,XjP⟩,⟨(R Xhk u64 64),(zp false [17,39] [46] 0 1 (by decide)),(R Xhk u64 64),(R Xhk u64 64)⟩⟩,⟨⟨(R u80 (R u78 Xhz 78) 80),(R (zp true [21,31] [32] 0 0 (by decide)) u22 22),(zp false [20,23,27] [] 0 0 (by decide)),(R u80 (R u78 Xhz 78) 80)⟩,⟨XjQ,(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),XjQ,XjQ⟩,⟨Xgp,(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),Xgp,Xgp⟩,⟨Xcx,(zp false [27,57] [40] 1 0 (by decide)),Xcx,Xcx⟩⟩,⟨⟨XtS,(R (zp true [41,47] [16] 0 0 (by decide)) u112 112),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),XtS⟩,⟨XaD,(R (zp true [14,28,41] [] 0 0 (by decide)) u79 79),XaD,XaD⟩,⟨(R XjR u120 120),(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),(R XjR u120 120),(R XjR u120 120)⟩,⟨XjS,(zp false [3,17,54] [] 0 0 (by decide)),XjS,XjS⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 24 3 (by decide)),(zp false [3,23,33] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨XtU,(zp true [41,59] [16] 1 0 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u31 31),XtU⟩,⟨XjT,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),XjT,XjT⟩,⟨XdS,(zp true [31,37,61] [] 0 0 (by decide)),XdS,XdS⟩⟩,⟨⟨(R (R XtV u8 8) u20 20),(zb 51 1 (by decide)),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R (R XtV u8 8) u20 20)⟩,⟨(R u90 XtW 90),(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u87 87) u112 112),(zp false [39,53,54] [] 0 0 (by decide)),(R u90 XtW 90)⟩,⟨(R u45 Xbd 45),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u20 20) u120 120),(R u45 Xbd 45),(R u45 Xbd 45)⟩,⟨XjU,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),XjU,XjU⟩⟩,⟨⟨XtX,(R (zp true [7,59] [32] 0 0 (by decide)) u8 8),(zp false [6,39,57] [] 0 0 (by decide)),XtX⟩,⟨XjV,(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),XjV,XjV⟩,⟨Xgy,(R (zp true [21,31,61] [] 0 0 (by decide)) u22 22),Xgy,Xgy⟩,⟨XjW,(zp false [18,20] [40] 1 0 (by decide)),XjW,XjW⟩⟩,⟨⟨(R (R (R Xgz u16 16) u31 31) u47 47),(R (zp true [21,38] [32] 0 1 (by decide)) u22 22),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),(R (R (R Xgz u16 16) u31 31) u47 47)⟩,⟨XbH,(R (zp true [11,37,55] [] 0 0 (by decide)) u120 120),XbH,XbH⟩,⟨XjX,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),XjX,XjX⟩,⟨XhC,(R (R (zp false [29,30] [46] 0 1 (by decide)) u31 31) u94 94),XhC,XhC⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,Xqa,(R (zp false [3,30,51] [] 0 0 (by decide)) u31 31),bk65.1.1.2.2.2.1⟩,⟨XtZ,(R Xsz u8 8),(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),XtZ⟩,⟨XjY,(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),XjY,XjY⟩,⟨XjZ,(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),XjZ,XjZ⟩⟩,⟨⟨Xua,(zb 56 2 (by decide)),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Xua⟩,⟨Xka,(R Xqx u8 8),Xka,Xka⟩,⟨Xas,(R (zp true [19,37,59] [] 0 0 (by decide)) u20 20),Xas,Xas⟩,⟨Xkb,(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),Xkb,Xkb⟩⟩,⟨⟨(R u90 (R u78 Xge 78) 90),(R (zp true [11,47] [32] 0 0 (by decide)) u112 112),(zp false [9,39,57] [] 0 0 (by decide)),(R u90 (R u78 Xge 78) 90)⟩,⟨(R Xaw u94 94),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R Xaw u94 94),(R Xaw u94 94)⟩,⟨XfW,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),XfW,XfW⟩,⟨(R u63 Xkc 63),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u63 Xkc 63),(R u63 Xkc 63)⟩⟩,⟨⟨(R (R (R Xub u20 20) u22 22) u26 26),(zp true [26,28] [16] 0 0 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),(R (R (R Xub u20 20) u22 22) u26 26)⟩,⟨Xkd,(zp true [11,59,61] [] 0 0 (by decide)),Xkd,Xkd⟩,⟨XfQ,(zp true [26,35,38] [] 0 0 (by decide)),XfQ,XfQ⟩,⟨Xke,(R (zp false [30,57] [46] 0 1 (by decide)) u31 31),Xke,Xke⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 1 (by decide)),(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk65.1.2.1.2.2.1⟩,⟨Xud,(R (R Xqo u8 8) u79 79),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Xud⟩,⟨(R Xcb u47 47),(R (R (zp true [19,21,28] [] 0 0 (by decide)) u20 20) u22 22),(R Xcb u47 47),(R Xcb u47 47)⟩,⟨(R Xdr u120 120),(zp true [35,59,61] [] 0 0 (by decide)),(R Xdr u120 120),(R Xdr u120 120)⟩⟩,⟨⟨(R (R Xue u8 8) u14 14),XsQ,(zp false [6,17,33] [] 0 0 (by decide)),(R (R Xue u8 8) u14 14)⟩,⟨Xbq,(R XqR u8 8),Xbq,Xbq⟩,⟨Xbp,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u87 87),Xbp,Xbp⟩,⟨Xkf,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),Xkf,Xkf⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),(R (zp false [17,30,39] [] 0 0 (by decide)) u31 31),bk107.1.1.1.2.1.1⟩,⟨Xbm,(zp true [11,26,31] [] 0 0 (by decide)),Xbm,Xbm⟩,⟨(R u109 (R u78 Xkg 78) 109),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Xkg 78) 109),(R u109 (R u78 Xkg 78) 109)⟩,⟨(R Xkh u64 64),(zp false [23,33] [40] 1 0 (by decide)),(R Xkh u64 64),(R Xkh u64 64)⟩⟩,⟨⟨(R Xug u20 20),(zp true [31,35] [32] 0 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R Xug u20 20)⟩,⟨Xki,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u79 79),Xki,Xki⟩,⟨Xgs,(R (zp true [26,55,61] [] 0 0 (by decide)) u120 120),Xgs,Xgs⟩,⟨Xfy,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Xfy,Xfy⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,XqO,(R (R (zp false [5,18,30] [] 0 0 (by decide)) u31 31) u70 70),bk65.2.1.1.2.2.2⟩,⟨(R (R Xui u87 87) u120 120),(R (R XrF u8 8) u20 20),(R (R (zp false [30,54,63] [] 0 0 (by decide)) u31 31) u64 64),(R (R Xui u87 87) u120 120)⟩,⟨Xkj,(R (R (zp true [19,22,41] [] 0 0 (by decide)) u20 20) u87 87),Xkj,Xkj⟩,⟨(R u63 XeR 63),(R (R (zp true [41,47,55] [] 0 0 (by decide)) u112 112) u120 120),(R u63 XeR 63),(R u63 XeR 63)⟩⟩,⟨⟨(R (R Xes u79 79) u87 87),(R (R Xrk u8 8) u79 79),(zp false [6,24,39] [] 0 0 (by decide)),(R (R Xes u79 79) u87 87)⟩,⟨(R u90 Xkk 90),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u112 112),(R u90 Xkk 90),(R u90 Xkk 90)⟩,⟨Xkl,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),Xkl,Xkl⟩,⟨XfB,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),XfB,XfB⟩⟩,⟨⟨(R u80 Xuj 80),(R (zp true [19,31] [16] 0 0 (by decide)) u20 20),(zp false [18,23,54] [] 0 0 (by decide)),(R u80 Xuj 80)⟩,⟨(R u49 Xkm 49),(zp true [11,31,35] [] 0 0 (by decide)),(R u49 Xkm 49),(R u49 Xkm 49)⟩,⟨(R u49 Xkn 49),(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),(R u49 Xkn 49),(R u49 Xkn 49)⟩,⟨(R (R (R Xko u112 112) u120 120) u127 127),(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),(R (R (R Xko u112 112) u120 120) u127 127),(R (R (R Xko u112 112) u120 120) u127 127)⟩⟩,⟨⟨Xgb,(zp true [35,59] [32] 0 1 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Xgb⟩,⟨XbB,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87),XbB,XbB⟩,⟨XeM,(R (zp true [28,38,55] [] 0 0 (by decide)) u120 120),XeM,XeM⟩,⟨Xkp,(zp false [3,6,33] [] 0 0 (by decide)),Xkp,Xkp⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,Xrm,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.1⟩,⟨(R Xul u22 22),(R (R (zp true [47,55] [32] 0 0 (by decide)) u112 112) u120 120),(zp false [27,33,53] [] 0 0 (by decide)),(R Xul u22 22)⟩,⟨Xkq,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u79 79) u112 112),Xkq,Xkq⟩,⟨Xgi,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Xgi,Xgi⟩⟩,⟨⟨Xum,(zb 51 5 (by decide)),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Xum⟩,⟨(R u90 Xun 90),(R XsE u8 8),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R u90 Xun 90)⟩,⟨(R u109 Xcl 109),(R (zp true [19,31,38] [] 0 0 (by decide)) u20 20),(R u109 Xcl 109),(R u109 Xcl 109)⟩,⟨(R Xeq u64 64),(zp false [3,39] [40] 1 0 (by decide)),(R Xeq u64 64),(R Xeq u64 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [11,14] [32] 0 0 (by decide)) u79 79),(zp false [6,53,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.1⟩,⟨(R Xkr u31 31),(R (zp true [11,19,26] [] 0 0 (by decide)) u20 20),(R Xkr u31 31),(R Xkr u31 31)⟩,⟨(R (R u45 XgM 45) u47 47),(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),(R (R u45 XgM 45) u47 47),(R (R u45 XgM 45) u47 47)⟩,⟨Xks,(zp false [18,27] [40] 1 0 (by decide)),Xks,Xks⟩⟩,⟨⟨(R u80 (R u78 Xup 78) 80),(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),(R (zp false [20,30,39] [] 0 0 (by decide)) u31 31),(R u80 (R u78 Xup 78) 80)⟩,⟨Xkt,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Xkt,Xkt⟩,⟨Xet,(zp true [26,28,41] [] 0 0 (by decide)),Xet,Xet⟩,⟨XaP,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),XaP,XaP⟩⟩⟩,⟨⟨⟨(R u65 XdE 65),Xqk,(zp false [3,33,54] [] 0 0 (by decide)),(R u65 XdE 65)⟩,⟨(R (R XcO u70 70) u94 94),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u112 112),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u31 31) u94 94),(R (R XcO u70 70) u94 94)⟩,⟨(R XaL u70 70),(R (zp true [14,38,61] [] 0 0 (by decide)) u79 79),(R XaL u70 70),(R XaL u70 70)⟩,⟨(R Xku u22 22),(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),(R Xku u22 22),(R Xku u22 22)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 57 3 (by decide)),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk1.2.2.1.2.1.2⟩,⟨(R Xkv u31 31),(R XsH u8 8),(R Xkv u31 31),(R Xkv u31 31)⟩,⟨Xkw,(R (zp true [19,38,61] [] 0 0 (by decide)) u20 20),Xkw,Xkw⟩,⟨Xkx,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),Xkx,Xkx⟩⟩,⟨⟨(R u90 Xur 90),Xqw,(zp false [17,18,39] [] 0 0 (by decide)),(R u90 Xur 90)⟩,⟨(R (R Xky u22 22) u26 26),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R (R Xky u22 22) u26 26),(R (R Xky u22 22) u26 26)⟩,⟨Xkz,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u22 22) u120 120),Xkz,Xkz⟩,⟨XfU,(zp false [20,39] [40] 1 0 (by decide)),XfU,XfU⟩⟩,⟨⟨(R u90 XdW 90),(zp true [26,38] [16] 0 0 (by decide)),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u31 31) u94 94),(R u90 XdW 90)⟩,⟨XaR,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u20 20) u79 79),XaR,XaR⟩,⟨XkA,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),XkA,XkA⟩,⟨XkB,(zp false [33,51] [40] 1 0 (by decide)),XkB,XkB⟩⟩⟩,⟨⟨⟨XdU,Xsw,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),XdU⟩,⟨(R Xus u31 31),(R (R XsA u8 8) u79 79),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R Xus u31 31)⟩,⟨Xad,(R (R (zp true [19,21,38] [] 0 0 (by decide)) u20 20) u22 22),Xad,Xad⟩,⟨XeB,(zp true [37,41,61] [] 0 0 (by decide)),XeB,XeB⟩⟩,⟨⟨(R (R (R Xut u8 8) u14 14) u22 22),Xsi,(zp false [6,18,23] [] 0 0 (by decide)),(R (R (R Xut u8 8) u14 14) u22 22)⟩,⟨XaT,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u112 112),XaT,XaT⟩,⟨XkC,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u22 22) u87 87),XkC,XkC⟩,⟨XkD,(zp false [6,23] [46] 0 1 (by decide)),XkD,XkD⟩⟩,⟨⟨XfC,(R (R (zp true [14,47] [16] 1 0 (by decide)) u79 79) u112 112),(zp false [17,39,51] [] 0 0 (by decide)),XfC⟩,⟨(R (R (R XaO u16 16) u31 31) u64 64),(R (zp true [11,26,55] [] 0 0 (by decide)) u120 120),(R (R (R XaO u16 16) u31 31) u64 64),(R (R (R XaO u16 16) u31 31) u64 64)⟩,⟨(R (R (R XkE u16 16) u47 47) u64 64),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R (R (R XkE u16 16) u47 47) u64 64),(R (R (R XkE u16 16) u47 47) u64 64)⟩,⟨XkF,(zp false [23,54] [46] 0 1 (by decide)),XkF,XkF⟩⟩,⟨⟨XfM,(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),(zp false [23,39,51] [] 0 0 (by decide)),XfM⟩,⟨XkG,(R (R (zp true [14,21,41] [] 0 0 (by decide)) u22 22) u79 79),XkG,XkG⟩,⟨XkH,(zp true [28,31,38] [] 0 0 (by decide)),XkH,XkH⟩,⟨XfO,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),XfO,XfO⟩⟩⟩,⟨⟨⟨XgC,(zb 47 1 (by decide)),(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),XgC⟩,⟨(R Xuu u26 26),(R (R XrQ u8 8) u22 22),(zp false [33,39,54] [] 0 0 (by decide)),(R Xuu u26 26)⟩,⟨(R XkI u8 8),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u20 20) u87 87),(R XkI u8 8),(R XkI u8 8)⟩,⟨(R (R XkJ u87 87) u120 120),(R (zp true [41,55,61] [] 0 0 (by decide)) u120 120),(R (R XkJ u87 87) u120 120),(R (R XkJ u87 87) u120 120)⟩⟩,⟨⟨(R (R Xdy u79 79) u87 87),(R (zp true [7,28] [32] 0 0 (by decide)) u8 8),(R (R (zp false [6,29,30] [] 0 0 (by decide)) u31 31) u94 94),(R (R Xdy u79 79) u87 87)⟩,⟨XaE,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u20 20) u79 79),XaE,XaE⟩,⟨Xch,(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),Xch,Xch⟩,⟨XfR,(zp false [17,23] [40] 1 0 (by decide)),XfR,XfR⟩⟩,⟨⟨XdR,(R (zp true [19,59] [32] 0 1 (by decide)) u20 20),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),XdR⟩,⟨(R u113 XaX 113),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R u113 XaX 113),(R u113 XaX 113)⟩,⟨XeU,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),XeU,XeU⟩,⟨(R (R (R XkK u112 112) u120 120) u127 127),(zp false [27,33] [40] 1 0 (by decide)),(R (R (R XkK u112 112) u120 120) u127 127),(R (R (R XkK u112 112) u120 120) u127 127)⟩⟩,⟨⟨Xhf,(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Xhf⟩,⟨XkL,(R Xsu u79 79),XkL,XkL⟩,⟨XkM,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u112 112) u120 120),XkM,XkM⟩,⟨XkN,(zp false [3,6,57] [] 0 0 (by decide)),XkN,XkN⟩⟩⟩⟩,⟨⟨⟨⟨Xej,(zb 28 0 (by decide)),(R (R (zp false [3,29,30] [] 0 0 (by decide)) u31 31) u94 94),Xej⟩,⟨XcC,(R (zp true [47,61] [32] 0 0 (by decide)) u112 112),(zp false [27,39,53] [] 0 0 (by decide)),XcC⟩,⟨XkO,(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79),XkO,XkO⟩,⟨XkP,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u112 112) u120 120),XkP,XkP⟩⟩,⟨⟨Xuv,(zb 53 4 (by decide)),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Xuv⟩,⟨(R u90 Xuw 90),(R Xqc u8 8),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),(R u90 Xuw 90)⟩,⟨XkQ,(R (zp true [19,31,59] [] 0 0 (by decide)) u20 20),XkQ,XkQ⟩,⟨XkR,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),XkR,XkR⟩⟩,⟨⟨XfP,(zp true [11,28] [32] 0 1 (by decide)),(zp false [9,18,39] [] 0 0 (by decide)),XfP⟩,⟨XkS,(R (zp true [11,19,59] [] 0 0 (by decide)) u20 20),XkS,XkS⟩,⟨XkT,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u22 22) u120 120),XkT,XkT⟩,⟨Xfm,(R (zp false [18,30] [46] 0 1 (by decide)) u31 31),Xfm,Xfm⟩⟩,⟨⟨(R u49 XeA 49),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R u49 XeA 49)⟩,⟨XkU,(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),XkU,XkU⟩,⟨XkV,(zp true [26,31,35] [] 0 0 (by decide)),XkV,XkV⟩,⟨XkW,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),XkW,XkW⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 2 (by decide)),(zp false [3,39,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R (R Xcy u70 70) u94 94),(R (R (R XqH u8 8) u20 20) u79 79),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R (R Xcy u70 70) u94 94)⟩,⟨(R XbT u70 70),(R (R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112) u120 120),(R XbT u70 70),(R XbT u70 70)⟩,⟨XkX,(R (zp true [35,41,55] [] 0 0 (by decide)) u120 120),XkX,XkX⟩⟩,⟨⟨bk1.2.2.1.2.2.2,XrW,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk1.2.2.1.2.2.2⟩,⟨(R XkY u31 31),(R (R XpW u8 8) u120 120),(R XkY u31 31),(R XkY u31 31)⟩,⟨Xce,(R (zp true [19,41,61] [] 0 0 (by decide)) u20 20),Xce,Xce⟩,⟨(R XkZ u26 26),(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),(R XkZ u26 26),(R XkZ u26 26)⟩⟩,⟨⟨(R u90 (R u78 Xed 78) 90),(R (R (zp true [14,21] [16] 1 0 (by decide)) u22 22) u79 79),(zp false [17,23,54] [] 0 0 (by decide)),(R u90 (R u78 Xed 78) 90)⟩,⟨Xla,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Xla,Xla⟩,⟨Xff,(R (zp true [22,26,37] [] 0 0 (by decide)) u87 87),Xff,Xff⟩,⟨Xhn,(zp false [20,57] [40] 1 0 (by decide)),Xhn,Xhn⟩⟩,⟨⟨(R u90 Xdf 90),(zp true [28,31] [16] 1 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u90 Xdf 90)⟩,⟨Xlb,(R (R (zp true [14,19,38] [] 0 0 (by decide)) u20 20) u79 79),Xlb,Xlb⟩,⟨Xlc,(R (zp true [26,38,55] [] 0 0 (by decide)) u120 120),Xlc,Xlc⟩,⟨Xld,(zp false [39,54] [46] 0 1 (by decide)),Xld,Xld⟩⟩⟩,⟨⟨⟨Xfe,(zb 39 4 (by decide)),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),Xfe⟩,⟨(R (R Xuz u20 20) u22 22),(R (R XsK u8 8) u20 20),(R (zp false [30,33,51] [] 0 0 (by decide)) u31 31),(R (R Xuz u20 20) u22 22)⟩,⟨Xaj,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u20 20) u22 22),Xaj,Xaj⟩,⟨Xle,(R (zp true [37,55,59] [] 0 0 (by decide)) u120 120),Xle,Xle⟩⟩,⟨⟨XuA,Xss,(zp false [6,20,23] [] 0 0 (by decide)),XuA⟩,⟨Xav,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u112 112),Xav,Xav⟩,⟨XaS,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u22 22) u87 87),XaS,XaS⟩,⟨Xgq,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Xgq,Xgq⟩⟩,⟨⟨XuB,(R Xsd u79 79),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),XuB⟩,⟨Xlf,(zp true [11,28,35] [] 0 0 (by decide)),Xlf,Xlf⟩,⟨Xdu,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Xdu,Xdu⟩,⟨(R Xdd u94 94),(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),(R Xdd u94 94),(R Xdd u94 94)⟩⟩,⟨⟨XuC,(zp true [31,59] [16] 0 0 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),XuC⟩,⟨Xlg,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u22 22) u79 79),Xlg,Xlg⟩,⟨Xlh,(zp true [28,31,59] [] 0 0 (by decide)),Xlh,Xlh⟩,⟨Xli,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Xli,Xli⟩⟩⟩,⟨⟨⟨XuD,XcU,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u31 31) u70 70),XuD⟩,⟨(R u90 XcW 90),(R (R Xrl u8 8) u22 22),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),(R u90 XcW 90)⟩,⟨Xlj,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u20 20) u112 112),Xlj,Xlj⟩,⟨Xgm,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Xgm,Xgm⟩⟩,⟨⟨(R u80 XuE 80),(R (zp true [7,41] [16] 1 0 (by decide)) u8 8),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u80 XuE 80)⟩,⟨(R u90 Xlk 90),(R (zp true [11,14,28] [] 0 0 (by decide)) u79 79),(R u90 Xlk 90),(R u90 Xlk 90)⟩,⟨Xll,(R (zp true [21,28,59] [] 0 0 (by decide)) u22 22),Xll,Xll⟩,⟨Xlm,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Xlm,Xlm⟩⟩,⟨⟨(R u109 (R u78 Xeg 78) 109),(R (zp true [21,26] [32] 0 0 (by decide)) u22 22),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Xeg 78) 109)⟩,⟨Xln,(zp true [11,35,38] [] 0 0 (by decide)),Xln,Xln⟩,⟨Xea,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Xea,Xea⟩,⟨XeS,(zp false [27,53] [40] 1 0 (by decide)),XeS,XeS⟩⟩,⟨⟨XuF,(R (zp true [38,55] [32] 0 1 (by decide)) u120 120),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u31 31) u94 94),XuF⟩,⟨XbK,(R (zp true [14,28,31] [] 0 0 (by decide)) u79 79),XbK,XbK⟩,⟨(R Xlo u120 120),(R (zp true [28,55,61] [] 0 0 (by decide)) u120 120),(R Xlo u120 120),(R Xlo u120 120)⟩,⟨Xlp,(zp false [3,17,23] [] 0 0 (by decide)),Xlp,Xlp⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 29 2 (by decide)),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R XuH u87 87),(zp true [59,61] [32] 0 1 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),(R XuH u87 87)⟩,⟨Xlq,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Xlq,Xlq⟩,⟨Xlr,(R (zp true [31,55,61] [] 0 0 (by decide)) u120 120),Xlr,Xlr⟩⟩,⟨⟨XuI,XqX,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),XuI⟩,⟨(R (R u90 XbJ 90) u94 94),(R Xso u8 8),(R (R u90 XbJ 90) u94 94),(R (R u90 XbJ 90) u94 94)⟩,⟨XaQ,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u20 20) u120 120),XaQ,XaQ⟩,⟨Xls,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Xls,Xls⟩⟩,⟨⟨(R (R XuJ u14 14) u26 26),(zp true [11,41] [16] 1 0 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R (R XuJ u14 14) u26 26)⟩,⟨Xlt,(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),Xlt,Xlt⟩,⟨Xlu,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u22 22) u120 120),Xlu,Xlu⟩,⟨Xex,(zp false [20,23] [40] 1 0 (by decide)),Xex,Xex⟩⟩,⟨⟨(R u113 XeQ 113),(R Xqe u87 87),(zp false [23,24,39] [] 0 0 (by decide)),(R u113 XeQ 113)⟩,⟨Xbo,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Xbo,Xbo⟩,⟨XgH,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),XgH,XgH⟩,⟨Xlv,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),Xlv,Xlv⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 34 0 (by decide)),(zp false [3,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨XcH,(R (R XqQ u8 8) u79 79),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),XcH⟩,⟨(R Xlw u47 47),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u79 79) u120 120),(R Xlw u47 47),(R Xlw u47 47)⟩,⟨Xem,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Xem,Xem⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 59 5 (by decide)),(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),bk65.2.1.2.2.2.2⟩,⟨XaK,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),XaK,XaK⟩,⟨Xcn,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u20 20) u120 120),Xcn,Xcn⟩,⟨(R u90 XgS 90),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R u90 XgS 90),(R u90 XgS 90)⟩⟩,⟨⟨Xhw,(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Xhw⟩,⟨(R (R (R Xae u79 79) u87 87) u127 127),(R (R (zp true [11,22,55] [] 0 0 (by decide)) u87 87) u120 120),(R (R (R Xae u79 79) u87 87) u127 127),(R (R (R Xae u79 79) u87 87) u127 127)⟩,⟨Xlx,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Xlx,Xlx⟩,⟨(R Xei u64 64),(zp false [23,27] [40] 1 0 (by decide)),(R Xei u64 64),(R Xei u64 64)⟩⟩,⟨⟨XuM,(R (zp true [28,47] [16] 0 0 (by decide)) u112 112),(R (zp false [23,30,51] [] 0 0 (by decide)) u31 31),XuM⟩,⟨Xly,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u20 20) u79 79),Xly,Xly⟩,⟨Xgf,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u112 112) u120 120),Xgf,Xgf⟩,⟨Xhs,(zp false [53,57] [40] 1 0 (by decide)),Xhs,Xhs⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,Xsc,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk1.2.1.1.2.2.1⟩,⟨XuO,(R (R Xsj u8 8) u20 20),(R (zp false [30,39,54] [] 0 0 (by decide)) u31 31),XuO⟩,⟨Xbt,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u20 20) u87 87),Xbt,Xbt⟩,⟨(R u63 Xlz 63),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u112 112) u120 120),(R u63 Xlz 63),(R u63 Xlz 63)⟩⟩,⟨⟨(R XuP u8 8),(R XrO u8 8),(zp false [6,23,39] [] 0 0 (by decide)),(R XuP u8 8)⟩,⟨(R (R XlA u20 20) u26 26),(R XpY u8 8),(R (R XlA u20 20) u26 26),(R (R XlA u20 20) u26 26)⟩,⟨XlB,(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),XlB,XlB⟩,⟨XlC,(zp false [6,53] [40] 1 0 (by decide)),XlC,XlC⟩⟩,⟨⟨(R XfS u16 16),(R (R (zp true [19,21] [32] 0 1 (by decide)) u20 20) u22 22),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R XfS u16 16)⟩,⟨(R u80 XlD 80),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R u80 XlD 80),(R u80 XlD 80)⟩,⟨XlE,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),XlE,XlE⟩,⟨(R (R u63 (R (R Xds u31 31) u47 47) 63) u64 64),(zp false [24,33] [40] 1 0 (by decide)),(R (R u63 (R (R Xds u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Xds u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨XuQ,(zp true [35,41] [32] 0 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),XuQ⟩,⟨XlF,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u79 79) u87 87),XlF,XlF⟩,⟨(R XgJ u20 20),(R (zp true [28,35,55] [] 0 0 (by decide)) u120 120),(R XgJ u20 20),(R XgJ u20 20)⟩,⟨XgT,(zp false [3,6,17] [] 0 0 (by decide)),XgT,XgT⟩⟩⟩,⟨⟨⟨(R (R XuR u8 8) u20 20),(zb 48 3 (by decide)),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R (R XuR u8 8) u20 20)⟩,⟨(R u90 XcP 90),(R (R XpZ u8 8) u22 22),(zp false [39,51,53] [] 0 0 (by decide)),(R u90 XcP 90)⟩,⟨(R (R XlG u112 112) u120 120),(R (zp true [19,28,37] [] 0 0 (by decide)) u20 20),(R (R XlG u112 112) u120 120),(R (R XlG u112 112) u120 120)⟩,⟨XlH,(zp false [3,20] [40] 1 0 (by decide)),XlH,XlH⟩⟩,⟨⟨(R u80 XuS 80),(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u112 112),(zp false [6,33,39] [] 0 0 (by decide)),(R u80 XuS 80)⟩,⟨XlI,(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),XlI,XlI⟩,⟨XlJ,(R (zp true [21,31,41] [] 0 0 (by decide)) u22 22),XlJ,XlJ⟩,⟨(R XlK u64 64),(zp false [17,51] [46] 0 1 (by decide)),(R XlK u64 64),(R XlK u64 64)⟩⟩,⟨⟨(R u80 (R u78 XuT 78) 80),(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),(zp false [20,23,33] [] 0 0 (by decide)),(R u80 (R u78 XuT 78) 80)⟩,⟨XlL,(zp true [11,35,59] [] 0 0 (by decide)),XlL,XlL⟩,⟨XlM,(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112) u120 120),XlM,XlM⟩,⟨XlN,(zp false [27,57] [46] 0 1 (by decide)),XlN,XlN⟩⟩,⟨⟨XuU,(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),XuU⟩,⟨Xbj,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u112 112),Xbj,Xbj⟩,⟨XlO,(R (zp true [31,35,55] [] 0 0 (by decide)) u120 120),XlO,XlO⟩,⟨XlP,(zp false [3,18,23] [] 0 0 (by decide)),XlP,XlP⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 24 4 (by decide)),(zp false [3,23,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨XuW,(zp true [41,59] [32] 0 1 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u31 31),XuW⟩,⟨XlQ,(R (zp true [14,31,37] [] 0 0 (by decide)) u79 79),XlQ,XlQ⟩,⟨XlR,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),XlR,XlR⟩⟩,⟨⟨(R (R XuX u8 8) u20 20),Xqm,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u31 31) u70 70),(R (R XuX u8 8) u20 20)⟩,⟨(R u90 XuY 90),(R (R (R Xqu u8 8) u87 87) u120 120),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),(R u90 XuY 90)⟩,⟨(R u45 XlS 45),(R (zp true [19,28,59] [] 0 0 (by decide)) u20 20),(R u45 XlS 45),(R u45 XlS 45)⟩,⟨XlT,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),XlT,XlT⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R Xqb u8 8),(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk1.2.2.2.2.2.2⟩,⟨XlU,(R (zp true [11,14,61] [] 0 0 (by decide)) u79 79),XlU,XlU⟩,⟨Xdp,(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),Xdp,Xdp⟩,⟨XlV,(zp false [18,23] [40] 1 0 (by decide)),XlV,XlV⟩⟩,⟨⟨(R (R (R Xdq u16 16) u31 31) u47 47),(R (R (zp true [21,47] [16] 1 0 (by decide)) u22 22) u112 112),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R (R Xdq u16 16) u31 31) u47 47)⟩,⟨XlW,(zp true [11,37,59] [] 0 0 (by decide)),XlW,XlW⟩,⟨XlX,(zp true [26,28,31] [] 0 0 (by decide)),XlX,XlX⟩,⟨Xcq,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Xcq,Xcq⟩⟩⟩,⟨⟨⟨Xey,XqM,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u31 31) u64 64),Xey⟩,⟨Xcv,(R Xqy u8 8),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u31 31) u94 94),Xcv⟩,⟨XlY,(R (zp true [14,37,61] [] 0 0 (by decide)) u79 79),XlY,XlY⟩,⟨XhA,(zp true [35,37,61] [] 0 0 (by decide)),XhA,XhA⟩⟩,⟨⟨Xva,(zb 57 0 (by decide)),(R (zp false [5,33,54] [] 0 0 (by decide)) u70 70),Xva⟩,⟨XlZ,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u112 112),XlZ,XlZ⟩,⟨XaY,(R (zp true [19,37,61] [] 0 0 (by decide)) u20 20),XaY,XaY⟩,⟨Xma,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Xma,Xma⟩⟩,⟨⟨(R u78 Xvb 78),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),(R u78 Xvb 78)⟩,⟨(R Xbc u94 94),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u22 22) u120 120),(R Xbc u94 94),(R Xbc u94 94)⟩,⟨Xmb,(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u112 112) u120 120),Xmb,Xmb⟩,⟨(R u63 Xmc 63),(R (zp false [20,30] [40] 1 0 (by decide)) u31 31),(R u63 Xmc 63),(R u63 Xmc 63)⟩⟩,⟨⟨(R (R (R Xvc u20 20) u22 22) u26 26),(zp true [26,28] [32] 0 0 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),(R (R (R Xvc u20 20) u22 22) u26 26)⟩,⟨Xam,(R (R (R (zp true [14,19,21] [] 0 0 (by decide)) u20 20) u22 22) u79 79),Xam,Xam⟩,⟨XgV,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),XgV,XgV⟩,⟨Xmd,(R (R (zp false [30,63] [40] 1 0 (by decide)) u31 31) u64 64),Xmd,Xmd⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 3 (by decide)),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.2.2⟩,⟨Xve,(R (R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u79 79) u112 112),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Xve⟩,⟨Xme,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u20 20) u22 22),Xme,Xme⟩,⟨(R Xmf u120 120),(R (zp true [37,38,55] [] 0 0 (by decide)) u120 120),(R Xmf u120 120),(R Xmf u120 120)⟩⟩,⟨⟨(R (R Xvf u8 8) u22 22),Xcq,(zp false [6,17,39] [] 0 0 (by decide)),(R (R Xvf u8 8) u22 22)⟩,⟨Xmg,(R XrD u8 8),Xmg,Xmg⟩,⟨XbS,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u22 22) u87 87),XbS,XbS⟩,⟨(R u90 XdM 90),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R u90 XdM 90),(R u90 XdM 90)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u79 79),(R (R (zp false [17,30,63] [] 0 0 (by decide)) u31 31) u64 64),bk107.1.1.1.1.2.1⟩,⟨(R (R Xmh u31 31) u64 64),(zp true [11,26,37] [] 0 0 (by decide)),(R (R Xmh u31 31) u64 64),(R (R Xmh u31 31) u64 64)⟩,⟨(R u109 Xmi 109),(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),(R u109 Xmi 109),(R u109 Xmi 109)⟩,⟨Xmj,(zp false [23,39] [40] 1 0 (by decide)),Xmj,Xmj⟩⟩,⟨⟨Xvh,(zp true [31,38] [32] 0 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Xvh⟩,⟨Xat,(R (R (zp true [14,21,35] [] 0 0 (by decide)) u22 22) u79 79),Xat,Xat⟩,⟨Xmk,(zp true [26,59,61] [] 0 0 (by decide)),Xmk,Xmk⟩,⟨XgF,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),XgF,XgF⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 44 2 (by decide)),(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),bk65.2.1.2.1.1⟩,⟨(R (R XcK u87 87) u120 120),(R (R (R Xst u8 8) u22 22) u87 87),(R (R (zp false [30,57,63] [] 0 0 (by decide)) u31 31) u64 64),(R (R XcK u87 87) u120 120)⟩,⟨XbV,(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u20 20) u87 87) u112 112),XbV,XbV⟩,⟨Xml,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Xml,Xml⟩⟩,⟨⟨(R Xvj u87 87),(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u87 87),(zp false [6,24,54] [] 0 0 (by decide)),(R Xvj u87 87)⟩,⟨(R u90 Xac 90),(R (R Xrw u8 8) u120 120),(R u90 Xac 90),(R u90 Xac 90)⟩,⟨Xmm,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u22 22) u120 120),Xmm,Xmm⟩,⟨XgI,(zp false [9,39] [40] 0 0 (by decide)),XgI,XgI⟩⟩,⟨⟨Xvk,(R (zp true [19,35] [16] 0 0 (by decide)) u20 20),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Xvk⟩,⟨(R u49 XbW 49),(zp true [11,31,37] [] 0 0 (by decide)),(R u49 XbW 49),(R u49 XbW 49)⟩,⟨XfL,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),XfL,XfL⟩,⟨(R (R XdI u120 120) u127 127),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R (R XdI u120 120) u127 127),(R (R XdI u120 120) u127 127)⟩⟩,⟨⟨Xvl,(zp true [35,61] [32] 0 1 (by decide)),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xvl⟩,⟨Xmn,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u79 79) u87 87),Xmn,Xmn⟩,⟨Xmo,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Xmo,Xmo⟩,⟨XeX,(zp false [3,6,39] [] 0 0 (by decide)),XeX,XeX⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 27 0 (by decide)),(zp false [3,24,39] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R XcJ u22 22),(R (R (zp true [47,55] [32] 0 1 (by decide)) u112 112) u120 120),(zp false [27,33,54] [] 0 0 (by decide)),(R XcJ u22 22)⟩,⟨Xmp,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u79 79) u120 120),Xmp,Xmp⟩,⟨Xhm,(R (zp true [31,41,55] [] 0 0 (by decide)) u120 120),Xhm,Xhm⟩⟩,⟨⟨Xvn,(zb 53 0 (by decide)),(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Xvn⟩,⟨(R u90 Xvo 90),(R XqD u8 8),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R u90 Xvo 90)⟩,⟨(R u109 Xaf 109),(R (zp true [19,31,41] [] 0 0 (by decide)) u20 20),(R u109 Xaf 109),(R u109 Xaf 109)⟩,⟨(R Xfx u64 64),(zp false [3,39] [46] 0 1 (by decide)),(R Xfx u64 64),(R Xfx u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R Xsm u79 79),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.2.2.1⟩,⟨(R XaM u31 31),(R (zp true [11,19,28] [] 0 0 (by decide)) u20 20),(R XaM u31 31),(R XaM u31 31)⟩,⟨Xmq,(R (zp true [21,37,38] [] 0 0 (by decide)) u22 22),Xmq,Xmq⟩,⟨Xmr,(zp false [18,27] [46] 0 1 (by decide)),Xmr,Xmr⟩⟩,⟨⟨(R u80 (R u78 Xvq 78) 80),(R (zp true [22,28] [32] 0 0 (by decide)) u87 87),(R (zp false [20,30,54] [] 0 0 (by decide)) u31 31),(R u80 (R u78 Xvq 78) 80)⟩,⟨Xms,(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),Xms,Xms⟩,⟨Xmt,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),Xmt,Xmt⟩,⟨Xcs,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Xcs,Xcs⟩⟩⟩,⟨⟨⟨Xvr,XaP,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Xvr⟩,⟨(R Xvs u94 94),(R (R Xsf u8 8) u120 120),(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u31 31) u64 64) u94 94),(R Xvs u94 94)⟩,⟨(R Xmu u70 70),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u112 112),(R Xmu u70 70),(R Xmu u70 70)⟩,⟨(R Xmv u22 22),(zp true [35,38,59] [] 0 0 (by decide)),(R Xmv u22 22),(R Xmv u22 22)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 57 4 (by decide)),(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk1.2.2.1.1.2.1⟩,⟨(R Xbi u31 31),(R XqG u8 8),(R Xbi u31 31),(R Xbi u31 31)⟩,⟨Xmw,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u20 20) u112 112),Xmw,Xmw⟩,⟨Xmx,(R (R (zp false [5,30] [40] 1 0 (by decide)) u31 31) u70 70),Xmx,Xmx⟩⟩,⟨⟨(R u90 Xvu 90),(zp true [11,61] [16] 0 0 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),(R u90 Xvu 90)⟩,⟨(R (R Xmy u14 14) u26 26),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R (R Xmy u14 14) u26 26),(R (R Xmy u14 14) u26 26)⟩,⟨Xmz,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u22 22) u120 120),Xmz,Xmz⟩,⟨XgY,(zp false [20,51] [40] 1 0 (by decide)),XgY,XgY⟩⟩,⟨⟨Xvv,(R (zp true [26,47] [16] 0 0 (by decide)) u112 112),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Xvv⟩,⟨Xbu,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u20 20) u79 79),Xbu,Xbu⟩,⟨XdP,(R (zp true [26,37,55] [] 0 0 (by decide)) u120 120),XdP,XdP⟩,⟨XmA,(zp false [33,57] [40] 1 0 (by decide)),XmA,XmA⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 4 (by decide)),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.2.1⟩,⟨XcZ,(R (R (R Xqz u8 8) u20 20) u22 22),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),XcZ⟩,⟨XaF,(R (R (zp true [19,21,41] [] 0 0 (by decide)) u20 20) u22 22),XaF,XaF⟩,⟨(R u63 XmB 63),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u112 112) u120 120),(R u63 XmB 63),(R u63 XmB 63)⟩⟩,⟨⟨Xgo,Xcs,(zp false [6,18,39] [] 0 0 (by decide)),Xgo⟩,⟨XmC,(R (R Xqp u8 8) u120 120),XmC,XmC⟩,⟨XmD,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u22 22) u87 87),XmD,XmD⟩,⟨(R u90 Xhg 90),(zp false [6,24] [40] 1 0 (by decide)),(R u90 Xhg 90),(R u90 Xhg 90)⟩⟩,⟨⟨Xvx,(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112),(zp false [17,39,53] [] 0 0 (by decide)),Xvx⟩,⟨(R u80 XmE 80),(zp true [11,26,59] [] 0 0 (by decide)),(R u80 XmE 80),(R u80 XmE 80)⟩,⟨(R (R (R XmF u16 16) u47 47) u64 64),(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),(R (R (R XmF u16 16) u47 47) u64 64),(R (R (R XmF u16 16) u47 47) u64 64)⟩,⟨XmG,(zp false [23,57] [40] 1 0 (by decide)),XmG,XmG⟩⟩,⟨⟨(R Xvy u87 87),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(zp false [23,39,53] [] 0 0 (by decide)),(R Xvy u87 87)⟩,⟨XmH,(R (R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u79 79) u112 112),XmH,XmH⟩,⟨Xdm,(zp true [28,31,41] [] 0 0 (by decide)),Xdm,Xdm⟩,⟨XmI,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),XmI,XmI⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 2 (by decide)),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk65.2.1.1.2.2.1⟩,⟨(R XcD u26 26),(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R XcD u26 26)⟩,⟨(R XmJ u8 8),(R (zp true [19,26,28] [] 0 0 (by decide)) u20 20),(R XmJ u8 8),(R XmJ u8 8)⟩,⟨(R (R (R Xhc u87 87) u120 120) u127 127),(zp true [41,59,61] [] 0 0 (by decide)),(R (R (R Xhc u87 87) u120 120) u127 127),(R (R (R Xhc u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u80 XvA 80),(R Xqj u8 8),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u80 XvA 80)⟩,⟨XmK,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u22 22) u79 79),XmK,XmK⟩,⟨XaB,(R (zp true [21,28,41] [] 0 0 (by decide)) u22 22),XaB,XaB⟩,⟨XdQ,(zp false [17,23] [46] 0 1 (by decide)),XdQ,XdQ⟩⟩,⟨⟨Xfb,(R (R (zp true [21,22] [16] 0 0 (by decide)) u22 22) u87 87),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xfb⟩,⟨(R u113 Xbz 113),(R (zp true [11,31,55] [] 0 0 (by decide)) u120 120),(R u113 Xbz 113),(R u113 Xbz 113)⟩,⟨XmL,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u87 87) u120 120),XmL,XmL⟩,⟨(R (R XmM u112 112) u120 120),(zp false [27,33] [46] 0 1 (by decide)),(R (R XmM u112 112) u120 120),(R (R XmM u112 112) u120 120)⟩⟩,⟨⟨Xeb,(zp true [37,59] [32] 0 1 (by decide)),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Xeb⟩,⟨XaA,(R (zp true [14,26,37] [] 0 0 (by decide)) u79 79),XaA,XaA⟩,⟨XgX,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),XgX,XgX⟩,⟨XmN,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),XmN,XmN⟩⟩⟩⟩,⟨⟨⟨⟨Xfq,XrZ,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Xfq⟩,⟨XvB,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(zp false [27,39,54] [] 0 0 (by decide)),XvB⟩,⟨XmO,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),XmO,XmO⟩,⟨Xfo,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Xfo,Xfo⟩⟩,⟨⟨XvC,(zb 53 5 (by decide)),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),XvC⟩,⟨(R u90 Xcf 90),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u112 112),(R u90 Xcf 90),(R u90 Xcf 90)⟩,⟨Xbn,(R (zp true [19,31,61] [] 0 0 (by decide)) u20 20),Xbn,Xbn⟩,⟨XmP,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),XmP,XmP⟩⟩,⟨⟨XgU,(zp true [11,31] [32] 0 1 (by decide)),(zp false [9,23,39] [] 0 0 (by decide)),XgU⟩,⟨XbU,(R (zp true [11,19,61] [] 0 0 (by decide)) u20 20),XbU,XbU⟩,⟨XmQ,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),XmQ,XmQ⟩,⟨Xgt,(zp false [18,33] [40] 1 0 (by decide)),Xgt,Xgt⟩⟩,⟨⟨(R u49 XfH 49),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R u49 XfH 49)⟩,⟨Xcm,(zp true [11,41,59] [] 0 0 (by decide)),Xcm,Xcm⟩,⟨XmR,(zp true [26,31,37] [] 0 0 (by decide)),XmR,XmR⟩,⟨XmS,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),XmS,XmS⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 3 (by decide)),(zp false [3,39,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R (R XvE u70 70) u94 94),(R (R (R Xrs u8 8) u22 22) u79 79),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R (R XvE u70 70) u94 94)⟩,⟨Xap,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),Xap,Xap⟩,⟨Xdc,(zp true [35,41,59] [] 0 0 (by decide)),Xdc,Xdc⟩⟩,⟨⟨XeT,XsI,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),XeT⟩,⟨XmT,(R XqI u8 8),XmT,XmT⟩,⟨Xay,(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u20 20) u112 112) u120 120),Xay,Xay⟩,⟨(R XmU u26 26),(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),(R XmU u26 26),(R XmU u26 26)⟩⟩,⟨⟨(R u90 XvF 90),(R (R (zp true [14,21] [32] 0 1 (by decide)) u22 22) u79 79),(zp false [17,23,57] [] 0 0 (by decide)),(R u90 XvF 90)⟩,⟨(R (R XmV u79 79) u87 87),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R (R XmV u79 79) u87 87),(R (R XmV u79 79) u87 87)⟩,⟨Xgk,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Xgk,Xgk⟩,⟨XmW,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),XmW,XmW⟩⟩,⟨⟨(R u90 Xep 90),(zp true [28,31] [32] 0 1 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 Xep 90)⟩,⟨XmX,(R (R (zp true [14,19,41] [] 0 0 (by decide)) u20 20) u79 79),XmX,XmX⟩,⟨XeZ,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),XeZ,XeZ⟩,⟨XmY,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),XmY,XmY⟩⟩⟩,⟨⟨⟨Xgj,XsF,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Xgj⟩,⟨(R (R (R XcB u8 8) u20 20) u22 22),(R (R XpX u8 8) u20 20),(R (R (zp false [30,33,63] [] 0 0 (by decide)) u31 31) u64 64),(R (R (R XcB u8 8) u20 20) u22 22)⟩,⟨XaN,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u20 20) u22 22),XaN,XaN⟩,⟨(R u63 XfI 63),(R (zp true [38,41,55] [] 0 0 (by decide)) u120 120),(R u63 XfI 63),(R u63 XfI 63)⟩⟩,⟨⟨XvG,Xqq,(zp false [6,20,54] [] 0 0 (by decide)),XvG⟩,⟨Xbb,(R (R XqA u8 8) u120 120),Xbb,Xbb⟩,⟨XmZ,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u22 22) u87 87),XmZ,XmZ⟩,⟨(R u63 Xhv 63),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u63 Xhv 63),(R u63 Xhv 63)⟩⟩,⟨⟨(R XdB u16 16),(R (zp true [14,61] [16] 1 0 (by decide)) u79 79),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R XdB u16 16)⟩,⟨(R u80 Xna 80),(zp true [11,28,37] [] 0 0 (by decide)),(R u80 Xna 80),(R u80 Xna 80)⟩,⟨XeE,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),XeE,XeE⟩,⟨(R Xen u94 94),(zp false [24,27] [40] 1 0 (by decide)),(R Xen u94 94),(R Xen u94 94)⟩⟩,⟨⟨(R XvH u87 87),(zp true [31,59] [32] 0 0 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R XvH u87 87)⟩,⟨Xnb,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u87 87),Xnb,Xnb⟩,⟨XfD,(zp true [28,35,38] [] 0 0 (by decide)),XfD,XfD⟩,⟨Xnc,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Xnc,Xnc⟩⟩⟩,⟨⟨⟨Xdt,(zb 47 5 (by decide)),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Xdt⟩,⟨(R u90 Xcw 90),(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22) u112 112),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),(R u90 Xcw 90)⟩,⟨Xnd,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u20 20) u120 120),Xnd,Xnd⟩,⟨Xne,(R (zp true [55,59,61] [] 0 0 (by decide)) u120 120),Xne,Xne⟩⟩,⟨⟨(R u80 XvI 80),(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),(R (zp false [6,30,39] [] 0 0 (by decide)) u31 31),(R u80 XvI 80)⟩,⟨(R u90 Xnf 90),(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),(R u90 Xnf 90),(R u90 Xnf 90)⟩,⟨Xek,(R (zp true [21,31,35] [] 0 0 (by decide)) u22 22),Xek,Xek⟩,⟨(R Xfa u64 64),(R (zp false [17,30] [46] 0 1 (by decide)) u31 31),(R Xfa u64 64),(R Xfa u64 64)⟩⟩,⟨⟨Xfn,(R (zp true [21,31] [16] 0 0 (by decide)) u22 22),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Xfn⟩,⟨Xng,(zp true [11,35,41] [] 0 0 (by decide)),Xng,Xng⟩,⟨Xnh,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u87 87) u120 120),Xnh,Xnh⟩,⟨XcI,(zp false [27,54] [40] 1 0 (by decide)),XcI,XcI⟩⟩,⟨⟨XcG,(zp true [38,59] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),XcG⟩,⟨Xcp,(R Xqs u79 79),Xcp,Xcp⟩,⟨Xni,(zp true [28,59,61] [] 0 0 (by decide)),Xni,Xni⟩,⟨Xgd,(zp false [3,17,39] [] 0 0 (by decide)),Xgd,Xgd⟩⟩⟩⟩,⟨⟨⟨⟨Xgx,(zb 29 3 (by decide)),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xgx⟩,⟨(R XcV u87 87),(R (R Xsp u8 8) u79 79),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),(R XcV u87 87)⟩,⟨Xnj,(R XrR u79 79),Xnj,Xnj⟩,⟨Xgv,(zp true [31,59,61] [] 0 0 (by decide)),Xgv,Xgv⟩⟩,⟨⟨XfK,XrK,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70) u94 94),XfK⟩,⟨(R (R u90 Xco 90) u94 94),(R Xql u8 8),(R (R u90 Xco 90) u94 94),(R (R u90 Xco 90) u94 94)⟩,⟨Xnk,(R (zp true [19,35,59] [] 0 0 (by decide)) u20 20),Xnk,Xnk⟩,⟨Xnl,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Xnl,Xnl⟩⟩,⟨⟨(R (R XvJ u14 14) u26 26),XrI,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R XvJ u14 14) u26 26)⟩,⟨(R XaV u94 94),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R XaV u94 94),(R XaV u94 94)⟩,⟨XdF,(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),XdF,XdF⟩,⟨(R u63 XfE 63),(zp false [20,24] [40] 1 0 (by decide)),(R u63 XfE 63),(R u63 XfE 63)⟩⟩,⟨⟨(R u113 XfX 113),(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),(zp false [23,24,54] [] 0 0 (by decide)),(R u113 XfX 113)⟩,⟨Xnm,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Xnm,Xnm⟩,⟨Xdz,(R (zp true [26,31,55] [] 0 0 (by decide)) u120 120),Xdz,Xdz⟩,⟨Xnn,(R (zp false [30,39] [46] 0 1 (by decide)) u31 31),Xnn,Xnn⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,XrH,(zp false [3,53,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨XcR,(R (R XrC u8 8) u79 79),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),XcR⟩,⟨(R Xno u47 47),(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),(R Xno u47 47),(R Xno u47 47)⟩,⟨Xft,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),Xft,Xft⟩⟩,⟨⟨bk65.2.2.1.1.1,XhD,(zp false [6,9,39] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Xnp,(R Xsh u8 8),Xnp,Xnp⟩,⟨Xnq,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u20 20) u120 120),Xnq,Xnq⟩,⟨Xnr,(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),Xnr,Xnr⟩⟩,⟨⟨bk43.1.1.2.1.1,(R XrU u79 79),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.1⟩,⟨(R (R (R XaG u79 79) u87 87) u127 127),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R (R (R XaG u79 79) u87 87) u127 127),(R (R (R XaG u79 79) u87 87) u127 127)⟩,⟨(R u109 (R u78 Xns 78) 109),(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Xns 78) 109),(R u109 (R u78 Xns 78) 109)⟩,⟨(R Xnt u64 64),(zp false [23,27] [46] 0 1 (by decide)),(R Xnt u64 64),(R Xnt u64 64)⟩⟩,⟨⟨(R XvN u20 20),(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(R (zp false [23,30,54] [] 0 0 (by decide)) u31 31),(R XvN u20 20)⟩,⟨Xnu,(R (R (R (zp true [14,21,22] [] 0 0 (by decide)) u22 22) u79 79) u87 87),Xnu,Xnu⟩,⟨Xhj,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Xhj,Xhj⟩,⟨Xnv,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Xnv,Xnv⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 42 0 (by decide)),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk1.2.1.1.1.2.1⟩,⟨XvP,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u20 20) u112 112),(R (R (zp false [30,39,63] [] 0 0 (by decide)) u31 31) u64 64),XvP⟩,⟨Xnw,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u20 20) u87 87),Xnw,Xnw⟩,⟨(R u63 Xnx 63),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R u63 Xnx 63),(R u63 Xnx 63)⟩⟩,⟨⟨(R XvQ u8 8),(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),(zp false [6,23,51] [] 0 0 (by decide)),(R XvQ u8 8)⟩,⟨(R (R Xny u20 20) u26 26),(R XqJ u8 8),(R (R Xny u20 20) u26 26),(R (R Xny u20 20) u26 26)⟩,⟨XbZ,(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),XbZ,XbZ⟩,⟨(R u63 Xnz 63),(zp false [6,54] [46] 0 1 (by decide)),(R u63 Xnz 63),(R u63 Xnz 63)⟩⟩,⟨⟨XvR,(R (zp true [19,28] [16] 0 0 (by decide)) u20 20),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),XvR⟩,⟨(R u80 XnA 80),(R (zp true [11,28,55] [] 0 0 (by decide)) u120 120),(R u80 XnA 80),(R u80 XnA 80)⟩,⟨XnB,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u87 87) u120 120),XnB,XnB⟩,⟨(R (R u63 (R (R XeC u31 31) u47 47) 63) u64 64),(zp false [24,53] [40] 1 0 (by decide)),(R (R u63 (R (R XeC u31 31) u47 47) 63) u64 64),(R (R u63 (R (R XeC u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨XvS,(R (zp true [35,47] [16] 1 0 (by decide)) u112 112),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),XvS⟩,⟨XnC,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u79 79) u87 87),XnC,XnC⟩,⟨(R XnD u20 20),(zp true [28,35,59] [] 0 0 (by decide)),(R XnD u20 20),(R XnD u20 20)⟩,⟨XnE,(zp false [3,6,18] [] 0 0 (by decide)),XnE,XnE⟩⟩⟩,⟨⟨⟨(R XvT u8 8),(zb 48 4 (by decide)),(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),(R XvT u8 8)⟩,⟨(R u90 XvU 90),(R (R XqL u8 8) u87 87),(zp false [39,51,54] [] 0 0 (by decide)),(R u90 XvU 90)⟩,⟨(R (R XnF u112 112) u120 120),(R (zp true [19,28,38] [] 0 0 (by decide)) u20 20),(R (R XnF u112 112) u120 120),(R (R XnF u112 112) u120 120)⟩,⟨XnG,(zp false [3,24] [40] 1 0 (by decide)),XnG,XnG⟩⟩,⟨⟨XvV,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u112 112),(zp false [6,33,54] [] 0 0 (by decide)),XvV⟩,⟨XnH,(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),XnH,XnH⟩,⟨XnI,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u112 112),XnI,XnI⟩,⟨XnJ,(zp false [17,54] [46] 0 1 (by decide)),XnJ,XnJ⟩⟩,⟨⟨(R (R u78 (R Xdb u70 70) 78) u94 94),(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),(zp false [20,23,39] [] 0 0 (by decide)),(R (R u78 (R Xdb u70 70) 78) u94 94)⟩,⟨XnK,(zp true [11,35,61] [] 0 0 (by decide)),XnK,XnK⟩,⟨Xhu,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),Xhu,Xhu⟩,⟨XhE,(R (zp false [27,63] [40] 0 0 (by decide)) u64 64),XhE,XhE⟩⟩,⟨⟨XvW,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (zp false [27,30,33] [] 0 0 (by decide)) u31 31),XvW⟩,⟨XnL,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u120 120),XnL,XnL⟩,⟨XnM,(zp true [31,37,41] [] 0 0 (by decide)),XnM,XnM⟩,⟨XnN,(zp false [3,18,39] [] 0 0 (by decide)),XnN,XnN⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 26 0 (by decide)),(zp false [3,23,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨XcA,(zp true [41,61] [32] 0 1 (by decide)),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u31 31) u64 64),XcA⟩,⟨XnO,(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),XnO,XnO⟩,⟨XnP,(R (zp true [31,38,55] [] 0 0 (by decide)) u120 120),XnP,XnP⟩⟩,⟨⟨XvY,(zb 51 3 (by decide)),(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),XvY⟩,⟨(R u90 XvZ 90),(R (R Xrd u8 8) u87 87),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),(R u90 XvZ 90)⟩,⟨(R u45 XnQ 45),(R (zp true [19,28,61] [] 0 0 (by decide)) u20 20),(R u45 XnQ 45),(R u45 XnQ 45)⟩,⟨(R XnR u64 64),(R (zp false [3,30] [46] 0 1 (by decide)) u31 31),(R XnR u64 64),(R XnR u64 64)⟩⟩,⟨⟨XeI,(R Xrz u8 8),(zp false [6,51,54] [] 0 0 (by decide)),XeI⟩,⟨XnS,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u20 20) u22 22),XnS,XnS⟩,⟨Xez,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),Xez,Xez⟩,⟨XnT,(zp false [18,23] [46] 0 1 (by decide)),XnT,XnT⟩⟩,⟨⟨(R (R Xwa u31 31) u47 47),(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R (R Xwa u31 31) u47 47)⟩,⟨XnU,(zp true [11,37,61] [] 0 0 (by decide)),XnU,XnU⟩,⟨XnV,(zp true [26,28,35] [] 0 0 (by decide)),XnV,XnV⟩,⟨Xcz,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Xcz,Xcz⟩⟩⟩,⟨⟨⟨XfF,Xry,(zp false [3,33,39] [] 0 0 (by decide)),XfF⟩,⟨XcE,(R XsJ u8 8),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u31 31) u94 94),XcE⟩,⟨XnW,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u79 79) u112 112),XnW,XnW⟩,⟨XnX,(zp true [35,38,41] [] 0 0 (by decide)),XnX,XnX⟩⟩,⟨⟨Xwb,(zb 57 1 (by decide)),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),Xwb⟩,⟨XnY,(R (R Xrg u8 8) u120 120),XnY,XnY⟩,⟨XnZ,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u20 20) u112 112),XnZ,XnZ⟩,⟨Xoa,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),Xoa,Xoa⟩⟩,⟨⟨(R u90 (R u78 Xwc 78) 90),(R (zp true [11,55] [16] 1 0 (by decide)) u120 120),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R u90 (R u78 Xwc 78) 90)⟩,⟨XbF,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),XbF,XbF⟩,⟨Xha,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),Xha,Xha⟩,⟨(R u63 XdD 63),(R (zp false [20,30] [46] 0 1 (by decide)) u31 31),(R u63 XdD 63),(R u63 XdD 63)⟩⟩,⟨⟨(R (R Xwd u20 20) u22 22),(zp true [26,31] [16] 1 0 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),(R (R Xwd u20 20) u22 22)⟩,⟨Xob,(R (R (R (zp true [14,19,22] [] 0 0 (by decide)) u20 20) u79 79) u87 87),Xob,Xob⟩,⟨Xoc,(R (zp true [26,35,55] [] 0 0 (by decide)) u120 120),Xoc,Xoc⟩,⟨Xod,(R (R (zp false [30,63] [46] 0 1 (by decide)) u31 31) u64 64),Xod,Xod⟩⟩⟩,⟨⟨⟨XfV,(zb 38 0 (by decide)),(R (zp false [5,6,33] [] 0 0 (by decide)) u70 70),XfV⟩,⟨Xwe,(R (R (R XqY u8 8) u79 79) u120 120),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Xwe⟩,⟨XbE,(R (R (zp true [19,21,35] [] 0 0 (by decide)) u20 20) u22 22),XbE,XbE⟩,⟨Xoe,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Xoe,Xoe⟩⟩,⟨⟨(R (R (R Xwf u8 8) u14 14) u22 22),Xru,(zp false [6,17,53] [] 0 0 (by decide)),(R (R (R Xwf u8 8) u14 14) u22 22)⟩,⟨Xof,(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),Xof,Xof⟩,⟨Xog,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u22 22) u87 87),Xog,Xog⟩,⟨(R u90 XeW 90),(zp false [6,17] [46] 0 1 (by decide)),(R u90 XeW 90),(R u90 XeW 90)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(zp false [17,33,39] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨(R (R (R XbQ u16 16) u31 31) u64 64),(zp true [11,26,41] [] 0 0 (by decide)),(R (R (R XbQ u16 16) u31 31) u64 64),(R (R (R XbQ u16 16) u31 31) u64 64)⟩,⟨(R (R Xoh u47 47) u64 64),(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),(R (R Xoh u47 47) u64 64),(R (R Xoh u47 47) u64 64)⟩,⟨Xoi,(zp false [23,39] [46] 0 1 (by decide)),Xoi,Xoi⟩⟩,⟨⟨Xdv,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),(zp false [23,33,54] [] 0 0 (by decide)),Xdv⟩,⟨Xoj,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u22 22) u79 79),Xoj,Xoj⟩,⟨Xhx,(zp true [28,31,35] [] 0 0 (by decide)),Xhx,Xhx⟩,⟨Xdx,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Xdx,Xdx⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,XcL,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk65.2.1.2.1.2.1⟩,⟨(R (R XcT u87 87) u120 120),(R (R Xqr u8 8) u22 22),(zp false [33,39,51] [] 0 0 (by decide)),(R (R XcT u87 87) u120 120)⟩,⟨Xok,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u20 20) u87 87) u120 120),Xok,Xok⟩,⟨(R (R Xol u120 120) u127 127),(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),(R (R Xol u120 120) u127 127),(R (R Xol u120 120) u127 127)⟩⟩,⟨⟨(R (R Xfz u79 79) u87 87),(R (R XqK u8 8) u87 87),(zp false [6,27,33] [] 0 0 (by decide)),(R (R Xfz u79 79) u87 87)⟩,⟨Xom,(R (R Xsk u8 8) u120 120),Xom,Xom⟩,⟨Xon,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Xon,Xon⟩,⟨XdA,(zp false [17,18] [46] 0 1 (by decide)),XdA,XdA⟩⟩,⟨⟨XgW,(R (R (zp true [19,47] [16] 0 0 (by decide)) u20 20) u112 112),(R (R (zp false [18,29,30] [] 0 0 (by decide)) u31 31) u94 94),XgW⟩,⟨(R u49 Xoo 49),(zp true [11,31,38] [] 0 0 (by decide)),(R u49 Xoo 49),(R u49 Xoo 49)⟩,⟨XgQ,(R (zp true [22,37,61] [] 0 0 (by decide)) u87 87),XgQ,XgQ⟩,⟨(R (R Xop u112 112) u127 127),(R (zp false [27,30] [40] 1 0 (by decide)) u31 31),(R (R Xop u112 112) u127 127),(R (R Xop u112 112) u127 127)⟩⟩,⟨⟨Xwi,(zp true [37,38] [32] 0 1 (by decide)),(R (zp false [24,30,39] [] 0 0 (by decide)) u31 31),Xwi⟩,⟨Xoq,(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),Xoq,Xoq⟩,⟨Xor,(R (zp true [28,41,55] [] 0 0 (by decide)) u120 120),Xor,Xor⟩,⟨Xos,(zp false [3,6,53] [] 0 0 (by decide)),Xos,Xos⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 27 1 (by decide)),(zp false [3,27,39] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R XcS u22 22),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),(R XcS u22 22)⟩,⟨Xot,(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),Xot,Xot⟩,⟨Xeh,(zp true [31,41,59] [] 0 0 (by decide)),Xeh,Xeh⟩⟩,⟨⟨Xwk,(zb 53 2 (by decide)),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),Xwk⟩,⟨(R u90 Xwl 90),(R Xrp u8 8),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R u90 Xwl 90)⟩,⟨(R u109 XaH 109),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u20 20) u112 112),(R u109 XaH 109),(R u109 XaH 109)⟩,⟨(R Xou u64 64),(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),(R Xou u64 64),(R Xou u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,28] [16] 0 0 (by decide)),(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.2.1.2⟩,⟨(R Xov u31 31),(R (zp true [11,19,31] [] 0 0 (by decide)) u20 20),(R Xov u31 31),(R Xov u31 31)⟩,⟨Xow,(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),Xow,Xow⟩,⟨Xox,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Xox,Xox⟩⟩,⟨⟨(R (R u80 (R Xwn u79 79) 80) u112 112),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R (R (zp false [20,30,63] [] 0 0 (by decide)) u31 31) u64 64),(R (R u80 (R Xwn u79 79) 80) u112 112)⟩,⟨Xoy,(zp true [11,38,61] [] 0 0 (by decide)),Xoy,Xoy⟩,⟨Xoz,(R (zp true [26,28,55] [] 0 0 (by decide)) u120 120),Xoz,Xoz⟩,⟨XoA,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),XoA,XoA⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 0 (by decide)),(zp false [3,39,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Xwp u70 70),(R XsR u8 8),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Xwp u70 70)⟩,⟨(R Xbr u70 70),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u79 79) u120 120),(R Xbr u70 70),(R Xbr u70 70)⟩,⟨(R XoB u22 22),(zp true [35,38,61] [] 0 0 (by decide)),(R XoB u22 22),(R XoB u22 22)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,Xcx,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk1.2.2.1.1.2.2⟩,⟨XoC,(R XsP u8 8),XoC,XoC⟩,⟨XbA,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u20 20) u120 120),XbA,XbA⟩,⟨(R XoD u26 26),(R (R (zp false [5,30] [46] 0 1 (by decide)) u31 31) u70 70),(R XoD u26 26),(R XoD u26 26)⟩⟩,⟨⟨(R u90 (R u78 Xhi 78) 90),(zp true [11,61] [32] 0 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),(R u90 (R u78 Xhi 78) 90)⟩,⟨(R (R (R Xck u14 14) u22 22) u26 26),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R (R (R Xck u14 14) u22 22) u26 26),(R (R (R Xck u14 14) u22 22) u26 26)⟩,⟨XoE,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),XoE,XoE⟩,⟨XdT,(zp false [20,53] [40] 1 0 (by decide)),XdT,XdT⟩⟩,⟨⟨(R u90 Xgl 90),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u90 Xgl 90)⟩,⟨XoF,(R (R (zp true [14,19,35] [] 0 0 (by decide)) u20 20) u79 79),XoF,XoF⟩,⟨XoG,(zp true [26,37,61] [] 0 0 (by decide)),XoG,XoG⟩,⟨XoH,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),XoH,XoH⟩⟩⟩,⟨⟨⟨(R Xwr u70 70),Xqv,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),(R Xwr u70 70)⟩,⟨Xcr,(R (R (R Xri u8 8) u20 20) u87 87),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Xcr⟩,⟨Xbl,(R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u20 20) u22 22) u112 112),Xbl,Xbl⟩,⟨XoI,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),XoI,XoI⟩⟩,⟨⟨Xws,XqS,(zp false [6,18,54] [] 0 0 (by decide)),Xws⟩,⟨Xbw,(R XqZ u8 8),Xbw,Xbw⟩,⟨XoJ,(R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u87 87) u112 112),XoJ,XoJ⟩,⟨(R u90 Xec 90),(zp false [6,24] [46] 0 1 (by decide)),(R u90 Xec 90),(R u90 Xec 90)⟩⟩,⟨⟨Xwt,(R (R (zp true [14,55] [16] 1 0 (by decide)) u79 79) u120 120),(zp false [17,39,54] [] 0 0 (by decide)),Xwt⟩,⟨XoK,(zp true [11,26,61] [] 0 0 (by decide)),XoK,XoK⟩,⟨(R (R (R XoL u16 16) u47 47) u64 64),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R (R XoL u16 16) u47 47) u64 64),(R (R (R XoL u16 16) u47 47) u64 64)⟩,⟨(R XoM u94 94),(zp false [23,57] [46] 0 1 (by decide)),(R XoM u94 94),(R XoM u94 94)⟩⟩,⟨⟨(R Xwu u87 87),(R (zp true [31,55] [16] 0 0 (by decide)) u120 120),(zp false [23,39,54] [] 0 0 (by decide)),(R Xwu u87 87)⟩,⟨XoN,(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u22 22) u79 79) u120 120),XoN,XoN⟩,⟨Xew,(R (zp true [28,31,47] [] 0 0 (by decide)) u112 112),Xew,Xew⟩,⟨XoO,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),XoO,XoO⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 3 (by decide)),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk65.2.1.1.1.2.1⟩,⟨(R Xww u26 26),(R (R XsC u8 8) u22 22),(zp false [33,51,54] [] 0 0 (by decide)),(R Xww u26 26)⟩,⟨(R XoP u8 8),(R (zp true [19,26,31] [] 0 0 (by decide)) u20 20),(R XoP u8 8),(R XoP u8 8)⟩,⟨(R (R (R XdX u87 87) u120 120) u127 127),(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u120 120),(R (R (R XdX u87 87) u120 120) u127 127),(R (R (R XdX u87 87) u120 120) u127 127)⟩⟩,⟨⟨Xwx,(R Xqt u8 8),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Xwx⟩,⟨(R u90 XoQ 90),(R (R (zp true [11,14,22] [] 0 0 (by decide)) u79 79) u87 87),(R u90 XoQ 90),(R u90 XoQ 90)⟩,⟨XoR,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u22 22) u112 112),XoR,XoR⟩,⟨XoS,(zp false [17,24] [46] 0 1 (by decide)),XoS,XoS⟩⟩,⟨⟨(R u109 (R u78 Xgh 78) 109),(R (R (zp true [21,22] [32] 0 0 (by decide)) u22 22) u87 87),(R (zp false [18,30,54] [] 0 0 (by decide)) u31 31),(R u109 (R u78 Xgh 78) 109)⟩,⟨Xcd,(zp true [11,31,59] [] 0 0 (by decide)),Xcd,Xcd⟩,⟨Xga,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Xga,Xga⟩,⟨XoT,(zp false [27,39] [40] 1 0 (by decide)),XoT,XoT⟩⟩,⟨⟨Xwy,(zp true [38,41] [32] 0 1 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Xwy⟩,⟨Xbh,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u79 79) u120 120),Xbh,Xbh⟩,⟨(R XoU u120 120),(R (zp true [28,47,61] [] 0 0 (by decide)) u112 112),(R XoU u120 120),(R XoU u120 120)⟩,⟨XoV,(zp false [3,9,39] [] 0 0 (by decide)),XoV,XoV⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 29 0 (by decide)),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨XcM,(R XrB u120 120),(zp false [27,39,57] [] 0 0 (by decide)),XcM⟩,⟨XoW,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u79 79) u112 112),XoW,XoW⟩,⟨XoX,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),XoX,XoX⟩⟩,⟨⟨XwA,XhE,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),XwA⟩,⟨(R (R u90 Xaz 90) u94 94),(R (R XqN u8 8) u120 120),(R (R u90 Xaz 90) u94 94),(R (R u90 Xaz 90) u94 94)⟩,⟨XbR,(R (zp true [19,35,38] [] 0 0 (by decide)) u20 20),XbR,XbR⟩,⟨XgE,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),XgE,XgE⟩⟩,⟨⟨XdO,XqV,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),XdO⟩,⟨XoY,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),XoY,XoY⟩,⟨XoZ,(R (zp true [21,38,41] [] 0 0 (by decide)) u22 22),XoZ,XoZ⟩,⟨Xhy,(zp false [18,39] [40] 1 0 (by decide)),Xhy,Xhy⟩⟩,⟨⟨(R u49 XgN 49),(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R u49 XgN 49)⟩,⟨Xag,(zp true [11,41,61] [] 0 0 (by decide)),Xag,Xag⟩,⟨Xpa,(zp true [26,31,38] [] 0 0 (by decide)),Xpa,Xpa⟩,⟨Xpb,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),Xpb,Xpb⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 4 (by decide)),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.1⟩,⟨XwC,(R (R (R Xsg u8 8) u79 79) u87 87),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),XwC⟩,⟨Xpc,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112),Xpc,Xpc⟩,⟨Xpd,(zp true [35,41,61] [] 0 0 (by decide)),Xpd,Xpd⟩⟩,⟨⟨Xhd,Xcz,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Xhd⟩,⟨Xpe,(R Xrt u8 8),Xpe,Xpe⟩,⟨Xbf,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u20 20) u112 112),Xbf,Xbf⟩,⟨Xpf,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Xpf,Xpf⟩⟩,⟨⟨Xgr,(R (R Xrf u79 79) u87 87),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Xgr⟩,⟨(R (R Xpg u87 87) u127 127),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R (R Xpg u87 87) u127 127),(R (R Xpg u87 87) u127 127)⟩,⟨Xhp,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Xhp,Xhp⟩,⟨Xph,(zp false [23,24] [40] 1 0 (by decide)),Xph,Xph⟩⟩,⟨⟨XwD,(zp true [28,35] [32] 0 1 (by decide)),(R (zp false [23,30,33] [] 0 0 (by decide)) u31 31),XwD⟩,⟨Xpi,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u20 20) u79 79) u112 112),Xpi,Xpi⟩,⟨Xpj,(R (zp true [26,41,55] [] 0 0 (by decide)) u120 120),Xpj,Xpj⟩,⟨Xfh,(zp false [51,53] [40] 1 0 (by decide)),Xfh,Xfh⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,XqE,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk1.2.1.2.1.2.1⟩,⟨(R (R XwF u8 8) u22 22),(R (R Xrv u8 8) u20 20),(R (zp false [30,39,51] [] 0 0 (by decide)) u31 31),(R (R XwF u8 8) u22 22)⟩,⟨Xpk,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u20 20) u87 87),Xpk,Xpk⟩,⟨(R u63 XgO 63),(zp true [38,41,59] [] 0 0 (by decide)),(R u63 XgO 63),(R u63 XgO 63)⟩⟩,⟨⟨Xdi,Xra,(zp false [6,23,27] [] 0 0 (by decide)),Xdi⟩,⟨XbD,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u112 112),XbD,XbD⟩,⟨(R u107 Xbv 107),(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),(R u107 Xbv 107),(R u107 Xbv 107)⟩,⟨Xdk,(R (zp false [6,30] [46] 0 1 (by decide)) u31 31),Xdk,Xdk⟩⟩,⟨⟨(R XeL u16 16),(R XsO u79 79),(zp false [17,53,54] [] 0 0 (by decide)),(R XeL u16 16)⟩,⟨(R u80 Xpl 80),(zp true [11,28,38] [] 0 0 (by decide)),(R u80 Xpl 80),(R u80 Xpl 80)⟩,⟨Xpm,(R (zp true [22,35,37] [] 0 0 (by decide)) u87 87),Xpm,Xpm⟩,⟨(R Xfu u94 94),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R Xfu u94 94),(R Xfu u94 94)⟩⟩,⟨⟨XdL,(zp true [31,59] [32] 0 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),XdL⟩,⟨Xpn,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u79 79) u87 87),Xpn,Xpn⟩,⟨(R Xpo u20 20),(zp true [28,35,41] [] 0 0 (by decide)),(R Xpo u20 20),(R Xpo u20 20)⟩,⟨Xpp,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),Xpp,Xpp⟩⟩⟩,⟨⟨⟨XwG,(zb 48 0 (by decide)),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),XwG⟩,⟨(R u90 XcF 90),(R (R (R XrY u8 8) u22 22) u120 120),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),(R u90 XcF 90)⟩,⟨Xpq,(R (zp true [19,26,59] [] 0 0 (by decide)) u20 20),Xpq,Xpq⟩,⟨Xhr,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Xhr,Xhr⟩⟩,⟨⟨XwH,(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u112 112),(R XsD u31 31),XwH⟩,⟨(R u90 Xbk 90),(R Xqi u79 79),(R u90 Xbk 90),(R u90 Xbk 90)⟩,⟨Xpr,(R (zp true [21,31,37] [] 0 0 (by decide)) u22 22),Xpr,Xpr⟩,⟨(R Xgg u64 64),(zp false [17,39] [40] 1 0 (by decide)),(R Xgg u64 64),(R Xgg u64 64)⟩⟩,⟨⟨Xgu,(R (zp true [21,31] [16] 1 0 (by decide)) u22 22),(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),Xgu⟩,⟨Xps,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Xps,Xps⟩,⟨Xfj,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Xfj,Xfj⟩,⟨Xpt,(zp false [27,54] [46] 0 1 (by decide)),Xpt,Xpt⟩⟩,⟨⟨XcQ,(zp true [38,61] [32] 0 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),XcQ⟩,⟨Xab,(R (zp true [14,28,37] [] 0 0 (by decide)) u79 79),Xab,Xab⟩,⟨(R Xpu u120 120),(zp true [31,35,37] [] 0 0 (by decide)),(R Xpu u120 120),(R Xpu u120 120)⟩,⟨Xpv,(zp false [3,17,53] [] 0 0 (by decide)),Xpv,Xpv⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 29 4 (by decide)),(R (zp false [3,30,33] [] 0 0 (by decide)) u31 31),bk65.1.1.2.1.2.2⟩,⟨XwJ,(R (R Xqn u8 8) u20 20),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),XwJ⟩,⟨Xpw,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),Xpw,Xpw⟩,⟨Xpx,(zp true [35,37,38] [] 0 0 (by decide)),Xpx,Xpx⟩⟩,⟨⟨XgP,Xsy,(R (R (zp false [5,30,39] [] 0 0 (by decide)) u31 31) u70 70),XgP⟩,⟨(R (R u90 Xaa 90) u94 94),(R XqW u8 8),(R (R u90 Xaa 90) u94 94),(R (R u90 Xaa 90) u94 94)⟩,⟨XbX,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u20 20) u112 112),XbX,XbX⟩,⟨Xdw,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Xdw,Xdw⟩⟩,⟨⟨(R (R XwK u14 14) u26 26),(R (zp true [11,47] [16] 0 0 (by decide)) u112 112),(zp false [9,39,51] [] 0 0 (by decide)),(R (R XwK u14 14) u26 26)⟩,⟨(R Xby u94 94),(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),(R Xby u94 94),(R Xby u94 94)⟩,⟨XeP,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),XeP,XeP⟩,⟨Xpy,(zp false [20,24] [46] 0 1 (by decide)),Xpy,Xpy⟩⟩,⟨⟨(R u113 Xhb 113),(R (R (zp true [22,55] [32] 0 1 (by decide)) u87 87) u120 120),(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),(R u113 Xhb 113)⟩,⟨Xpz,(R (zp true [11,55,59] [] 0 0 (by decide)) u120 120),Xpz,Xpz⟩,⟨XpA,(zp true [26,31,59] [] 0 0 (by decide)),XpA,XpA⟩,⟨XpB,(R (zp false [30,51] [46] 0 1 (by decide)) u31 31),XpB,XpB⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 4 (by decide)),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.2.1.1⟩,⟨XwM,(R (R Xsq u8 8) u79 79),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),XwM⟩,⟨(R XaU u47 47),(R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u20 20) u22 22) u87 87),(R XaU u47 47),(R XaU u47 47)⟩,⟨(R XgA u120 120),(R (zp true [35,55,59] [] 0 0 (by decide)) u120 120),(R XgA u120 120),(R XgA u120 120)⟩⟩,⟨⟨(R Xfi u70 70),XcI,(R (zp false [6,9,63] [] 0 0 (by decide)) u64 64),(R Xfi u70 70)⟩,⟨XpC,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u112 112),XpC,XpC⟩,⟨Xah,(R (zp true [19,59,61] [] 0 0 (by decide)) u20 20),Xah,Xah⟩,⟨(R u90 XpD 90),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R u90 XpD 90),(R u90 XpD 90)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [14,31] [16] 1 0 (by decide)) u79 79),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.1.2⟩,⟨(R (R (R XpE u79 79) u87 87) u127 127),(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),(R (R (R XpE u79 79) u87 87) u127 127),(R (R (R XpE u79 79) u87 87) u127 127)⟩,⟨XpF,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),XpF,XpF⟩,⟨(R Xfp u64 64),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R Xfp u64 64),(R Xfp u64 64)⟩⟩,⟨⟨(R XwO u20 20),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u31 31) u64 64),(R XwO u20 20)⟩,⟨XpG,(R (R (zp true [14,21,26] [] 0 0 (by decide)) u22 22) u79 79),XpG,XpG⟩,⟨Xee,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Xee,Xee⟩,⟨Xdh,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Xdh,Xdh⟩⟩⟩,⟨⟨⟨Xde,Xqd,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),Xde⟩,⟨XwP,(R (R (R Xqh u8 8) u20 20) u120 120),(R (R (zp false [30,51,63] [] 0 0 (by decide)) u31 31) u64 64),XwP⟩,⟨XpH,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u20 20) u87 87),XpH,XpH⟩,⟨(R u63 XpI 63),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R u63 XpI 63),(R u63 XpI 63)⟩⟩,⟨⟨XwQ,(R XsB u8 8),(zp false [6,23,54] [] 0 0 (by decide)),XwQ⟩,⟨(R u90 XpJ 90),(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u112 112) u120 120),(R u90 XpJ 90),(R u90 XpJ 90)⟩,⟨Xau,(R (zp true [21,26,38] [] 0 0 (by decide)) u22 22),Xau,Xau⟩,⟨(R u63 Xeu 63),(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),(R u63 Xeu 63),(R u63 Xeu 63)⟩⟩,⟨⟨(R u80 XwR 80),(R (zp true [19,28] [16] 1 0 (by decide)) u20 20),(zp false [18,23,33] [] 0 0 (by decide)),(R u80 XwR 80)⟩,⟨(R XpK u94 94),(zp true [11,28,59] [] 0 0 (by decide)),(R XpK u94 94),(R XpK u94 94)⟩,⟨XpL,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),XpL,XpL⟩,⟨(R (R u63 (R (R XfJ u31 31) u47 47) 63) u64 64),(zp false [24,54] [40] 1 0 (by decide)),(R (R u63 (R (R XfJ u31 31) u47 47) 63) u64 64),(R (R u63 (R (R XfJ u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨XwS,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),XwS⟩,⟨XpM,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u79 79) u87 87),XpM,XpM⟩,⟨(R XpN u20 20),(zp true [28,35,61] [] 0 0 (by decide)),(R XpN u20 20),(R XpN u20 20)⟩,⟨XdN,(zp false [3,6,23] [] 0 0 (by decide)),XdN,XdN⟩⟩⟩,⟨⟨⟨(R (R XeD u8 8) u20 20),(zb 48 5 (by decide)),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),(R (R XeD u8 8) u20 20)⟩,⟨XwT,(R (R Xrx u8 8) u87 87),(zp false [39,51,57] [] 0 0 (by decide)),XwT⟩,⟨(R (R XpO u112 112) u120 120),(R (zp true [19,28,41] [] 0 0 (by decide)) u20 20),(R (R XpO u112 112) u120 120),(R (R XpO u112 112) u120 120)⟩,⟨XpP,(zp false [3,27] [40] 1 0 (by decide)),XpP,XpP⟩⟩,⟨⟨(R u80 XwU 80),(R (R Xrn u8 8) u120 120),(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),(R u80 XwU 80)⟩,⟨XbO,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u79 79) u112 112),XbO,XbO⟩,⟨XpQ,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u22 22) u120 120),XpQ,XpQ⟩,⟨XpR,(zp false [17,57] [46] 0 1 (by decide)),XpR,XpR⟩⟩,⟨⟨(R (R Xel u16 16) u47 47),(R (zp true [21,38] [16] 0 0 (by decide)) u22 22),(zp false [20,23,51] [] 0 0 (by decide)),(R (R Xel u16 16) u47 47)⟩,⟨XpS,(zp true [11,37,41] [] 0 0 (by decide)),XpS,XpS⟩,⟨XpT,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112),XpT,XpT⟩,⟨XfZ,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),XfZ,XfZ⟩⟩,⟨⟨XwV,(R (zp true [41,55] [16] 1 0 (by decide)) u120 120),(R (zp false [27,30,39] [] 0 0 (by decide)) u31 31),XwV⟩,⟨XbN,(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),XbN,XbN⟩,⟨XpU,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),XpU,XpU⟩,⟨Xhh,(zp false [3,20,33] [] 0 0 (by decide)),Xhh,Xhh⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
