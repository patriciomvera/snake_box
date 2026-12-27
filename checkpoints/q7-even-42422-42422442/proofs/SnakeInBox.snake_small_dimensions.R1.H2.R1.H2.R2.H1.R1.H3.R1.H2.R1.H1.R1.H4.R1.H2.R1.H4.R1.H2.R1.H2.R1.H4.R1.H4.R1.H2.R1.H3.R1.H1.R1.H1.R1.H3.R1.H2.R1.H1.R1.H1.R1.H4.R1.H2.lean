import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s10544 : Store4 := (node (node (node (node (node (lf 57349) (lf 53331750363153) (lf 3318163) (lf 57349)) (node (lf 79724190736521) (lf 6241820701) (lf 131951059927056) (lf 79724190736521)) (node (lf 1044936279962468488) (lf 136905372803303) (lf 131956428636256) (lf 1044936279962468488)) (node (lf 1107986675685277862) (lf 16712114389) (lf 801730896981262372) (lf 1107986675685277862))) (node (node (lf 2483101701) (lf 8855446076609906933904) (lf 3449251) (lf 2483101701)) (node (lf 86871821664394) (lf 1585320401457348696) (lf 15033679968) (lf 86871821664394)) (node (lf 26941055082509) (lf 16040960235) (lf 765699906710355976) (lf 26941055082509)) (node (lf 12953559213) (lf 1121531562716496056) (lf 129753781469226) (lf 12953559213))) (node (node (lf 40134926016521) (lf 1777815) (lf 1335454) (lf 40134926016521)) (node (lf 303139) (lf 1892547) (lf 138550008840236) (lf 303139)) (node (lf 3288653839) (lf 16980484325) (lf 7674593210272011567118) (lf 3288653839)) (node (lf 14295834821) (lf 1139548160517701820) (lf 14295834821) (lf 14295834821))) (node (node (lf 24740957921293) (lf 104576584825608356753915930) (lf 16644595832) (lf 24740957921293)) (node (lf 1035927981061849222) (lf 15906676901) (lf 16913006716) (lf 1035927981061849222)) (node (lf 1378164161560985618) (lf 13577312605488242360368) (lf 882798996190953514) (lf 1378164161560985618)) (node (lf 15906513037) (lf 3440925) (lf 15906513037) (lf 15906513037)))) (node (node (node (lf 1335429) (lf 15101206735) (lf 3473761) (lf 1335429)) (node (lf 3422724115) (lf 16980386013) (lf 105562780172304) (lf 3422724115)) (node (lf 94569476931722) (lf 132506789388489) (lf 136355548954736) (lf 94569476931722)) (node (lf 12953526455) (lf 9298276040563618513108) (lf 129753378816036) (lf 12953526455))) (node (node (lf 10000375941) (lf 1744981) (lf 3391869) (lf 10000375941)) (node (lf 8191075032088930599054) (lf 1013431976714764496) (lf 2080926) (lf 8191075032088930599054)) (node (lf 95119232770189) (lf 15772246187) (lf 87970325856268) (lf 95119232770189)) (node (lf 106115557171361) (lf 17114833147) (lf 15838576688) (lf 106115557171361))) (node (node (lf 756683911430455428) (lf 6510288981) (lf 11544059948) (lf 756683911430455428)) (node (lf 1368227) (lf 1990819) (lf 14228570196) (lf 1368227)) (node (lf 7449485327) (lf 7584211023) (lf 8781587005880947834894) (lf 7449485327)) (node (lf 5302198343) (lf 140204511707358) (lf 5302198343) (lf 5302198343))) (node (node (lf 5301739535) (lf 2056415) (lf 107214598897704) (lf 5301739535)) (node (lf 31339370061861) (lf 15638257831) (lf 136352864600136) (lf 31339370061861)) (node (lf 16443187379) (lf 132507192074449) (lf 11409817642) (lf 16443187379)) (node (lf 1062970472298791052) (lf 3162407) (lf 1062970472298791052) (lf 1062970472298791052)))) (node (node (node (lf 1597575) (lf 132506252353743) (lf 3178857) (lf 1597575)) (node (lf 10671546515) (lf 794719) (lf 1490972) (lf 10671546515)) (node (lf 128654337392778) (lf 136905372803273) (lf 109964048269340) (lf 128654337392778)) (node (lf 136902151184567) (lf 17114783975) (lf 801731996492890150) (lf 136902151184567))) (node (node (lf 1006706695) (lf 8117540287063797563540) (lf 3383707) (lf 1006706695)) (node (lf 999886538786652302) (lf 942183) (lf 123156577386536) (lf 999886538786652302)) (node (lf 1062944631225090188) (lf 13429734148749317144620) (lf 8707601870102859120652) (lf 1062944631225090188)) (node (lf 565315) (lf 1711436586065756252) (lf 13960183888) (lf 565315))) (node (node (lf 10403029131) (lf 8120901705) (lf 1597632) (lf 10403029131)) (node (lf 11611218085) (lf 7315693637) (lf 16912924796) (lf 11611218085)) (node (lf 3288702993) (lf 1144046262788374758) (lf 127553281785876) (lf 3288702993)) (node (lf 1646665) (lf 3350935) (lf 1646665) (lf 1646665))) (node (node (lf 711647915559436422) (lf 2056395) (lf 116561320345684) (lf 711647915559436422)) (node (lf 92919941079177) (lf 15503777959) (lf 123159127523406) (lf 92919941079177)) (node (lf 12685090981) (lf 2007157) (lf 13154648132) (lf 12685090981)) (node (lf 131405532684431) (lf 3547567) (lf 131405532684431) (lf 131405532684431)))) (node (node (node (lf 1597587) (lf 14027399313) (lf 3482023) (lf 1597587)) (node (lf 1269787) (lf 1826975) (lf 11544018988) (lf 1269787)) (node (lf 59926672416811) (lf 8855486620552901755048) (lf 138551351017500) (lf 59926672416811)) (node (lf 16711622825) (lf 66528306077753) (lf 8707664936990316838954) (lf 16711622825))) (node (node (lf 11208351879) (lf 974919) (lf 1116999919636250640) (lf 11208351879)) (node (lf 123708011454609) (lf 1876163) (lf 116559775957036) (lf 123708011454609)) (node (lf 401451) (lf 132507057823917) (lf 9395634188) (lf 401451)) (node (lf 1663171) (lf 139104127525053) (lf 127556503011396) (lf 1663171))) (node (node (lf 11476885643) (lf 15101272265) (lf 14228676692) (lf 11476885643)) (node (lf 127005875314855) (lf 16443580645) (lf 14228652116) (lf 127005875314855)) (node (lf 62125695672337) (lf 1974385) (lf 93469226172458) (lf 62125695672337)) (node (lf 128107132035209) (lf 3178773) (lf 128107132035209) (lf 128107132035209))) (node (node (lf 1187857) (lf 6510321749) (lf 94567664025616) (lf 1187857)) (node (lf 128104447402121) (lf 66527500509225) (lf 131955623329876) (lf 128104447402121)) (node (lf 16443220133) (lf 13724918087124272316500) (lf 765702099828031524) (lf 16443220133)) (node (lf 44535523123217) (lf 3244363) (lf 44535523123217) (lf 44535523123217))))) (node (node (node (node (lf 155655) (lf 62127843385361) (lf 3375457) (lf 155655)) (node (lf 88520417992845) (lf 8389369885) (lf 136349106503696) (lf 88520417992845)) (node (lf 1044936279962452104) (lf 136904835915977) (lf 136354475212896) (lf 1044936279962452104)) (node (lf 1107986675685277846) (lf 16980549861) (lf 11006246948) (lf 1107986675685277846))) (node (node (lf 4630683653) (lf 696403) (lf 3187075) (lf 4630683653)) (node (lf 1279072873654468628) (lf 1585320401457348688) (lf 16107421808) (lf 1279072873654468628)) (node (lf 59926672416805) (lf 15906726059) (lf 12617580552) (lf 59926672416805)) (node (lf 16980123837) (lf 1121530463204868280) (lf 1062947375842476080) (lf 16980123837))) (node (node (lf 9740205152082650513412) (lf 2023623) (lf 1597598) (lf 9740205152082650513412)) (node (lf 319523) (lf 1892515) (lf 17047060524) (lf 319523)) (node (lf 7449485351) (lf 139104127590573) (lf 7674611224670521081870) (lf 7449485351)) (node (lf 13490495621) (lf 1139544861982818492) (lf 13490495621) (lf 13490495621))) (node (node (lf 9887652990688889487364) (lf 1810635) (lf 16913031292) (lf 9887652990688889487364)) (node (lf 1384489) (lf 15369543845) (lf 2080960) (lf 1384489)) (node (lf 16308953267) (lf 13577312604388730732592) (lf 1044928582776586282) (lf 16308953267)) (node (lf 1062970472298791108) (lf 3490077) (lf 1062970472298791108) (lf 1062970472298791108)))) (node (node (node (lf 1597573) (lf 16174948559) (lf 3490145) (lf 1597573)) (node (lf 1220629) (lf 1810645) (lf 1080969473349779472) (lf 1220629)) (node (lf 128654404575394) (lf 132506789388457) (lf 17047617648) (lf 128654404575394)) (node (lf 12416639145) (lf 17114800375) (lf 6567806593440074252326) (lf 12416639145))) (node (node (lf 11074117765) (lf 64327135043605) (lf 3416479) (lf 11074117765)) (node (lf 999887088878043286) (lf 1013431976714764448) (lf 94569274638376) (lf 999887088878043286)) (node (lf 103915460010125) (lf 1941613) (lf 1062937482385784844) (lf 103915460010125)) (node (lf 12953551032) (lf 17114816755) (lf 16375513136) (lf 12953551032))) (node (node (lf 900799099506311300) (lf 8120901717) (lf 13087637548) (lf 900799099506311300)) (node (lf 1400995) (lf 8929278100447367282850) (lf 15033876576) (lf 1400995)) (node (lf 352295) (lf 140203907735787) (lf 765699907515662356) (lf 352295)) (node (lf 6912811079) (lf 140204243271902) (lf 6912811079) (lf 6912811079))) (node (node (lf 87420906365067) (lf 1728715) (lf 954870334661230632) (lf 87420906365067)) (node (lf 26940786647049) (lf 16040911047) (lf 138551887888456) (lf 26940786647049)) (node (lf 12685041829) (lf 132507124990184) (lf 1310768) (lf 12685041829)) (node (lf 1062970471896088716) (lf 3211569) (lf 1062970471896088716) (lf 1062970471896088716)))) (node (node (node (lf 1335435) (lf 132505178595473) (lf 3309929) (lf 1335435)) (node (lf 10671546503) (lf 1843423) (lf 1572892) (lf 10671546503)) (node (lf 1417261) (lf 136905372803241) (lf 116561118134300) (lf 1417261)) (node (lf 136901614297257) (lf 17114783927) (lf 12617826342) (lf 136901614297257))) (node (node (lf 2617319431) (lf 9003002018649834406036) (lf 10939924496) (lf 2617319431)) (node (lf 106113677910161) (lf 106994141370981130044981282) (lf 12215222316) (lf 106113677910161)) (node (lf 1062952877763674252) (lf 16175177963) (lf 765688905688498188) (lf 1062952877763674252)) (node (lf 614467) (lf 1711436586065690716) (lf 15570796648) (lf 614467))) (node (node (lf 11476770955) (lf 15101272277) (lf 13423370312) (lf 11476770955)) (node (lf 15369314469) (lf 7315693605) (lf 2080950) (lf 15369314469)) (node (lf 7583703085) (lf 1080995317913796814) (lf 765702107344224292) (lf 7583703085)) (node (lf 57729259970569) (lf 3178761) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 927820697673220230) (lf 1663131) (lf 131954483134576) (lf 927820697673220230)) (node (lf 128104447402149) (lf 1908841) (lf 136353267253326) (lf 128104447402149)) (node (lf 12685090965) (lf 68727597867123) (lf 15570567272) (lf 12685090965)) (node (lf 8781650092566125297862) (lf 3260741) (lf 8781650092566125297862) (lf 8781650092566125297862)))) (node (node (node (lf 7158066364012550996100) (lf 16175079633) (lf 3342709) (lf 7158066364012550996100)) (node (lf 237595) (lf 1843297) (lf 1491102) (lf 237595)) (node (lf 24741897609229) (lf 9150666052579047833768) (lf 1728700) (lf 24741897609229)) (node (lf 136902151184553) (lf 13872496543863466164312) (lf 1044938479052324906) (lf 136902151184553))) (node (node (lf 13355835527) (lf 1777875) (lf 1135014318145765392) (lf 13355835527)) (node (lf 105563922088080) (lf 1876131) (lf 123156845821996) (lf 105563922088080)) (node (lf 3288686607) (lf 16980517101) (lf 12617613324) (lf 3288686607)) (node (lf 1613893) (lf 1139548161054703836) (lf 134155988795496) (lf 1613893))) (node (node (lf 13624500363) (lf 16711950553) (lf 15033720928) (lf 13624500363)) (node (lf 1035927981128999074) (lf 15638241477) (lf 15033958496) (lf 1035927981128999074)) (node (lf 62125695639569) (lf 62129722695729) (lf 801734202898137130) (lf 62125695639569)) (node (lf 8560262138234951729288) (lf 3277077) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 44533509398543) (lf 8389402717) (lf 12886081552) (lf 44533509398543)) (node (lf 128104447385737) (lf 108807456308923179341512744) (lf 136353669906516) (lf 128104447385737)) (node (lf 16443220117) (lf 16712114419) (lf 6567806592340562624548) (lf 16443220117)) (node (lf 62128917192783) (lf 3391829) (lf 62128917192783) (lf 62128917192783))))) (node (node (node (node (lf 1106053) (lf 62128917192721) (lf 3408225) (lf 1106053)) (node (lf 114908697059469) (lf 15101305045) (lf 138548129792016) (lf 114908697059469)) (node (lf 1400875) (lf 136904835915945) (lf 138553498501216) (lf 1400875)) (node (lf 1107986675685179542) (lf 16980549845) (lf 8707664933691781955620) (lf 1107986675685179542))) (node (node (lf 9463472261) (lf 1745107) (lf 3219847) (lf 9463472261)) (node (lf 1279072873654468620) (lf 1585320401457315920) (lf 16644292728) (lf 1279072873654468620)) (node (lf 59926672416781) (lf 16040943787) (lf 114358336749576) (lf 59926672416781)) (node (lf 16980091053) (lf 2056315) (lf 1540144) (lf 16980091053))) (node (node (lf 9740205152083120300038) (lf 2023575) (lf 13087604776) (lf 9740205152083120300038)) (node (lf 417827) (lf 1925315) (lf 1573046) (lf 417827)) (node (lf 401423) (lf 9298240007368016167084) (lf 1044913185855242254) (lf 401423)) (node (lf 15369674949) (lf 1148555360443678942) (lf 15369674949) (lf 15369674949))) (node (node (lf 9731940485) (lf 2056413) (lf 2080963) (lf 9731940485)) (node (lf 57727112241189) (lf 7047274535) (lf 116561655005256) (lf 57727112241189)) (node (lf 1089971177395601554) (lf 132507192107241) (lf 1062942981286101034) (lf 1089971177395601554)) (node (lf 990906280788394124) (lf 3522845) (lf 990906280788394124) (lf 990906280788394124)))) (node (node (node (lf 1138823) (lf 14027448465) (lf 3514795) (lf 1138823)) (node (lf 1243039678052057092) (lf 16980353237) (lf 1294364) (lf 1243039678052057092)) (node (lf 1053936882281627786) (lf 136904835899593) (lf 17047683192) (lf 1053936882281627786)) (node (lf 16711622839) (lf 16712130743) (lf 846770199574429734) (lf 16711622839))) (node (node (lf 13221601413) (lf 102762974726248130400632900) (lf 3506557) (lf 13221601413)) (node (lf 999887088878043278) (lf 1013431976714698912) (lf 109962437656616) (lf 999887088878043278)) (node (lf 130304812884109) (lf 68727060930667) (lf 6272631652368769122316) (lf 130304812884109)) (node (lf 12953551008) (lf 17114816747) (lf 12617924658) (lf 12953551008))) (node (node (lf 1006739467) (lf 6510288969) (lf 1597622) (lf 1006739467)) (node (lf 1466531) (lf 7315726437) (lf 16107618416) (lf 1466531)) (node (lf 7449436199) (lf 140203907735783) (lf 10738630676) (lf 7449436199)) (node (lf 13893181639) (lf 3252619) (lf 13893181639) (lf 13893181639))) (node (node (lf 87420906365063) (lf 2056403) (lf 1135014319756378152) (lf 87420906365063)) (node (lf 57727649128457) (lf 16040911015) (lf 17047289928) (lf 57727649128457)) (node (lf 12685041813) (lf 132506990739664) (lf 12349341752) (lf 12685041813)) (node (lf 1062970472298741900) (lf 3162419) (lf 1062970472298741900) (lf 1062970472298741900)))) (node (node (node (lf 1597579) (lf 15101206729) (lf 3244397) (lf 1597579)) (node (lf 12282224791) (lf 1827023) (lf 14227767324) (lf 12282224791)) (node (lf 26941055131685) (lf 9150666052579048063176) (lf 131954281152540) (lf 26941055131685)) (node (lf 12953526441) (lf 16577781943) (lf 801734195516145706) (lf 12953526441))) (node (node (lf 10134560903) (lf 9003002017000365523092) (lf 13087408144) (lf 10134560903)) (node (lf 123705863954577) (lf 1892581) (lf 12886310956) (lf 123705863954577)) (node (lf 1062952877763625100) (lf 139104127639725) (lf 8707628891700623392780) (lf 1062952877763625100)) (node (lf 1614019) (lf 14020088513050675347548) (lf 15839232108) (lf 1614019))) (node (node (lf 13624254603) (lf 14564368585) (lf 13826023502) (lf 13624254603)) (node (lf 8412490009117514285188) (lf 7852564549) (lf 13423345736) (lf 8412490009117514285188)) (node (lf 3288670225) (lf 1144046262788374734) (lf 11007164452) (lf 3288670225)) (node (lf 99135754527527676485877828) (lf 3293449) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 927828394321764490) (lf 2056347) (lf 9663905808) (lf 927828394321764490)) (node (lf 101716168335497) (lf 66528037642313) (lf 138552290541646) (lf 101716168335497)) (node (lf 16443187365) (lf 68727597867109) (lf 15839002732) (lf 16443187365)) (node (lf 8191291231262545068174) (lf 3424585) (lf 8191291231262545068174) (lf 8191291231262545068174)))) (node (node (node (lf 872488965) (lf 15101206673) (lf 3252619) (lf 872488965)) (node (lf 10671579283) (lf 12986944728738600517712) (lf 1573022) (lf 10671579283)) (node (lf 59926403964965) (lf 9150666052578913616040) (lf 1827004) (lf 59926403964965)) (node (lf 417835) (lf 1121531563521933496) (lf 12617859114) (lf 417835))) (node (node (lf 11208417415) (lf 1777863) (lf 139651064135696) (lf 11208417415)) (node (lf 123156108132496) (lf 1925351) (lf 131952938975276) (lf 123156108132496)) (node (lf 7449485355) (lf 139104396091565) (lf 129751768203276) (lf 7449485355)) (node (lf 97926681115941660810297348) (lf 1139548161054703804) (lf 97926681115941660810297348) (lf 97926681115941660810297348))) (node (node (lf 1155085) (lf 16711885001) (lf 15033983072) (lf 1155085)) (node (lf 1035920284480454790) (lf 15638241445) (lf 16107700336) (lf 1035920284480454790)) (node (lf 11216124826914660876304) (lf 62129722499121) (lf 828755800662409258) (lf 11216124826914660876304)) (node (lf 12175328513094792527882) (lf 3326229) (lf 12175328513094792527882) (lf 12175328513094792527882))) (node (node (lf 26939175837705) (lf 6510321693) (lf 116557896908816) (lf 26939175837705)) (node (lf 828755251310133384) (lf 108807751488355205487591464) (lf 138552693194836) (lf 828755251310133384)) (node (lf 1098979476094877844) (lf 16980549875) (lf 846770199440212004) (lf 1098979476094877844)) (node (lf 53331750412305) (lf 3473749) (lf 53331750412305) (lf 53331750412305))))) (node (node (node (node (lf 1138821) (lf 14027448521) (lf 3440993) (lf 1138821)) (node (lf 114909770817677) (lf 1843421) (lf 17046831120) (lf 114909770817677)) (node (lf 368683) (lf 136905372803301) (lf 17047486560) (lf 368683)) (node (lf 1107986125593821334) (lf 16443547861) (lf 12617809956) (lf 1107986125593821334))) (node (node (lf 11074084997) (lf 1728707) (lf 3375485) (lf 11074084997)) (node (lf 88521357615247) (lf 123709622460577) (lf 16912728188) (lf 88521357615247)) (node (lf 59926403915789) (lf 16846250155) (lf 765699906978791436) (lf 59926403915789)) (node (lf 138551351550124) (lf 1024123) (lf 13153894448) (lf 138551351550124))) (node (node (lf 9740205152083120300036) (lf 9076798002143725928598) (lf 11543085091) (lf 9740205152083120300036)) (node (lf 1351843) (lf 1990851) (lf 13825917006) (lf 1351843)) (node (lf 909361) (lf 1957999) (lf 12617629710) (lf 909361)) (node (lf 8412670170696942895236) (lf 140204511772894) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 774698310208405636) (lf 1810587) (lf 100066833752104) (lf 774698310208405636)) (node (lf 57728185999399) (lf 16040927463) (lf 123158724870216) (lf 57728185999399)) (node (lf 12685090995) (lf 132507192107217) (lf 1098971778305130538) (lf 12685090995)) (node (lf 1062963874826322060) (lf 3227941) (lf 1062963874826322060) (lf 1062963874826322060)))) (node (node (node (lf 1335431) (lf 132505178595529) (lf 3228003) (lf 1335431)) (node (lf 116558232961156) (lf 2072797) (lf 11543085084) (lf 116558232961156)) (node (lf 1053936882281627786) (lf 136904835899561) (lf 17047715964) (lf 1053936882281627786)) (node (lf 106115288719529) (lf 17114783987) (lf 93469628776486) (lf 106115288719529))) (node (node (lf 13221798021) (lf 9003002018649834406084) (lf 3539325) (lf 13221798021)) (node (lf 999887088878010510) (lf 843877) (lf 116559507521576) (lf 999887088878010510)) (node (lf 1062952877763674276) (lf 68727060930605) (lf 738667307924226060) (lf 1062952877763674276)) (node (lf 12953518240) (lf 2072701) (lf 12617973816) (lf 12953518240))) (node (node (lf 9597722763) (lf 8120967257) (lf 1573027) (lf 9597722763)) (node (lf 88255274378863047984037892) (lf 7852630117) (lf 16644489336) (lf 88255274378863047984037892)) (node (lf 909355) (lf 140203907735759) (lf 9932505108) (lf 909355)) (node (lf 8486430125394151096454) (lf 3285391) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 113810124972175) (lf 1728667) (lf 954870334929666092) (lf 113810124972175)) (node (lf 101716168335525) (lf 16577781927) (lf 116562057658446) (lf 101716168335525)) (node (lf 16443220147) (lf 7852679219) (lf 1540256) (lf 16443220147)) (node (lf 131405666967695) (lf 3359035) (lf 131405666967695) (lf 131405666967695)))) (node (node (node (lf 1335443) (lf 16174948553) (lf 3457393) (lf 1335443)) (node (lf 12282159239) (lf 2089183) (lf 2080796) (lf 12282159239)) (node (lf 26941055131661) (lf 9150666052579048063144) (lf 136352327729180) (lf 26941055131661)) (node (lf 16711688377) (lf 2039929) (lf 11408900138) (lf 16711688377))) (node (node (lf 11208302727) (lf 680007) (lf 107215269789712) (lf 11208302727)) (node (lf 123708011454623) (lf 1925349) (lf 109962706092076) (lf 123708011454623)) (node (lf 3288686631) (lf 16175177957) (lf 1044912086343614476) (lf 3288686631)) (node (lf 1630403) (lf 139105067180221) (lf 15973449838) (lf 1630403))) (node (node (lf 11476787339) (lf 16711885013) (lf 14228414548) (lf 11476787339)) (node (lf 10847144904496058220550) (lf 15906709733) (lf 13825998926) (lf 10847144904496058220550)) (node (lf 7583703057) (lf 1144046262788341966) (lf 765703206855852070) (lf 7583703057)) (node (lf 99135754527527676485877768) (lf 3195149) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 927828394321764486) (lf 9224371956932425629850) (lf 10604380176) (lf 927828394321764486)) (node (lf 128105521160359) (lf 66528037642281) (lf 123159530176596) (lf 128105521160359)) (node (lf 12684927125) (lf 68727597867093) (lf 16375873652) (lf 12684927125)) (node (lf 8781650092016033906830) (lf 3457353) (lf 8781650092016033906830) (lf 8781650092016033906830)))) (node (node (node (lf 1409359877) (lf 16174948497) (lf 3408249) (lf 1409359877)) (node (lf 10671579275) (lf 12986944728738600517712) (lf 14228373588) (lf 10671579275)) (node (lf 59926403964941) (lf 7315742763) (lf 639585917098639368) (lf 59926403964941)) (node (lf 1414197356559417370) (lf 1121531563521802424) (lf 114360618450986) (lf 1414197356559417370))) (node (node (lf 13356032135) (lf 2023641) (lf 1597468) (lf 13356032135)) (node (lf 1008911880453079184) (lf 1990887) (lf 136350985551916) (lf 1008911880453079184)) (node (lf 401447) (lf 16175177901) (lf 765699907113009166) (lf 401447)) (node (lf 11953940565910645915652) (lf 1139548161054572732) (lf 11953940565910645915652) (lf 11953940565910645915652))) (node (node (lf 15944059559947) (lf 1117015867454554312) (lf 16107724912) (lf 15944059559947)) (node (lf 8486322021408760414342) (lf 15906676933) (lf 16644571256) (lf 8486322021408760414342)) (node (lf 1466419) (lf 13577312605488510795824) (lf 103365502828586) (lf 1466419)) (node (lf 1695947) (lf 3391773) (lf 1695947) (lf 1695947))) (node (node (lf 44533509398537) (lf 8389369941) (lf 123154966773776) (lf 44533509398537)) (node (lf 1044936279962468516) (lf 108807751488355205353373736) (lf 17047388244) (lf 1044936279962468516)) (node (lf 828762948696850582) (lf 16712114405) (lf 8707628904894762926116) (lf 828762948696850582)) (node (lf 62128917192777) (lf 3359067) (lf 62128917192777) (lf 62128917192777))))))
set_option maxRecDepth 524288 in
private def p10544 : Prog := (q (q (ReplayFast.packedGroup 6 0xf02072c0e507520f240d185810b2106b602a81ac833b0b842e080d481cb068c2e18391071e0ea42e4828f07820394065844d019d03962e485c3071e0e440d183a9051e0f042cd85a306aa0cf41e683bf0b3206742c683c10b0a15f4072846708d2033a2d1c0c901be0044067459b832a06aa2ccc175035516460ce859c8b0b06742cd4051841208d2014c051005115d62ba811f0ad11606192810a8af715ec2c085a3022a16122c0c119023a16022bdc5990b2a048c2bd414b8272052c2c845c18012002c2e2435f85da170212ac2c1058a0d4a0fcc40d06bd027e0d4829481270a2c112409184aa07e200dc0910036024405780ad0126027a2f0c5c50795177e0278072884b09c40f1409d80ae0aaa048c09d012202aa029c13500a6044210ec28704390ffe1ff8295047e090421243ff84ce09941ff83c68bbb08fc1e345d7850e175a2edc2f50ae5087610e82a88497093c12584f68bb3084415445d784360aa22d3c09b0506029202ac4b9096a169c02a42b384b601aa02ac2b300a90cee147833b03c5015602a84b50976130425e84c30bae112c224819706030e2c1e38301079516f60cb839c80ab12d402a85a7816e126202ac055056712cc2e484c281af0acc06b4055891e169c25c84bb09820154202841b0b7a12fa2d3c4b906b2123c25a82810892112c25d84c1093202cc02a8405083612cc1d3830707660dc419584c303220e3404a8185079617641ce82ed0b4d176604a838d03220f2c1cf82f904ca09c413a825d03c602c40f782208baf105c25f45a785b6169a13bc1b904ed17560c781aa8ba709e414f45d1869e07ca2e7c191071a17361e383cb05f20e841d683ab05ce0b6416545a788460f1a2a7c5a70456153a0e7c1cf048d172e0278066839b07340f942df838e0b7c0f445c1807203822dfc38b074116f61bb830688630cac0f5442b87160f12214c2430789108618782ca854b094c15240ff806e03fa20ac2870b7d1006189839c87ff09140554199862606641ce43f9812a0e4c0c143f783c600b40e340298052019a15fc2d9066a0afc1c443ef86560d7a1dbc3b704ed0f6e0ef81f287370e4c1e3423984720e6a178c28504a608d211cc23903a90a961428294853b09ec20a420f841e0bc2100c291040108b6148829c82c30a4415240c5818a0582111c22304590a8e14882a283bb10c40ee43d588620fba130c40107a907761ff826081af0fe40ee40c38186035a126c29104990a7e148829e8383095414581c0877b0a5c1fb41bf804606fa1a1c0c9077907b606481ec80ef032c03b42ad81961702155c0cb0685071e0da81c681ab031c06a40df8192037a070c0c901c10426065810885530a4c156429585260aaa11ac2930551037606480dc81b7032406d4225844a08d2118c225046107d614a81f4839f06dc0e7411181960442085c0cb021507ce14a81f283ef0a540fb43c5852e0f121e4c297079105960668164815f0a6405740a9853202a2055c299015502b614c80ac878f0a5c1e343cb852e0f2a1aac3a907b5016e065805a84b309641aa4301875a0eac1a6830106f60e72058c299016110660ef81e887ef0e441fb430785060ec20adc15b06c101b6141830680d70a4c2de401b80d601b400d42a185220a8220bc37707e70e9c1f943f583fe0d821f8c20d03c50f9621083f487bf0fc41f2437d86fa0e0c1a543cf880a10ac1ef80a4873f0a641e742f987160e7a178c1cd0851039e06580e6838308940e041f9844a0bc20ebc2f904a201040e481f903ad103620c841687cf09041f34181851e0cec1dd417f82fe09140c043e387c6103421645c98726170e14b85c28b8f022c05143f38522093c13d83f28b8b0e3c1c882ca8b870ea41e3428d870a0a341df429d849e09f4150424d849a07fc14e435780de0d5a2dec28704360aa2100c24d04020a7a214c34f03e5109614b80ab04ea0f1a211c3ad07560b2a119c225051608ca117c225046507060e0822e88170894117437f881a102a183c09b01450c06183830086f70dec1bf82ca87630e9c1d8434b86960d34165441d84ba0c441d0441b885610a220ac3b1081f0fb402a43f785ce0f121f9c3b105420fb62de842886030e2c14b830105960eb41a583c487d310ac1ef43e7848a0e7a1edc29707160f1a1ebc38b07a30e0412b839e85e30a2c0e0823080ef014c03b42ef85e20bbc12343cf87260f1a1e6c2d7062d0ef617483bc8787097412341bd847a08fc1fb41b1836208ac0de43a387a2106a1cec39d047e0e8a1dec03901c10b5621283d6837f06c416a822b037d0c8e21183ec85ff0ef413283c285d700fc12341f181120fcc1e783db011907b601c80dc821b108c1f4403b836e00ec0f882eb039d039e191810c8007031407382ff000605820f3c1ed04c6079a194c0c7005e0b8c06a410f882a10741f3405b8652016c08742b3879a103c1594077864a043203ac075001a01da2e0c057064604421fbc293054e0f1413881f2863b10641fb431b863a0ad418d45bf8526096c15543fb852608240ef81f4813f027c00d42ff85ca035a17ec42b07f50abe17f82af05f916f6215840486af0a540e681df040e07d21aac293042a0a1c1544343864a044215ec357057a0d5219ac2d90629033e19a834305950156148824904f20a82028c05100aa09da060c0c1019d) (ReplayFast.packedGroup 6 0x94420283e900da022c03c410d819610f2080c43f08a21154086846508b2105c080410d83fa119407681018196118a076c27d049e0a7c202841b07d206d40dc83a70b4e0ecc02e828b0861038622885d70172011206bc08b06e2118c141806d07be10bc1d840d5836a087c22c85bb0aa208ac2dc40c3836a0e1413c40af8b1214f408d85a080f306d421c843b07e6105c1b8809308f901ce2ce85a5023216d2022c1b5001606e400a828700d6096410d82530422078c19f806680830e7c04a812a806b114422a80c300f2002c00a8011006a012c2298045088a0104039806902aa147a022c045018601e40058011006a012c22a80d503fa119405782c5002a0b0408880ed00d2038406b40ed83360e2c198818304aa17540b7840081af00540088073058a0b04080822106a6150c2a0814d0a910116061803508ca03541c582410796065c1d0845503fa0b14160804506260d4a022c45300f2002c008804b05820ae418c844506d2035a01ac46507160f2c232838b052e097402280c300f2095412e81b5001606dc20e8311033600d40ed40df80c20f3a06bc0410a490356057845c8187114421a844d032200ec22140af88a2110c05b8414804704c41d48022815b068409a40a184da09a4123408d840a08ca044c1c90396035a040c40507d2169a024c3a905c500be1c98191005e0f1a021c2eb039d00ee05981ae80670c2412b402f8716097418183a0805700ec0584027815e02b41228275078d008e00a80190142089a00fc0b30155000e16b836506890006083855f0702154c000856105a2009c0e8802b02ee008c2a54001804e07441c0855302260ca4071801f0aba000429080df01e2158c2ac8557059a0d6c17282fb0abe10440bc816b021a0c8c2b3855b06de000a000c01f0aba0e042a980010ace05e42af401f8702154c0b8855e80030e042a9802f02260ca4071802703a20cac019855701e615d42ac856304e60d6c1cc855f055e05dc209854b04c2007c00040338702154c089832901c6009c0e880330092152c00f804307a602042ad816b0abd020604480c280930e042a981770abd00ae0bb81790a96159c0d881790ace08ac0404027804e14841c085530656044c2ba855904e6157c01580d50652158c2b081d301da12b2015c3810aa6157c0bb80e30702154c195857504e600ac2af81790ace0b3c01385210a96007c024856105be08a40b581710ab61574044836f011a0f641ee80c30746155c1bc80f30545012600f83810aa6157c0bc856704560124040c1f102d6156a024c3810aa6157c0bc81bf0acd009e1c085530656044c01385750ab209cc2af804901e2155c0a0853f0102172a024c11302f2159c194856102d605dc2ad854b004608ac0f881be806b00d40244031801a019a000c043000200c403c85cb0a7d0e0608e856886fb08ac2b843638aee15cc1cc856c85470e642b142738a5214ac08c8526846709f404d8061079e0a8a01cc03900e5070e1c0823280cb09cc1338219038601940f24341819a03240bf415b85ee056a19ec00f002601ca19ac15708f9047e08f8578864f042c2c083c4861b0c6418b838d0785033e03780ce85df06441c68182840f0a0c10342cb88360c5215ec33705950ac61c583ca838f0b6c0e3412b84ea02c206ac12b01a903161af82ed00ea095415e8353073e0adc21140c3821a0c8c06182b10189018e1dc83b6809b013403141cf85de073a085c3270215025e04b818286070c34181842284ef09ec18a4257866e0db2119c2570465089e113827683d707ac0f381df04410c761f683b2862b0e9c103c32f076507360ef8207039a07a41a383ee839b077c10381cc8417077c10585d0841f077c107428d85ea0a3217ec3a903020df41e24285850a0f1a171c3bd062a0cd41dd42df85c6071a150c2f507e908be2e3822e81ff03fc2b4418187520602131c42d06fe0942108c2df03c908360ef820d03d107ce03080a4837b06f41a7821104c6099421481f284a3093c13d82a084730f8c052422384a2088c1fe82fd063a107c11c41bd869e08442ec81bd04690c5616b831486370ae4160831483b3076418d413581a204d219dc23f0482060a198c3930795011e023810281ff04542aa404781fe012a003c005000e01c2022c1b7044e091a000c0450002011a080c19b02010bfe12584fa80a30a1c028405780ae0422170c25b05f102ae04a80aa841f0a5c10741ad84a606b2098c0b707fd04160af819f020a04cc0b58130851b09340ff8409081a0d8a142c391071e108c1a583c884f3094c142840a843f118417a845282030c4c0804213843e084a118c20b042706d40dc833a83f3084c0dc81b70ba1043e13c83cf021d07b604a8184835b0a14118419d860a10820bac25b0716173206ac2dd0056035207dc2e901b5037e16e80fb004e035201bc0f905d200dc06f416585d20372061c0330185043e12485d281830bb40f6402180420302072c10f0661033e04a80b3015d014e029810a8197170c1c781a30196033c00c80e50b9205942d6414b849e05840fc84088197039406580c9019a052c2c5813f0b2905a6004801300cd033e1d481a305c2170c1d483c9034606ac1468195019e03942e28321064a0bfc09781ad02d215ea067c391071e05d417f8321019e0672146c1a307520a32170c28f0682)) (q (ReplayFast.packedGroup 6 0x14c26f828108f6137426a84e1008e00fa029c5110a32122428b8515019e09fc01f404d893a013427180530989013627185d70436069c05d8023089e01342624053866201040628016809b01e41988041002e01d4060403f85ea080c111403d83c604b40f2403985760b241c48008806f026c082402182e605b40c1401d8042007415685a502721672010c5a5028a151a00ec0e70b6a008401b85a50072038c07980f10b66148c1ad803d00ee14ec092807d02ba0fac16a809d0a8e00742d2807d0b6a0494026403d806e039c01c80ef035600dc073803901e616cc2da836b0b4a0d6c01e854701a212d405181250916020c29d403d8b6e05242d24037804200dc1928052806f00dc2d240398b4a008407380e1006f051c2db40218b6a147428d80e700420d6401b85a506b616cc079803e806f00841ac859d0b6a039c2c3811d0b4a04bc1ae835b096a16c42d9803701ee06aa01bc4b5095603a407585af0a4600dc0c881d88043039c01c803d004203bc0d54021807a00e42ce80e70b0e169409e85b700e6167407185b5023a0c7c07c80210a4501ce03980f5035501ce08180bf031e0d7c2a3403f85ba00c601880fa80731674073803d007e03cc07885a500e6148c25a80bf0266151c06d803906da16c403f8083091500fe2da859d0b0e047409784b4807b167407385a5007a030407e403d824e1692018c2e902ca00fc01e4005800a00c2073c5930b4a039c09585a4817f02fc2d240e78282050c0738546807b00f418640e582160f22012c025020502be057823d00a1008616980e5004101de0948076825704ac2ce40db81b61692095c1370b25020e041856e824f036c2ce4123820e123a067c51706ee033a06dc13d0b6d00a621281e703c609ac014404789b20ddc26f4025804a011a061c1130b0614e406180da821b018409540fd8276151a073c09d0b6d03661ca80d88187039c09385a8802f02541c980168133177404c407b880a0fa413e802e802b0054061401780f6005a038c12500e103b604185ca819f004c289408983660222048c09102f6070204cc267013208ba066c38d031a0f42064c1930801030e14380ec815f08241ed40a18b0205ac054407b82ce061a00bc39303d900460dc8010801303340048017018e023c0be407586720c2c1b6404b80261362015c033012a0e4c10a82a7073e0cc413a802b014101160c481ae802713fc02580c3008a004c02280b909f211f4098821b037a01d42d8854700f61692022c5d709f1004e27c80b904b20a1c10d806b008a08fc1e383cb04e20eac1a6802d008600240098210805b0db40f1802d03d102ae0918284809702ac06781a10971003e12d81750716043400782c30192002406383a10632012c07e40ab892a033c0d1809b018602ac057821d08fa041427e40cf8ade033c06141198b02042c2154105874e0a0c10383e303e5033e2d280b90669030e05584f6815f13dc05b849e815b09ec1d381188157006c24a4033806602aa042c107015d0196082817c805f026c0f9401b89b2132403284ff005e0a6c09a85c90726026c22b845909f213f427d83a70312127c04a81850306006c0af847d04a202341028403080a102425c808507aa0fa4206832b033e169c0a7805d02b602b4257402f87260f1c1d683a505620d1c0c88341013609f422c84f90b9e00bc120833b09ca06140af81ff049a0bb4201840906f60f54206839d033e0bcc09c836080cb0194264407982460e7a032c4d909fe06240328331069e13bc25c849f007601e423e406783020e0c1d480c3050901960d081aa80870ccc15e403384ea0e7a00fc2170065006e1c980950532006c067801f00ca09bc02140138012004c0d08066823f04fc09c858e817f04ec2ce404384be010a057c0010ac902a605f80ae80b3042402b80590151046e0a8859681bb0e341f3818481b7036c2c140af815e0374093811e81bb14bc08e853281b7165c08d8538805b00b40e3409782fe0bb406d80dd0726025a0a6c1df07e104d617f824b0492140a095c09b050608e4183412387560eb41a585e08243172c00285de81b303640c24011836e008c0658011069e07da08cc31d053d045e0378026822b090c1e5411184fa0802086c38b04b60b8416c83a08203030419840ed8412077c1fb841881c30bb406e800d055502fe05f8121024a045c2bf40bf80e214c408a853480e30464091852c802b0ad415b83508023004400a8070806b00d405f408582c209ec18e404f88e6055c21b4039809e02140f78038803702cc00d40c58192031206bc0c305f903561c9832680070c8400140cb83f2008a061c2310045028e0a884b48127153c2d5402185a6008203cc1fd046500d614480bb0551008e01a8461087e114401180cb08c9008e011827d08aa114403c824f012607ec14f840508360fa401a82c10572030c23183a7062a0c1c1bb83b308de0cac0d085a700ba04d418b80a305ee16ca061c4550046024c0fd80ed08c5028e236841708d5024e03c845e8047117403c845f004606d422c843f035a09e406180d6804701e401a800b058e006415c8229011e008c1d7838904b20c6c06a402388c6114423282890526008a03cc0e108ba10fc03c821308c609f404d81b5082e0fcc128845906e210141f480a30116024a03cc43f08a200d4080810d0876) (q (ReplayFast.packedGroup 6 0xcac106400b801612d40a98219039a135c1a4814b065607a402d859e801311ec04684dc800b00040d1835509c5000e0a9834905410006001850f000e000c283800f0002068400184c28003000c2548009006a000c04a8011092e026c083800d074e09ec18383b306e200040598487000a006c286400d874e109c21683d506fe067c128815f05de1432000c113000100160c4811305de06641ce80dd02d605940068005021201c40614011800e000c28380110006143a000c0590001004600880030a15004600880090006003c25481a109860e3404a80210056070c009401180060e9c13d84e30342130c014850c801f000c271400989a6000e00f80150006002400a8011032e11041804009834204640cb83d707160f1c01d827505620d3c0118301018e0cf40b480270162015412080a906ca16fa001c01f002a065c1eb80130342002414b8019004a0cc41cd801700060b9c1368271075a0354016835302da05bc0b582f901ba08f401880c105b607d40078085000e02f404380a88033006400f8015032e0f5c00981a100120a5c01780250736005c136802d02da05bc06e803105b6003c253802b0945003e02a800e805f007c00a819707ae004c0d081af00aa1334268802b881e09da00fc49d098a002400bc01706620304020400b83fe07ec26a835709ad0026004818b003e00540058025872616f41d0816f0675002e0048393003e00541e383ad0756062c1a080cd056206841828313000606741a9800b004a099400381b5035e053405e40258342062c019804101da00f402a401f893a002400f802503160fe40b7818b0739009624e800903160e4c04a83f9004203641a0816f02c60cc41cf8041075a007c06480cd033a0d4c0da847100de013c049401f803e137a004c0090033001c2654009805600540048371032a0f5c009838b078e13441d2829c801300ac00a819507ae00941ce83e700120c14187849b00260e2c1e38275084602c400c800b036a015c1a1808f023e024a015c1a7004b0684262401f872e005400f800709b5007e00f8397002a138200fc01f072e005424e401f872e00542498397082e012c13d809b04a210141f480a500ba01b4045840307aa0e9c012832b07e60dc400a801f096a00bc04a8017006e040401580b0806f03440c58064805f0e5c00a84c4805709d404c401f822600540d3401b8506037c1284015834200542478015091a007c059801a803f00cc248401b88ea0684091802b023500560d080150036126405980330965006e00d8015094e02cc01984d0803700540178037003e032c05984a50882006a01bc007094202cc01b402f802a001c0178039007e129401984ce807f00fc2518033099900fe127828304ee10b41bf829f03f6011424d8117098d00e625080378066132a017c283002a001c05984a50942011c2514029865e009618e8250803f15ac0d081af005605c407f40158342001c01b8015098212ec25f84490896006a00ac037000e0054242847f090610d4219801b882e09441f98013080a0dc414583e900da022c11281c50155005601b800700c20054281809b04fa07cc1f48405022213a4048820f003613cc0fe810e802b005413e824f007e00bc1f48405053e04440fe84eb041e13d200ac0070a0a005414180610b4e0f7c2178007074e116c22e81a10052004c1bb8042802b001c282845b08ba01840d081a90b4e007c01c80ab07c2139c278833707ca075c258830b01a60db41b58025002900a614581a1052e02ac19b8387038a102c112823f02e600a41e5836906c500e61a781150415007e048801f007202aa021c3b50056000201bc1a1006e130425e82830342001c25d84bf08f2111c1488205045a093c04d83a7082e0fcc0568403080a101c009837506e60cac19683e907ca024414585a7096e017402f82f503d606ec0ea82370112077201bc007006e1404284848100f608b201fc061008500de0038037007e121201bc007006e0234282404784a20b2c20240438102094201fc47f0906098c13b403d83420cc405083f8806b044c0d3402d812e0cc2015c58101c900561b385810151003e2a6837d0aed001e003821d017202d424e4007850e0964003825b056608d40288295002a027c05b81a308ee123400784a7007a068424c400f8046003c2854015850e001c12d82950176138c12d8287046a00ac2624007802a00b4028823d07f60a1c10482a9016e0bc40ef82590342001c0768210805b0054016850d02621292016c02d002a121c0988476805b00d400a802d054a068c05b82f10436068425384a3007a1262016c015007e04c401a8013004609640d181a1094e0ddc01680430aee043415f84bd0bb612da016c5d7035200b201fc015034600fc2544043821a015201fc259016e175c287801306ee02dc276850b05ea15cc15f8576807b01840ac832f0a7207842d4402d850e0964035821b047e00b201ac015092e04c4246402d878e0f2c13883ab069a00b401c8042802b0a1c12c8293007a00fc02380af0412077c02882a905e200d411d823d047e0fec05385c300c60052023c493007e00f4143825909ba137c26a82f509c6012426b84dd08f6069425a815900c214dc03481210a8900fe01e806b047e113c06b84e2807b0a1c12c84e3009a06f410481df05e2012c0d3803d0376) (ReplayFast.packedGroup 2 0xe8007000600040d184da800700040d184930002000c0d1849c8007000c00081a3089e019c27140038002068c0d284b50012001400081a3034a026c13e84b509ba137c0838153045a101420483e9081a029402e828f00161354001828d09ae))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10544 : (runProg 5 (evenMask 217) (s10544,get4 s10544 0) p10544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h31 h64 h76 h78 h87 h88 h90 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u95 := (R u31 Z1572 31)
  have u32 := (R u31 (R u29 (R u23 Z1574 23) 29) 31)
  have u27 := (R u31 (R u29 (R u23 Z1583 23) 29) 31)
  have u15 := (R u31 (R u29 (R u23 Z1586 23) 29) 31)
  have u63 := (R u31 (R u29 (R u23 Z1587 23) 29) 31)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10544 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2067,Z3756,(R u1 Z3 1)⟩,⟨Z380,(R u45 Z2336 45),(R (R Z4747 u12 12) u76 76),Z380⟩,⟨(R Z1040 u88 88),Z2659,(R (R Z5047 u12 12) u76 76),(R Z1040 u88 88)⟩,⟨(R Z1408 u95 95),(R u90 Z2988 90),(R Z7423 u88 88),(R Z1408 u95 95)⟩⟩,⟨⟨(R u1 Z38 1),Z2100,Z3861,(R u1 Z38 1)⟩,⟨(R (R Z665 u78 78) u93 93),(R (R Z2458 u16 16) u64 64),(R (R (R Z4932 u12 12) u15 15) u76 76),(R (R Z665 u78 78) u93 93)⟩,⟨Z1107,(R u113 Z2708 113),(R Z6766 u16 16),Z1107⟩,⟨(R u90 Z1556 90),(R Z3103 u128 128),(R (R Z7629 u64 64) u128 128),(R u90 Z1556 90)⟩⟩,⟨⟨Z160,(R u107 Z2230 107),(R (R (R Z4054 u12 12) u15 15) u76 76),Z160⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2513 113),(R (R Z4964 u12 12) u76 76),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1154 23),(R u102 Z2777 102),Z7089,(R u23 Z1154 23)⟩,⟨(R u102 Z1768 102),(R Z3208 u128 128),(R u102 Z1768 102),(R u102 Z1768 102)⟩⟩,⟨⟨Z261,(R u45 Z2312 45),(R (R Z4112 u12 12) u76 76),Z261⟩,⟨(R Z988 u87 87),(R u113 Z2555 113),(R (R (R Z5019 u12 12) u32 32) u76 76),(R Z988 u87 87)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z2865 u64 64),(R Z7325 u16 16),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u102 Z1985 102),Z3454,(R u102 Z1985 102),(R u102 Z1985 102)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u102 Z2077 102),Z3761,(R u65 Z22 65)⟩,⟨(R u1 Z414 1),(R u109 Z2358 109),(R (R Z4758 u32 32) u78 78),(R u1 Z414 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z2666,(R (R Z5051 u12 12) u76 76),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u90 Z1440 90),Z2993,(R (R Z7485 u64 64) u128 128),(R u90 Z1440 90)⟩⟩,⟨⟨(R u65 Z66 65),Z2155,Z3874,(R u65 Z66 65)⟩,⟨Z772,(R Z2482 u128 128),(R (R (R (R Z4936 u12 12) u15 15) u63 63) u76 76),Z772⟩,⟨Z1127,(R u113 Z2726 113),(R (R Z6920 u16 16) u88 88),Z1127⟩,⟨Z1663,(R u109 Z3134 109),(R (R (R Z7684 u64 64) u88 88) u128 128),Z1663⟩⟩,⟨⟨(R Z188 u76 76),(R u43 Z2243 43),(R (R Z4062 u12 12) u76 76),(R Z188 u76 76)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2519 113),(R (R (R Z4996 u12 12) u27 27) u76 76),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1158 23),(R u23 Z2797 23),Z7160,(R u23 Z1158 23)⟩,⟨(R u43 Z1789 43),(R (R Z3261 u95 95) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩⟩,⟨⟨(R u23 Z310 23),(R u109 Z2320 109),(R Z4268 u27 27),(R u23 Z310 23)⟩,⟨Z1000,(R u113 Z2605 113),(R (R Z5026 u12 12) u76 76),Z1000⟩,⟨(R u90 Z1337 90),Z2872,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u90 Z1337 90)⟩,⟨(R u102 Z1993 102),Z3498,(R u102 Z1993 102),(R u102 Z1993 102)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2083,Z3793,(R u65 Z27 65)⟩,⟨(R u107 Z551 107),(R u45 (R u43 Z2383 43) 45),(R (R (R (R Z4909 u12 12) u27 27) u76 76) u78 78),(R u107 Z551 107)⟩,⟨(R (R Z1094 u87 87) u93 93),Z2671,(R (R Z5148 u32 32) u78 78),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1446,(R u107 Z3042 107),(R Z7501 u88 88),Z1446⟩⟩,⟨⟨(R u1 Z89 1),Z2203,Z3881,(R u1 Z89 1)⟩,⟨(R Z776 u95 95),(R u49 Z2496 49),(R (R Z4947 u12 12) u76 76),(R Z776 u95 95)⟩,⟨(R Z1144 u88 88),(R Z2757 u38 38),Z6942,(R Z1144 u88 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z3181 u30 30) u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u65 Z225 65),(R u43 Z2250 43),(R (R (R Z4084 u12 12) u32 32) u76 76),(R u65 Z225 65)⟩,⟨(R u90 Z920 90),(R u49 Z2528 49),(R (R (R Z5000 u12 12) u27 27) u76 76),(R u90 Z920 90)⟩,⟨(R u23 Z1204 23),(R Z2835 u87 87),(R (R Z7286 u64 64) u128 128),(R u23 Z1204 23)⟩,⟨Z1837,Z3328,Z1837,Z1837⟩⟩,⟨⟨(R Z347 u87 87),(R u109 Z2325 109),(R Z4568 u32 32),(R Z347 u87 87)⟩,⟨Z1018,(R u113 Z2617 113),(R (R Z5037 u12 12) u76 76),Z1018⟩,⟨(R u90 Z1344 90),Z2946,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u90 Z1344 90)⟩,⟨Z2041,Z3620,Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u102 Z2088 102),Z3830,(R u65 Z32 65)⟩,⟨Z618,(R u109 (R u107 Z2421 107) 109),(R (R (R Z4922 u12 12) u15 15) u76 76),Z618⟩,⟨Z1099,Z2677,(R (R Z5155 u32 32) u78 78),Z1099⟩,⟨(R u90 Z1454 90),Z3067,Z7584,(R u90 Z1454 90)⟩⟩,⟨⟨(R u65 Z126 65),(R u43 Z2222 43),Z4040,(R u65 Z126 65)⟩,⟨Z823,(R u113 Z2509 113),(R (R Z4960 u12 12) u76 76),Z823⟩,⟨(R u31 (R u23 Z1150 23) 31),Z2773,(R (R (R Z6981 u64 64) u88 88) u128 128),(R u31 (R u23 Z1150 23) 31)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3204,(R (R Z7826 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z2273 107),(R (R Z4100 u12 12) u76 76),(R u65 Z237 65)⟩,⟨Z971,(R u113 Z2550 113),(R (R (R Z5015 u12 12) u32 32) u76 76),Z971⟩,⟨Z1217,Z2840,(R (R Z7320 u16 16) u88 88),Z1217⟩,⟨Z1882,Z3412,Z1882,Z1882⟩⟩,⟨⟨Z353,(R u45 Z2330 45),(R (R Z4736 u12 12) u76 76),Z353⟩,⟨Z1025,Z2648,(R (R Z5043 u12 12) u76 76),Z1025⟩,⟨(R u90 Z1351 90),(R Z2970 u26 26),(R Z7411 u88 88),(R u90 Z1351 90)⟩,⟨Z2056,Z3665,Z2056,Z2056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2068,Z3758,(R u1 Z9 1)⟩,⟨Z381,(R u45 Z2339 45),(R (R Z4748 u12 12) u76 76),Z381⟩,⟨(R Z1041 u88 88),Z2662,(R (R Z5048 u12 12) u76 76),(R Z1041 u88 88)⟩,⟨(R Z1409 u95 95),(R u90 Z2990 90),(R (R (R Z7433 u64 64) u88 88) u128 128),(R Z1409 u95 95)⟩⟩,⟨⟨(R u1 Z44 1),(R u45 (R u43 Z2103 43) 45),Z3866,(R u1 Z44 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z2459 u16 16) u64 64),(R (R (R Z4933 u12 12) u15 15) u76 76),(R (R Z694 u16 16) u30 30)⟩,⟨Z1108,(R u113 Z2714 113),(R (R (R Z6855 u30 30) u64 64) u128 128),Z1108⟩,⟨(R u90 Z1558 90),(R Z3104 u128 128),(R Z7639 u88 88),(R u90 Z1558 90)⟩⟩,⟨⟨(R Z165 u12 12),(R u107 Z2238 107),(R (R (R Z4056 u12 12) u15 15) u76 76),(R Z165 u12 12)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2514 113),(R (R (R Z4965 u12 12) u63 63) u76 76),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1155 23),Z2778,Z7101,(R u23 Z1155 23)⟩,⟨(R u102 Z1770 102),(R Z3210 u128 128),(R u102 Z1770 102),(R u102 Z1770 102)⟩⟩,⟨⟨(R Z270 u38 38),(R u109 Z2315 109),(R (R Z4116 u12 12) u76 76),(R Z270 u38 38)⟩,⟨Z989,(R u113 Z2558 113),(R (R (R (R Z5020 u12 12) u32 32) u63 63) u76 76),Z989⟩,⟨(R u90 Z1284 90),(R Z2866 u64 64),(R Z7327 u16 16),(R u90 Z1284 90)⟩,⟨(R u102 Z1990 102),Z3456,(R u102 Z1990 102),(R u102 Z1990 102)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u102 Z2078 102),Z3762,(R u65 Z23 65)⟩,⟨Z459,(R u109 (R u102 Z2360 102) 109),(R Z4864 u32 32),Z459⟩,⟨(R (R Z1090 u87 87) u93 93),Z2667,(R (R (R Z5053 u12 12) u63 63) u76 76),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u90 Z1441 90),(R u107 Z3031 107),Z7490,(R u90 Z1441 90)⟩⟩,⟨⟨(R u65 Z67 65),Z2175,Z3875,(R u65 Z67 65)⟩,⟨(R Z773 u95 95),(R Z2484 u128 128),(R (R Z4937 u12 12) u76 76),(R Z773 u95 95)⟩,⟨Z1138,Z2734,(R Z6928 u16 16),Z1138⟩,⟨(R (R (R Z1673 u88 88) u95 95) u128 128),(R u109 Z3143 109),(R (R (R Z7687 u64 64) u88 88) u128 128),(R (R (R Z1673 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),(R u43 Z2245 43),(R (R Z4064 u12 12) u76 76),(R Z189 u76 76)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2521 113),(R (R (R Z4997 u12 12) u27 27) u76 76),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u31 (R u23 Z1159 23) 31),Z2815,(R Z7175 u16 16),(R u31 (R u23 Z1159 23) 31)⟩,⟨(R u43 Z1792 43),(R (R Z3262 u95 95) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩⟩,⟨⟨Z328,(R u109 Z2322 109),Z4292,Z328⟩,⟨Z1001,(R u113 Z2613 113),(R (R Z5027 u12 12) u76 76),Z1001⟩,⟨(R u90 Z1338 90),(R (R Z2888 u88 88) u128 128),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u90 Z1338 90)⟩,⟨(R u102 Z1994 102),Z3546,(R u102 Z1994 102),(R u102 Z1994 102)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2085,Z3799,(R u65 Z29 65)⟩,⟨(R u107 Z556 107),(R u109 (R u107 Z2409 107) 109),(R (R (R (R Z4911 u12 12) u32 32) u76 76) u78 78),(R u107 Z556 107)⟩,⟨Z1095,Z2672,(R (R Z5151 u32 32) u78 78),Z1095⟩,⟨Z1448,(R u107 Z3044 107),(R (R (R Z7538 u30 30) u64 64) u128 128),Z1448⟩⟩,⟨⟨(R u1 Z91 1),Z2204,(R (R Z3974 u12 12) u76 76),(R u1 Z91 1)⟩,⟨Z811,(R u49 Z2505 49),(R (R (R Z4954 u12 12) u27 27) u76 76),Z811⟩,⟨(R Z1145 u88 88),(R u102 Z2763 102),(R Z6959 u88 88),(R Z1145 u88 88)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z3182 u30 30) u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 (R u1 Z1697 1) 49)⟩⟩,⟨⟨(R u65 Z226 65),(R u107 Z2269 107),(R (R Z4088 u12 12) u76 76),(R u65 Z226 65)⟩,⟨(R u90 Z924 90),(R u49 Z2529 49),(R (R (R (R Z5001 u12 12) u27 27) u63 63) u76 76),(R u90 Z924 90)⟩,⟨(R u23 Z1205 23),(R Z2836 u87 87),(R Z7294 u16 16),(R u23 Z1205 23)⟩,⟨Z1853,Z3351,Z1853,Z1853⟩⟩,⟨⟨(R Z349 u87 87),(R u109 Z2326 109),(R Z4576 u32 32),(R Z349 u87 87)⟩,⟨Z1019,Z2628,(R (R Z5039 u12 12) u76 76),Z1019⟩,⟨(R u90 Z1345 90),Z2947,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u90 Z1345 90)⟩,⟨Z2043,Z3637,Z2043,Z2043⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u102 Z2089 102),Z3849,(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2435,(R (R (R (R Z4925 u12 12) u15 15) u27 27) u76 76),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1101,Z2679,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1101⟩,⟨Z1457,(R Z3073 u64 64),(R Z7600 u30 30),Z1457⟩⟩,⟨⟨(R u65 Z127 65),(R u107 Z2226 107),Z4044,(R u65 Z127 65)⟩,⟨(R (R Z824 u76 76) u78 78),(R u113 Z2510 113),(R (R Z4961 u12 12) u76 76),(R (R Z824 u76 76) u78 78)⟩,⟨(R u23 Z1151 23),(R u102 Z2774 102),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u23 Z1151 23)⟩,⟨Z1731,(R Z3205 u128 128),(R (R Z7848 u64 64) u128 128),Z1731⟩⟩,⟨⟨(R u65 Z239 65),(R u107 Z2274 107),(R (R Z4102 u12 12) u76 76),(R u65 Z239 65)⟩,⟨(R Z984 u87 87),(R u113 Z2551 113),(R (R (R Z5016 u12 12) u32 32) u76 76),(R Z984 u87 87)⟩,⟨Z1220,Z2853,(R Z7321 u16 16),Z1220⟩,⟨Z1887,Z3417,Z1887,Z1887⟩⟩,⟨⟨Z363,(R u45 Z2332 45),(R (R (R Z4741 u12 12) u32 32) u76 76),Z363⟩,⟨Z1031,Z2651,(R (R Z5044 u12 12) u76 76),Z1031⟩,⟨(R u90 Z1352 90),(R u90 Z2976 90),Z7412,(R u90 Z1352 90)⟩,⟨Z2057,Z3708,Z2057,Z2057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2069,Z3759,(R u65 Z19 65)⟩,⟨Z383,(R u109 Z2356 109),(R (R Z4749 u12 12) u76 76),Z383⟩,⟨Z1042,Z2663,(R (R Z5049 u12 12) u76 76),Z1042⟩,⟨(R Z1411 u95 95),(R u90 Z2991 90),Z7440,(R Z1411 u95 95)⟩⟩,⟨⟨(R u65 Z62 65),(R u109 (R u107 Z2129 107) 109),Z3868,(R u65 Z62 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z2460 u16 16) u64 64),(R (R (R Z4934 u12 12) u15 15) u76 76),(R (R Z695 u16 16) u30 30)⟩,⟨Z1111,(R u113 Z2720 113),(R (R Z6873 u64 64) u128 128),Z1111⟩,⟨(R u90 Z1563 90),Z3105,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u90 Z1563 90)⟩⟩,⟨⟨(R Z166 u12 12),(R u107 Z2240 107),(R (R Z4060 u12 12) u76 76),(R Z166 u12 12)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u113 Z2516 113),(R (R (R (R Z4992 u12 12) u27 27) u32 32) u76 76),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u31 (R u23 Z1156 23) 31),Z2782,(R Z7113 u88 88),(R u31 (R u23 Z1156 23) 31)⟩,⟨(R u102 Z1774 102),(R Z3258 u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩⟩,⟨⟨(R u102 Z286 102),(R u109 Z2316 109),(R (R (R Z4120 u12 12) u63 63) u76 76),(R u102 Z286 102)⟩,⟨Z993,(R u49 Z2579 49),(R (R Z5023 u12 12) u76 76),Z993⟩,⟨(R Z1306 u93 93),Z2867,(R Z7328 u16 16),(R Z1306 u93 93)⟩,⟨(R u102 Z1991 102),Z3458,(R u102 Z1991 102),(R u102 Z1991 102)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u102 Z2079 102),Z3763,(R u65 Z24 65)⟩,⟨(R (R Z483 u12 12) u26 26),(R u109 Z2361 109),(R (R (R (R Z4904 u12 12) u15 15) u76 76) u78 78),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1091 u87 87),Z2668,(R (R (R Z5055 u12 12) u63 63) u76 76),(R Z1091 u87 87)⟩,⟨(R u90 Z1443 90),(R u107 Z3035 107),(R Z7492 u30 30),(R u90 Z1443 90)⟩⟩,⟨⟨(R u65 Z68 65),Z2176,Z3878,(R u65 Z68 65)⟩,⟨(R Z774 u95 95),(R Z2485 u128 128),(R (R Z4943 u12 12) u76 76),(R Z774 u95 95)⟩,⟨Z1141,Z2736,Z6933,Z1141⟩,⟨(R (R (R Z1675 u88 88) u95 95) u128 128),(R u109 Z3145 109),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R (R Z1675 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),(R u43 Z2247 43),(R (R (R Z4076 u12 12) u27 27) u76 76),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u49 Z2523 49),(R (R (R Z4998 u12 12) u27 27) u76 76),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1161 23),Z2818,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u23 Z1161 23)⟩,⟨(R u107 Z1815 107),Z3322,(R u107 Z1815 107),(R u107 Z1815 107)⟩⟩,⟨⟨Z331,(R u109 Z2323 109),Z4308,Z331⟩,⟨Z1008,(R u113 Z2614 113),(R (R (R Z5028 u12 12) u63 63) u76 76),Z1008⟩,⟨(R u90 Z1339 90),(R (R Z2892 u88 88) u128 128),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u90 Z1339 90)⟩,⟨(R u102 Z1995 102),Z3553,(R u102 Z1995 102),(R u102 Z1995 102)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u102 Z2086 102),Z3813,(R u65 Z30 65)⟩,⟨(R u107 Z557 107),(R u109 (R u107 Z2419 107) 109),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u107 Z557 107)⟩,⟨Z1096,Z2675,(R (R Z5153 u32 32) u78 78),Z1096⟩,⟨(R u90 Z1450 90),(R u107 Z3045 107),(R Z7567 u88 88),(R u90 Z1450 90)⟩⟩,⟨⟨(R u65 Z116 65),Z2206,(R (R Z3976 u12 12) u76 76),(R u65 Z116 65)⟩,⟨Z812,(R u113 Z2506 113),(R (R (R Z4956 u12 12) u32 32) u76 76),Z812⟩,⟨(R Z1147 u88 88),Z2769,Z6967,(R Z1147 u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z3183 u30 30),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u65 Z227 65),(R u107 Z2270 107),(R (R Z4096 u12 12) u76 76),(R u65 Z227 65)⟩,⟨Z932,(R u49 Z2530 49),(R (R (R Z5012 u12 12) u32 32) u76 76),Z932⟩,⟨(R u23 Z1207 23),(R Z2837 u87 87),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u23 Z1207 23)⟩,⟨Z1858,Z3357,Z1858,Z1858⟩⟩,⟨⟨(R Z350 u87 87),(R u109 Z2327 109),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z350 u87 87)⟩,⟨Z1023,Z2645,(R (R Z5040 u12 12) u76 76),Z1023⟩,⟨(R u90 Z1348 90),Z2957,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u90 Z1348 90)⟩,⟨Z2044,Z3654,Z2044,Z2044⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u102 Z2090 102),Z3854,(R u1 Z36 1)⟩,⟨(R u109 Z657 109),(R Z2456 u64 64),(R (R (R (R Z4927 u12 12) u15 15) u32 32) u76 76),(R u109 Z657 109)⟩,⟨Z1102,Z2680,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1102⟩,⟨(R u31 (R u29 Z1477 29) 31),(R Z3100 u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u31 (R u29 Z1477 29) 31)⟩⟩,⟨⟨(R u65 Z128 65),(R u107 Z2228 107),(R Z4048 u63 63),(R u65 Z128 65)⟩,⟨(R (R Z825 u76 76) u78 78),(R u113 Z2511 113),(R (R Z4962 u12 12) u76 76),(R (R Z825 u76 76) u78 78)⟩,⟨(R u23 Z1152 23),Z2775,(R (R Z7033 u64 64) u128 128),(R u23 Z1152 23)⟩,⟨Z1755,(R Z3206 u128 128),Z1755,Z1755⟩⟩,⟨⟨Z247,(R u107 Z2276 107),(R (R Z4104 u12 12) u76 76),Z247⟩,⟨(R Z985 u87 87),(R u113 Z2552 113),(R (R (R Z5017 u12 12) u32 32) u76 76),(R Z985 u87 87)⟩,⟨(R Z1227 u32 32),Z2856,(R Z7322 u16 16),(R Z1227 u32 32)⟩,⟨(R Z1913 u38 38),Z3420,(R Z1913 u38 38),(R Z1913 u38 38)⟩⟩,⟨⟨Z365,(R u45 Z2333 45),(R (R Z4745 u12 12) u76 76),Z365⟩,⟨(R Z1036 u88 88),Z2653,(R (R Z5045 u12 12) u76 76),(R Z1036 u88 88)⟩,⟨(R u90 Z1357 90),(R u90 Z2979 90),(R Z7414 u30 30),(R u90 Z1357 90)⟩,⟨Z2058,Z3712,Z2058,Z2058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u102 Z2076 102),Z3760,(R u65 Z20 65)⟩,⟨Z394,(R u109 (R u102 Z2357 102) 109),(R (R (R Z4750 u12 12) u63 63) u76 76),Z394⟩,⟨(R u29 (R u23 Z1044 23) 29),Z2665,(R (R (R Z5050 u12 12) u63 63) u76 76),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R Z1412 u95 95),(R u90 Z2992 90),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z1412 u95 95)⟩⟩,⟨⟨(R u65 Z64 65),(R u109 (R u107 Z2139 107) 109),Z3873,(R u65 Z64 65)⟩,⟨Z752,Z2479,(R (R (R Z4935 u12 12) u15 15) u76 76),Z752⟩,⟨Z1114,(R u113 Z2725 113),(R Z6919 u16 16),Z1114⟩,⟨(R (R Z1569 u78 78) u93 93),(R u45 (R u29 Z3115 29) 45),(R (R (R Z7672 u64 64) u88 88) u128 128),(R (R Z1569 u78 78) u93 93)⟩⟩,⟨⟨(R Z167 u12 12),(R u107 Z2241 107),(R (R Z4061 u12 12) u76 76),(R Z167 u12 12)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2518 113),(R (R (R Z4995 u12 12) u27 27) u76 76),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u31 (R u23 Z1157 23) 31),Z2787,(R (R (R Z7144 u30 30) u64 64) u128 128),(R u31 (R u23 Z1157 23) 31)⟩,⟨Z1781,(R (R Z3260 u95 95) u128 128),Z1781,Z1781⟩⟩,⟨⟨(R Z294 u78 78),(R u109 Z2317 109),(R Z4266 u27 27),(R Z294 u78 78)⟩,⟨Z998,(R u113 Z2602 113),(R (R Z5024 u12 12) u76 76),Z998⟩,⟨(R u90 Z1334 90),Z2869,(R Z7330 u16 16),(R u90 Z1334 90)⟩,⟨(R u102 Z1992 102),Z3491,(R u102 Z1992 102),(R u102 Z1992 102)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2081,Z3769,(R u65 Z26 65)⟩,⟨(R (R Z507 u76 76) u78 78),(R u109 (R u102 Z2363 102) 109),(R (R (R Z4906 u12 12) u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1093 u93 93),Z2669,(R (R (R Z5056 u12 12) u63 63) u76 76),(R Z1093 u93 93)⟩,⟨Z1444,(R u107 Z3037 107),(R (R Z7500 u64 64) u128 128),Z1444⟩⟩,⟨⟨(R u65 Z71 65),Z2202,Z3879,(R u65 Z71 65)⟩,⟨(R Z775 u95 95),(R u49 Z2490 49),(R (R Z4946 u12 12) u76 76),(R Z775 u95 95)⟩,⟨(R Z1143 u88 88),Z2749,(R Z6934 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z1676 u88 88) u95 95) u128 128),Z3158,(R (R (R Z7740 u30 30) u64 64) u128 128),(R (R (R Z1676 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R u43 Z2248 43),(R (R (R Z4082 u12 12) u32 32) u76 76),(R u65 Z221 65)⟩,⟨Z906,(R u49 Z2527 49),(R (R (R Z4999 u12 12) u27 27) u76 76),Z906⟩,⟨(R u31 (R u23 Z1163 23) 31),Z2821,(R (R (R Z7237 u64 64) u88 88) u128 128),(R u31 (R u23 Z1163 23) 31)⟩,⟨Z1833,Z3324,Z1833,Z1833⟩⟩,⟨⟨Z335,(R u109 Z2324 109),Z4348,Z335⟩,⟨Z1017,(R u113 Z2616 113),(R (R Z5036 u12 12) u76 76),Z1017⟩,⟨(R u90 Z1340 90),(R u49 Z2902 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u90 Z1340 90)⟩,⟨Z2032,Z3589,Z2032,Z2032⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u102 Z2087 102),Z3829,(R u65 Z31 65)⟩,⟨(R u107 Z558 107),(R u109 (R u107 Z2420 107) 109),(R (R (R (R Z4920 u12 12) u63 63) u76 76) u78 78),(R u107 Z558 107)⟩,⟨Z1098,Z2676,(R (R Z5154 u32 32) u78 78),Z1098⟩,⟨(R u90 Z1452 90),Z3052,(R (R (R Z7577 u64 64) u88 88) u128 128),(R u90 Z1452 90)⟩⟩,⟨⟨(R u65 Z117 65),(R u43 Z2216 43),(R Z4012 u32 32),(R u65 Z117 65)⟩,⟨Z813,(R u113 Z2507 113),(R (R Z4957 u12 12) u76 76),Z813⟩,⟨(R u23 Z1149 23),(R u102 Z2772 102),(R Z6977 u88 88),(R u23 Z1149 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3193,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u65 Z232 65),(R u107 Z2271 107),(R (R Z4098 u12 12) u76 76),(R u65 Z232 65)⟩,⟨(R Z960 u27 27),(R u113 Z2549 113),(R (R (R Z5014 u12 12) u32 32) u76 76),(R Z960 u27 27)⟩,⟨(R u23 Z1211 23),(R Z2838 u87 87),(R Z7307 u16 16),(R u23 Z1211 23)⟩,⟨Z1862,Z3373,Z1862,Z1862⟩⟩,⟨⟨(R Z351 u87 87),(R u109 Z2328 109),(R (R (R Z4734 u12 12) u15 15) u76 76),(R Z351 u87 87)⟩,⟨Z1024,Z2646,(R (R Z5042 u12 12) u76 76),Z1024⟩,⟨(R u90 Z1350 90),Z2958,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u90 Z1350 90)⟩,⟨Z2048,Z3656,Z2048,Z2048⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u102 Z2091 102),Z3859,(R u1 Z37 1)⟩,⟨(R u109 Z659 109),(R Z2457 u16 16),(R (R (R Z4931 u12 12) u15 15) u76 76),(R u109 Z659 109)⟩,⟨Z1105,(R u49 Z2688 49),(R Z6736 u88 88),Z1105⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z3101 u128 128),(R (R Z7622 u64 64) u128 128),(R (R u29 Z1491 29) u30 30)⟩⟩,⟨⟨(R u65 Z130 65),(R u107 Z2229 107),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u65 Z130 65)⟩,⟨(R Z827 u78 78),(R u113 Z2512 113),(R (R Z4963 u12 12) u76 76),(R Z827 u78 78)⟩,⟨(R u31 (R u23 Z1153 23) 31),(R u102 Z2776 102),(R Z7055 u16 16),(R u31 (R u23 Z1153 23) 31)⟩,⟨(R Z1756 u38 38),(R Z3207 u128 128),(R Z1756 u38 38),(R Z1756 u38 38)⟩⟩,⟨⟨Z249,(R Z2294 u76 76),(R (R Z4108 u12 12) u76 76),Z249⟩,⟨Z986,(R u113 Z2554 113),(R (R (R Z5018 u12 12) u32 32) u76 76),Z986⟩,⟨Z1254,(R Z2864 u64 64),(R (R Z7323 u16 16) u30 30),Z1254⟩,⟨(R u109 (R u102 Z1918 102) 109),Z3452,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩⟩,⟨⟨Z372,(R u45 Z2335 45),(R (R Z4746 u12 12) u76 76),Z372⟩,⟨(R Z1037 u88 88),Z2654,(R (R (R Z5046 u12 12) u63 63) u76 76),(R Z1037 u88 88)⟩,⟨(R Z1407 u95 95),(R u90 Z2987 90),Z7419,(R Z1407 u95 95)⟩,⟨Z2066,Z3733,Z2066,Z2066⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10544 ok10544)
