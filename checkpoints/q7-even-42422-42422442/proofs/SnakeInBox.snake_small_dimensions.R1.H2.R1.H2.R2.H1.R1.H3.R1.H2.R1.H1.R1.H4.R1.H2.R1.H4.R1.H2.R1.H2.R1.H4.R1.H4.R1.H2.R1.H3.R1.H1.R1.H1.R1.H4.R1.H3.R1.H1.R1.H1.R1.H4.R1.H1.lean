import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s25347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 1279072873654468628) (lf 112162400469046) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172895966150788) (lf 765699906710355976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 96764003024944) (lf 7315742763) (lf 7315742763))) (node (node (lf 84122371432583) (lf 786499) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 1004399483054063624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806735) (lf 936852085981970444) (lf 61028331806735) (lf 61028331806735)) (lf 2023655)) (node (node (lf 113810124972175) (lf 10201071640) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 122606687879206) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 882795697656070180) (lf 974919) (lf 974919)) (lf 3162411)) (node (node (lf 46732801155093) (lf 10603724830) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 116011094638640) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 1099008062188847212) (lf 1826911) (lf 1826911)) (lf 3260777))) (node (node (node (lf 1597579) (lf 100066497396790) (lf 1597579) (lf 1597579)) (node (lf 8191210140077751713934) (lf 954865382027067450) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 7674611221371986198536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429720636300764741676) (lf 1098982774629367858) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2885787659) (lf 711647914417700880) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 1004399483322499084) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 846767998940528654) (lf 53331750412365) (lf 53331750412365)) (lf 1720444884832075870)) (node (node (lf 26939175837705) (lf 10201579544) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273753084066) (lf 130856044986478) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1630359) (lf 1098969579281874982) (lf 1630359) (lf 1630359)) (lf 3522871)) (node (node (lf 954862087250813074) (lf 100067101294636) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103916399583387) (lf 116011630624824) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 8781442902787499622436) (lf 942187) (lf 942187)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 109962102112320) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 116554675683392) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15772278987) (lf 8781587002582412951560) (lf 15772278987) (lf 15772278987)) (node (lf 1958097) (lf 130849266532408) (lf 1958097) (lf 1958097))) (node (node (lf 24740957921293) (lf 112159850332176) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812916909) (lf 950352989393338382) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432081) (lf 801728704534691860) (lf 14027432081) (lf 14027432081)) (lf 3195149)) (node (node (lf 114909770817679) (lf 100062001020956) (lf 114909770817679) (lf 114909770817679)) (node (lf 103915996995733) (lf 116009483436068) (lf 103915996995733) (lf 103915996995733)) (node (lf 761931) (lf 936845490254381104) (lf 761931) (lf 761931)) (lf 3227973)) (node (node (lf 10671546503) (lf 819754094670823476) (lf 10671546503) (lf 10671546503)) (node (lf 105015911309471) (lf 116011631624260) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 1071946878650482724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 10939924496))) (node (node (node (lf 79187223900077411688054791) (lf 109962102554696) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15503515783) (lf 13691240524) (lf 15503515783) (lf 15503515783)) (node (lf 121510062301381) (lf 1098966279404814348) (lf 121510062301381) (lf 121510062301381)) (lf 1675403390463279156)) (node (node (lf 774698310208405636) (lf 7822194189957278826520) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485351) (lf 122606285127700) (lf 7449485351) (lf 7449485351)) (node (lf 102762974726248130400632852) (lf 801722101290909716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3375389)) (node (node (lf 1204243) (lf 112158642372636) (lf 1204243) (lf 1204243)) (node (lf 11437233557518980268054) (lf 116009885696042) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1826971) (lf 10738270264) (lf 1826971) (lf 1826971)) (lf 3490135)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1663171) (lf 1071979320820219984) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1062942977796014122) (lf 16443547813) (lf 16443547813)) (lf 100066497314844)))) (node (node (node (node (lf 155655) (lf 94568939520044) (lf 155655) (lf 155655)) (node (lf 10551960965571011592206) (lf 954863183003811894) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 103364831543304) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 882808892869345328) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370119) (lf 1335422) (lf 110511187370119) (lf 110511187370119)) (node (lf 837764100167843978) (lf 122608298295304) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929432590) (lf 846758103335731214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023669)) (node (node (lf 7600770206283894702214) (lf 109961363914776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319406406334308386) (lf 122607493185586) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1777875) (lf 1071946882005975076) (lf 1777875) (lf 1777875)) (lf 3211569)) (node (node (lf 83417800140907063963435012) (lf 918821193858514974) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405158271937314840) (lf 1004410480854859824) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 778271) (lf 846770199440212004) (lf 778271) (lf 778271)) (lf 3195245))) (node (node (node (lf 1089541) (lf 954870335600754742) (lf 1089541) (lf 1089541)) (node (lf 10805821584) (lf 102263037886522) (lf 10805821584) (lf 10805821584)) (node (lf 972891882211819716) (lf 7674647250169005228040) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906676909) (lf 8781587025672157134898) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 810727106220032016) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 122608298328076) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412305) (lf 9002812826777043746830) (lf 53331750412305) (lf 53331750412305)) (lf 3187075)) (node (node (lf 10035389073414974177288) (lf 927828389891653660) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 1004393987374891044) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 103365502828586) (lf 6510288981) (lf 6510288981)) (lf 3359035)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 130856044576824) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925349) (lf 855781796741529636) (lf 1925349) (lf 1925349)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 10939531328) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 8456503360) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 846758103201513484) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941681) (lf 1062957276816310340) (lf 1941681) (lf 1941681))) (node (node (lf 80999653353768227677749252) (lf 79173293703184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 116011094360078) (lf 130303739076749) (lf 130303739076749)) (node (lf 942163) (lf 936836693356052500) (lf 942163) (lf 942163)) (lf 3375377)) (node (node (lf 97317584773261) (lf 109955995140124) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702322573461) (lf 950352991003951142) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 1098975076840013872) (lf 1007691) (lf 1007691)) (lf 3293511)) (node (node (lf 31337759285257) (lf 837768495193604148) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819284126) (lf 14966833256) (lf 12819284126) (lf 12819284126)) (node (lf 7047258181) (lf 936852087726800934) (lf 7047258181) (lf 7047258181)) (lf 774708756306296856))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 11879637129) (lf 113258154164302) (lf 11879637129) (lf 11879637129)) (node (lf 130306155323533) (lf 846766899294666764) (lf 130306155323533) (lf 130306155323533)) (lf 16443662549)) (node (node (lf 918828891447050372) (lf 7822230218754297856024) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436175) (lf 950357387842568212) (lf 7449436175) (lf 7449436175)) (node (lf 134704470204565) (lf 104463537209364) (lf 134704470204565) (lf 134704470204565)) (lf 3408159)) (node (node (lf 10134659219) (lf 8456503324) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968597014) (lf 122608298573866) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2056395) (lf 107764757299268) (lf 2056395) (lf 2056395)) (lf 3318163)) (node (node (lf 972865490711117960) (lf 12080627764) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97926681115941660810297348) (lf 1071986468652433516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 936852087995236394) (lf 7047274535) (lf 7047274535)) (lf 109964249595932)))) (node (node (node (node (lf 1204357) (lf 819754099167117364) (lf 1204357) (lf 1204357)) (node (lf 88521357615247) (lf 100064014630966) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 1062937482117349384) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 1071960077219250224) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268778629) (lf 684626316653428752) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578863022218) (lf 1062972116733624328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 792721504877281294) (lf 131405532684431) (lf 131405532684431)) (lf 8523833459)) (node (node (lf 927828394254614662) (lf 7822347312344609701912) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100617462112403) (lf 14966833312) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777815) (lf 801732003874881574) (lf 1777815) (lf 1777815)) (lf 3195187)) (node (node (lf 117108257235091) (lf 954849990877544478) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414197357163462698) (lf 122607492333618) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1585320401457348696) (lf 8781415881189735350308) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 954873077803057216) (lf 352291) (lf 352291)) (node (lf 972891882211819656) (lf 936852085713534984) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8523735147) (lf 9003083062545895768114) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624270987) (lf 102264245534736) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 1062972117002059788) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858317001) (lf 103363623321614) (lf 114912858317001) (lf 114912858317001)) (lf 3293443)) (node (node (lf 79724190736521) (lf 954857684640038940) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 950357388916310052) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288921) (lf 93469226631210) (lf 6510288921) (lf 6510288921)) (lf 3375425)) (node (node (lf 3691241495) (lf 116559775957036) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150619963546) (lf 116011631607876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 1071946878650089508) (lf 1925351) (lf 1925351)) (lf 3506559))) (node (node (node (lf 13221798021) (lf 1597504) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 927851482857455688) (lf 15369412773) (lf 15369412773)) (node (lf 44535388872717) (lf 792721504743063564) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255332403) (lf 129754989428840) (lf 8255332403) (lf 8255332403))) (node (node (lf 81000834017453136398098436) (lf 954846689523630104) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 950367283044712462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1990867) (lf 6567779561946705330196) (lf 1990867) (lf 1990867)) (lf 3358995)) (node (node (lf 114909770817673) (lf 6442975260) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702322458773) (lf 122608164323366) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 936846589766008882) (lf 1827037) (lf 1827037)) (lf 3342667)) (node (node (lf 10330573028832560988168) (lf 98964502741044) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 21475369008) (lf 130856850538606) (lf 21475369008) (lf 21475369008)) (node (lf 7315693605) (lf 7674638261661448142890) (lf 7315693605) (lf 7315693605)) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 116559172075604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11141415048) (lf 14228111444) (lf 11141415048) (lf 11141415048)) (node (lf 130306960629901) (lf 846773496364531724) (lf 130306960629901) (lf 130306960629901)) (lf 16443416757)) (node (node (lf 2080514063) (lf 100065759117336) (lf 2080514063) (lf 2080514063)) (node (lf 3288702993) (lf 1062965520469164052) (lf 3288702993) (lf 3288702993)) (node (lf 9002984002601856041108) (lf 7674728321559367811092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 810734800788160542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1004417077522071594) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 130854501482606) (lf 6510321749) (lf 6510321749)) (lf 3473761)) (node (node (lf 3959676955) (lf 900819985864589366) (lf 3959676955) (lf 3959676955)) (node (lf 112713432342661) (lf 7674476113383164837896) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720617126) (lf 1098981674580869162) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1335324)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 109963645616186) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874309) (lf 846767998537875464) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 103366038847538) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490135177) (lf 927820693310242832) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416811) (lf 1004392886252634124) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 1062937482520002574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846315707)) (node (node (lf 44531361898509) (lf 116558433779736) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816619585683) (lf 14161281128) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827015) (lf 936839992696242214) (lf 1827015) (lf 1827015)) (lf 3326259)) (node (node (lf 117110136316053) (lf 810742495222071340) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559979) (lf 950373882530496562) (lf 105016045559979) (lf 105016045559979)) (node (lf 876645) (lf 846773497975144484) (lf 876645) (lf 876645)) (lf 3277173))) (node (node (node (lf 2483200005) (lf 954870335869190202) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 13690830912) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 936853185225162760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 107759119401016) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 79171280175120) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 950349690858405902) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858284177) (lf 738678309751390228) (lf 114912858284177) (lf 114912858284177)) (lf 3178761)) (node (node (lf 88520417992841) (lf 12080021532) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864357) (lf 122608164306980) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368537) (lf 96767761121328) (lf 14564368537) (lf 14564368537)) (lf 3522881)) (node (node (lf 10268893319) (lf 819754092523339828) (lf 10268893319) (lf 10268893319)) (node (lf 103916332548268) (lf 129756533588076) (lf 103916332548268) (lf 103916332548268)) (node (lf 1990891) (lf 1062952877159186468) (lf 1990891) (lf 1990891)) (lf 878301992559493136))) (node (node (node (lf 1543577607) (lf 927851487487967304) (lf 1543577607) (lf 1543577607)) (node (lf 6912663591) (lf 13422805064) (lf 6912663591) (lf 6912663591)) (node (lf 114912724082885) (lf 104464343203852) (lf 114912724082885) (lf 114912724082885)) (lf 16846348531)) (node (node (lf 95117487743109) (lf 7822131139562495524888) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288686631) (lf 1062972117136277518) (lf 3288686631) (lf 3288686631)) (node (lf 64327672045589) (lf 765693304271880212) (lf 64327672045589) (lf 64327672045589)) (lf 3293461)) (node (node (lf 7674638247921714299016) (lf 13422362652) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098977826827436180) (lf 1098994318696153126) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 12617777208) (lf 1810587) (lf 1810587)) (lf 3391829)) (node (node (lf 88520954912905) (lf 112162266251316) (lf 88520954912905) (lf 88520954912905)) (node (lf 581699) (lf 1071972722945146948) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9002812842170206535722) (lf 16443613413) (lf 16443613413)) (lf 107212987154460))) (node (node (node (lf 9740205138888510980100) (lf 116559172321364) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959791659) (lf 950337595827666952) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 76972793724940) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986896951)) (node (node (lf 87420906365067) (lf 102264782405656) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879686289) (lf 116009483894820) (lf 11879686289) (lf 11879686289)) (node (lf 974937) (lf 801730904363253796) (lf 974937) (lf 974937)) (lf 3260709)) (node (node (lf 46731190509587) (lf 819742002056183838) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 1062972119015325738) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820701) (lf 1098992669026058320) (lf 6241820701) (lf 6241820701)) (lf 3162467)) (node (node (lf 12550627475) (lf 12214337590) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172896167502018) (lf 720657313366704136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 197919140266056) (lf 801737497674924080) (lf 197919140266056) (lf 197919140266056)) (lf 900827138461597726))))) (node (node (node (node (node (lf 90117) (lf 107212987940894) (lf 90117) (lf 90117)) (node (lf 1279072873654468620) (lf 918834387998048310) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 792721504474628104) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1062946276330897456) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907719) (lf 1597536) (lf 9731907719) (lf 9731907719)) (node (lf 102815948431499) (lf 116007603994632) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 103363489103884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023607)) (node (node (lf 113810124955787) (lf 83571339952152) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 116009886548010) (lf 32439284441139) (lf 32439284441139)) (node (lf 581655) (lf 936838893184614436) (lf 581655) (lf 581655)) (lf 3244331)) (node (node (lf 29139004465157) (lf 86869874835486) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558553) (lf 122608164405296) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 6567788577942053109796) (lf 794719) (lf 794719)) (lf 3309929))) (node (node (node (lf 1335443) (lf 107214598045750) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 116560715481146) (lf 88521357598865) (lf 88521357598865)) (node (lf 110514274869385) (lf 792708304966385672) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726093) (lf 882803390479368242) (lf 15906726093) (lf 15906726093))) (node (node (lf 2885804043) (lf 6641602564839673528336) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416805) (lf 116011094343692) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523155985) (lf 846770197963816974) (lf 44535523155985) (lf 44535523155985)) (lf 1720444884563640414)) (node (node (lf 44531361882121) (lf 86865713807388) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 130856850292846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023575) (lf 792727003643379754) (lf 2023575) (lf 2023575)) (lf 3178809)) (node (node (lf 7822230218758660702340) (lf 102266124582956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001394393259) (lf 116012436029496) (lf 138001394393259) (lf 138001394393259)) (node (lf 942147) (lf 9002803831672416895012) (lf 942147) (lf 942147)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 109964249595968) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 14227767360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893197963) (lf 9002947931467330224136) (lf 13893197963) (lf 13893197963)) (node (lf 1958065) (lf 129755124301932) (lf 1958065) (lf 1958065))) (node (node (lf 42333143965709) (lf 113259361976336) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 1004396184921784334) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399313) (lf 87970862792724) (lf 14027399313) (lf 14027399313)) (lf 3244301)) (node (node (lf 88520417976457) (lf 12214255644) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702859460787) (lf 1062965521542905892) (lf 134702859460787) (lf 134702859460787)) (node (lf 1007709) (lf 96767761514544) (lf 1007709) (lf 1007709)) (lf 3260741)) (node (node (lf 12282224791) (lf 100067638165556) (lf 12282224791) (lf 12282224791)) (node (lf 105015844192414) (lf 122608701390916) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 9003083054849314373668) (lf 1876069) (lf 1876069)) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 109964250038344) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 116562057658446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 6272631652368769122316) (lf 130306155323589) (lf 130306155323589)) (lf 13724904574675183108148)) (node (node (lf 918813498284261508) (lf 94568200896536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485327) (lf 950349691261059092) (lf 7449485327) (lf 7449485327)) (node (lf 134704738771093) (lf 846774596413046804) (lf 134704738771093) (lf 134704738771093)) (lf 3391773)) (node (node (lf 3422724115) (lf 13825064988) (lf 3422724115) (lf 3422724115)) (node (lf 11437512781245968695334) (lf 116011094589482) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1728715) (lf 129753110380600) (lf 1728715) (lf 1728715)) (lf 3359067)) (node (node (lf 972865490711134356) (lf 954862085505450036) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1613893) (lf 129757338239080) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1098971775351849002) (lf 15369543845) (lf 15369543845)) (lf 107214597963804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11544059948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081172555055126) (lf 116560447045686) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 15503794375) (lf 104464343171080) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 936852088397889584) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490004103) (lf 1597566) (lf 13490004103) (lf 13490004103)) (node (lf 1053944578930204834) (lf 1004410478170505224) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100949364644899552838074382) (lf 738678309348737038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007257)) (node (node (lf 927820697673220230) (lf 900803496814116888) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031301390908245950482) (lf 14966587448) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827033) (lf 1098968479770247204) (lf 1827033) (lf 1827033)) (lf 3244337)) (node (node (lf 83418980840614172431630340) (lf 113260301500446) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 1004417077924724784) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 7231889378995314442276) (lf 1827023) (lf 1827023)) (lf 3244397))) (node (node (node (lf 872488965) (lf 100066497658934) (lf 872488965) (lf 872488965)) (node (lf 10805772432) (lf 12483280954) (lf 10805772432) (lf 10805772432)) (node (lf 7969930299079227113608) (lf 9002812823478508863496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906480301) (lf 9002947954557074407474) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 7822239221555506102288) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511147) (lf 1004410478438940684) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750395977) (lf 103363622928398) (lf 53331750395977) (lf 53331750395977)) (lf 3227907)) (node (node (lf 10035389090457605750796) (lf 10603446300) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579237) (lf 950352990869733412) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385289) (lf 104465014456362) (lf 5973385289) (lf 5973385289)) (lf 3391803)) (node (node (lf 2080579607) (lf 7822338316140471222316) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610987) (lf 134154579509304) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990885) (lf 8781451909986754379812) (lf 1990885) (lf 1990885)) (lf 3408255))) (node (node (node (lf 13221601413) (lf 524323) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 1032256) (lf 11611185285) (lf 11611185285)) (node (lf 59928551710789) (lf 738678309214519308) (lf 59928551710789) (lf 59928551710789)) (node (lf 1712305) (lf 114361826607184) (lf 1712305) (lf 1712305))) (node (node (lf 81000834017446539126980612) (lf 9664708624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 122608164126734) (lf 130304812884109) (lf 130304812884109)) (node (lf 679955) (lf 87970863185940) (lf 679955) (lf 679955)) (lf 3408145)) (node (node (lf 114909770817677) (lf 112155286831132) (lf 114909770817677) (lf 114909770817677)) (node (lf 103915996881045) (lf 1004396186532397094) (lf 103915996881045) (lf 103915996881045)) (node (lf 614427) (lf 97867272749106) (lf 614427) (lf 614427)) (lf 3424585)) (node (node (lf 10330428896601853558792) (lf 900818886352961588) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926222979120) (lf 129756533604460) (lf 175926222979120) (lf 175926222979120)) (node (lf 7047258149) (lf 103365233934374) (lf 7047258149) (lf 7047258149)) (lf 810737553325326360))) (node (node (node (lf 13355835527) (lf 112161125810252) (lf 13355835527) (lf 13355835527)) (node (lf 11879620745) (lf 13825458254) (lf 11879620745) (lf 11879620745)) (node (lf 130306960629957) (lf 8781388846397831544844) (lf 130306960629957) (lf 130306960629957)) (lf 16443662517)) (node (node (lf 918828891648401540) (lf 98966247473176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449403407) (lf 116008409301012) (lf 7449403407) (lf 7449403407)) (node (lf 9003002018649834406084) (lf 1098959680723943444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440927)) (node (node (lf 10403094675) (lf 1032220) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 950367284923760682) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1663131) (lf 114361827065936) (lf 1663131) (lf 1663131)) (lf 3375457)) (node (node (lf 1269787) (lf 7822257256844736544822) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 1099009165123027054) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 103365502369834) (lf 16040911047) (lf 16040911047)) (lf 112161125400604)))) (node (node (node (node (lf 1335429) (lf 98966985769012) (lf 1335429) (lf 1335429)) (node (lf 88521357582479) (lf 12214845494) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503777927) (lf 1098966279136378888) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 1098981674983522352) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268844169) (lf 711647907975233552) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 1004380791624548364) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 103364831592462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523833451)) (node (node (lf 1187857) (lf 113259898847256) (lf 1187857) (lf 1187857)) (node (lf 133602945179827) (lf 116011631378500) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728711) (lf 91270202982438) (lf 1728711) (lf 1728711)) (lf 3227955)) (node (node (lf 117110136283283) (lf 10603986974) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414197357163462682) (lf 116011094655026) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1585320401457348688) (lf 9002776810074652622884) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 100066497904694) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 109957605818432) (lf 417827) (lf 417827)) (node (lf 972891882211803272) (lf 103363220668424) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8523735119) (lf 12752224312) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 837748703984304144) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 1071979316256817164) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 1062952875682791438) (lf 14027448525) (lf 14027448525)) (lf 3318163)) (node (node (lf 88520417992845) (lf 11543085084) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412517) (lf 1004400584444756004) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973286937) (lf 1062942981286101034) (lf 5973286937) (lf 5973286937)) (lf 3408193)) (node (node (lf 3691175943) (lf 11543511084) (lf 3691175943) (lf 3691175943)) (node (lf 9224218816401005428890) (lf 122608701374532) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990887) (lf 1098968476816965668) (lf 1990887) (lf 1990887)) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 10939777088) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 116561655005256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162573) (lf 801728703997820940) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 1071986466303623276) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743115) (lf 83569326391320) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 1004417075643023374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 738671706507608084) (lf 1728659) (lf 1728659)) (lf 3178773)) (node (node (lf 114910844690577) (lf 524316) (lf 114910844690577) (lf 114910844690577)) (node (lf 846776247694688404) (lf 116011228774438) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 97867273142322) (lf 1810643) (lf 1810643)) (lf 3391821)) (node (node (lf 10330573028832560971784) (lf 109963242962996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926222979120) (lf 134154580115572) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852564549) (lf 801734195918815274) (lf 7852564549) (lf 7852564549)) (lf 13087473688))) (node (node (node (lf 1122313) (lf 116561319559252) (lf 1122313) (lf 1122313)) (node (lf 11812520072) (lf 1032288) (lf 11812520072) (lf 11812520072)) (node (lf 8707854109071898132676) (lf 801717703244398604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1103514964915290292)) (node (node (lf 43432789811215) (lf 819738703521300504) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477585) (lf 1071972719723921428) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 747687708834709540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178789)) (node (node (lf 1220629) (lf 98966650126366) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 116009886089258) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 134153170583668) (lf 6510321741) (lf 6510321741)) (lf 3490145)) (node (node (lf 10671579283) (lf 918834384642506806) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 720654014831771656) (lf 117111478853765) (lf 117111478853765)) (node (lf 197919140266084) (lf 1098971775352242218) (lf 197919140266084) (lf 197919140266084)) (lf 1597468)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104918) (lf 900822188511789114) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120437257) (lf 7674593206973476683784) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1098976173398360114) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379382255801213173892) (lf 9663905808) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 1004393985764278284) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1071944681774759950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846250171)) (node (node (lf 26939175854089) (lf 954846692342661144) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 14966587496) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023647) (lf 91270203375654) (lf 2023647) (lf 2023647)) (lf 3359031)) (node (node (lf 117110136283269) (lf 7527082324569524437036) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001528627387) (lf 1062965522482430002) (lf 138001528627387) (lf 138001528627387)) (node (lf 942181) (lf 7231916400593078714404) (lf 942181) (lf 942181)) (lf 3309941))) (node (node (node (lf 4630683653) (lf 12483584058) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 112158642372672) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 7674728314962298044424) (lf 13893214411) (lf 13893214411)) (node (lf 131407344877774) (lf 1071964470836232248) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15944059559947) (lf 9664200720) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915728511141) (lf 1004392886386851854) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448465) (lf 747685509006147604) (lf 14027448465) (lf 14027448465)) (lf 3211529)) (node (node (lf 97316511015049) (lf 900819985864507420) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864341) (lf 116011228758052) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777865) (lf 103365905481776) (lf 1777865) (lf 1777865)) (lf 3547567)) (node (node (lf 12282175639) (lf 7379517383576880857140) (lf 12282175639) (lf 12282175639)) (node (lf 12685099188) (lf 129757338894444) (lf 12685099188) (lf 12685099188)) (node (lf 1925315) (lf 1098981674178215972) (lf 1925315) (lf 1925315)) (lf 878304191582781456))) (node (node (node (lf 2617319431) (lf 954873085252239432) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 116561923440716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871749) (lf 882793497290637324) (lf 130305886871749) (lf 130305886871749)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 711652310450946072) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288686607) (lf 1071972719321268238) (lf 3288686607) (lf 3288686607)) (node (lf 64327135043605) (lf 846770198366470164) (lf 64327135043605) (lf 64327135043605)) (lf 3375385)) (node (node (lf 7674638256168252850316) (lf 109959619084316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098981675319459988) (lf 950356289807319082) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827027) (lf 12751994936) (lf 1827027) (lf 1827027)) (lf 3424597)) (node (node (lf 119307280490633) (lf 918833288486420532) (lf 119307280490633) (lf 119307280490633)) (node (lf 614467) (lf 1071979320014913604) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 882798990016839722) (lf 15906676933) (lf 15906676933)) (lf 94568939094044))) (node (node (node (lf 9740205143286557491204) (lf 116561319805012) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3020251147) (lf 1004393985495842824) (lf 3020251147) (lf 3020251147)) (node (lf 8707854107422429315212) (lf 1098955282677432332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800679)) (node (node (lf 113809185431691) (lf 837753102030815256) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450157) (lf 90170691674148) (lf 1450157) (lf 1450157)) (node (lf 729111) (lf 90170691354660) (lf 729111) (lf 729111)) (lf 3309861)) (node (node (lf 15944596496389) (lf 102265185058846) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974220062870) (lf 1071972721200316458) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241755165) (lf 129753110380648) (lf 6241755165) (lf 6241755165)) (lf 3178857)) (node (node (lf 12550627467) (lf 100064014368822) (lf 12550627467) (lf 12550627467)) (node (lf 7822338331541218279556) (lf 7674512142180183867400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 197919140249672) (lf 9002812845468741419056) (lf 197919140249672) (lf 197919140249672)) (lf 918841536971112478))))) (node (node (node (node (node (lf 155653) (lf 810742501865848876) (lf 155653) (lf 155653)) (node (lf 1279072873654419468) (lf 113261912113206) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302198343) (lf 801728703729385480) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 1098975073886732336) (lf 7449960491) (lf 7449960491))) (node (node (lf 110510650499207) (lf 10939777120) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 116011094310920) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 1062952875548573708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880247)) (node (node (lf 113810124955783) (lf 7600959361861928157208) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225610002451) (lf 122606956314666) (lf 63225610002451) (lf 63225610002451)) (node (lf 974871) (lf 90170691747876) (lf 974871) (lf 974871)) (lf 3260715)) (node (node (lf 46731190509573) (lf 109961766567966) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953542169) (lf 122608298623024) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 6567806592340562624548) (lf 778319) (lf 778319)) (lf 3342697))) (node (node (node (lf 1597587) (lf 900827140072210486) (lf 1597587) (lf 1597587)) (node (lf 88521290481808) (lf 954865384040333370) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912455598217) (lf 846773496096096264) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 8781532982476628590642) (lf 15906726061) (lf 15906726061))) (node (node (lf 9597722763) (lf 94567664025616) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 122608164110348) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412361) (lf 7231889366900686536718) (lf 53331750412361) (lf 53331750412361)) (lf 14093884496544902529118)) (node (node (lf 44533509398541) (lf 900806791724777500) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061900174174208146) (lf 134154579869812) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002143725928598) (lf 801734202898137130) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3211577)) (node (node (lf 954862087049461892) (lf 11543248940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 14160822328) (lf 105015911276715) (lf 105015911276715)) (node (lf 106994141370981130044981282) (lf 801730897383931940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 116559171977280) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 116556688949312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772246155) (lf 846754804666581004) (lf 15772246155) (lf 15772246155)) (node (lf 16040730801) (lf 936856487249707076) (lf 16040730801) (lf 16040730801))) (node (node (lf 42334217707533) (lf 116557896908816) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 1004399483456716814) (lf 103915460010125) (lf 103915460010125)) (node (lf 941365585509941392) (lf 103364831641620) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293453)) (node (node (lf 97316510998665) (lf 100064014286876) (lf 97316510998665) (lf 97316510998665)) (node (lf 99517816152213) (lf 1071972720797663268) (lf 99517816152213) (lf 99517816152213)) (node (lf 761883) (lf 1062946279820984368) (lf 761883) (lf 761883)) (lf 3293509)) (node (node (lf 12282159239) (lf 819754096684089396) (lf 12282159239) (lf 12282159239)) (node (lf 12819316918) (lf 122609506697296) (lf 12819316918) (lf 12819316918)) (node (lf 7315726437) (lf 846770199574429734) (lf 7315726437) (lf 7315726437)) (lf 107212048416784))) (node (node (node (lf 11208302727) (lf 927853686511222860) (lf 11208302727) (lf 11208302727)) (node (lf 11879637157) (lf 954876379156611150) (lf 11879637157) (lf 11879637157)) (node (lf 114912724033677) (lf 6493992581253686394892) (lf 114912724033677) (lf 114912724033677)) (lf 13724904574675183108148)) (node (node (lf 7527046280383705464964) (lf 774702707247513624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2886000655) (lf 950350790772703252) (lf 2886000655) (lf 2886000655)) (node (lf 134705007206597) (lf 9002812830075578630164) (lf 134705007206597) (lf 134705007206597)) (lf 3440925)) (node (node (lf 3422773267) (lf 14227767324) (lf 3422773267) (lf 3422773267)) (node (lf 11437512781245968695318) (lf 122608164356138) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2056403) (lf 134151156957240) (lf 2056403) (lf 2056403)) (lf 3440987)) (node (node (lf 972861642219094152) (lf 12080382004) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 46734412161093) (lf 130856044576872) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 104466222497834) (lf 1892455) (lf 1892455)) (lf 10939269148)))) (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (node (lf 1288081172555055118) (lf 954863185017077814) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 13490512007) (lf 936836692550746120) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 103365905023024) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122371432581) (lf 6346364587667236257808) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053936882281627786) (lf 950373879711924232) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 747685508603494414) (lf 131405666967695) (lf 131405666967695)) (lf 16510779608)) (node (node (lf 927828394321764490) (lf 112160387203096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 92487031319405306755432466) (lf 14161510560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777863) (lf 765703206855852070) (lf 1777863) (lf 1777863)) (lf 3309873)) (node (node (lf 83418980840616371454885892) (lf 954849988864278558) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32439015923739) (lf 1062972119417978928) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826975) (lf 7674611236765148987428) (lf 1826975) (lf 1826975)) (lf 3342701))) (node (node (node (lf 1409359877) (lf 107214598307894) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 918844280247222336) (lf 303139) (lf 303139)) (node (lf 936859236700815496) (lf 936823494652919816) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1067481769849749676) (lf 1071954575231877170) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403045515) (lf 100065222246416) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 1004417075508805644) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 882808890587643918) (lf 53331750395921) (lf 53331750395921)) (lf 3252619)) (node (node (lf 10035389090457605750792) (lf 86869874556956) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638579221) (lf 1004396186398179364) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385241) (lf 882798996190953514) (lf 5973385241) (lf 5973385241)) (lf 3506491)) (node (node (lf 3691192343) (lf 112161729380396) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 14161526972) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 9002812838871671652388) (lf 1876163) (lf 1876163)) (lf 3441023))) (node (node (node (lf 11074183301) (lf 1335360) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 112163608428616) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 747685508469276684) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723101360) (lf 1062963873886077008) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 81000834017453136398098442) (lf 900803493189877784) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6936768500368374268044) (lf 116011228577806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1745107) (lf 1062937482922655764) (lf 1745107) (lf 1745107)) (lf 3457297)) (node (node (lf 114910844559501) (lf 113254932676636) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702859460773) (lf 116009617260582) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007643) (lf 103366039699506) (lf 1007643) (lf 1007643)) (lf 3244363)) (node (node (lf 10330573011789929414664) (lf 954862082686713908) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926222979120) (lf 129757338910828) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852630117) (lf 1062952877293404198) (lf 7852630117) (lf 7852630117)) (lf 89620398735384))) (node (node (node (lf 11208417415) (lf 112163273293900) (lf 11208417415) (lf 11208417415)) (node (lf 96768164659336) (lf 14227865684) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793800333) (lf 9002749775282748817420) (lf 121509793800333) (lf 121509793800333)) (lf 16443547861)) (node (node (lf 1171471) (lf 810731504266543128) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 116011094409236) (lf 1450033) (lf 1450033)) (node (lf 8117540287063797563540) (lf 936852086518841364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3473695)) (node (node (lf 12013707411) (lf 94568603549726) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1004410480452206634) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056347) (lf 12617777256) (lf 2056347) (lf 2056347)) (lf 3408225)) (node (node (lf 2080612379) (lf 102266795671606) (lf 2080612379) (lf 2080612379)) (node (lf 117111747322053) (lf 720652915320127496) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1062952877561839658) (lf 16040911015) (lf 16040911015)) (lf 116559171977244)))) (node (node (node (node (lf 1597573) (lf 107214463828020) (lf 1597573) (lf 1597573)) (node (lf 105014166282383) (lf 102261024358458) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486430125394151096454) (lf 846766899026231304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 104465416650800) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187435657) (lf 810727101253779472) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 116009215295500) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191291231262545068174) (lf 104464343220238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523833403)) (node (node (lf 9346855575561) (lf 927825094578389016) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816485367955) (lf 122608701145156) (lf 102816485367955) (lf 102816485367955)) (node (lf 2023635) (lf 103365234393126) (lf 2023635) (lf 2023635)) (lf 3277107)) (node (node (lf 99516071190661) (lf 86869875097630) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414197357163397146) (lf 116011228872754) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1585320401457315920) (lf 6567833613938326896676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178869))) (node (node (node (lf 2483134469) (lf 107214598553654) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 13422362688) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 1062952875280138248) (lf 1663051) (lf 1663051)) (node (lf 13503584176538450182222) (lf 129754989428792) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13624500363) (lf 918813493921579024) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059277) (lf 950340894765252622) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858316945) (lf 1071960074937548814) (lf 114912858316945) (lf 114912858316945)) (lf 3350935)) (node (node (lf 97316511015053) (lf 98960341893148) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412501) (lf 116009483042852) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 1098971778305130538) (lf 14564368585) (lf 14564368585)) (lf 3440961)) (node (node (lf 10268893331) (lf 94566456492076) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 116012436914256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 936852087592583204) (lf 1892547) (lf 1892547)) (lf 107212047613968))) (node (node (node (lf 1105927) (lf 13087260736) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 13422559304) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 87970325921804) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 1099009158747635816) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787531) (lf 10200776728) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 116008007041038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 846766899831537684) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 6493974569610265067656) (lf 8456241180) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098981675319574692) (lf 122608298541094) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 1062947379332612146) (lf 1810635) (lf 1810635)) (lf 3359055)) (node (node (lf 88520954929301) (lf 900818889976905780) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926222979120) (lf 1004417079266902084) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852564517) (lf 7231925411090868355114) (lf 7852564517) (lf 7852564517)) (lf 89620399243288))) (node (node (node (lf 40133852274697) (lf 14228414548) (lf 40133852274697) (lf 40133852274697)) (node (lf 11812503688) (lf 14966816851) (lf 11812503688) (lf 11812503688)) (node (lf 8117504253868195217548) (lf 801717706465624076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023543)) (node (node (lf 5301739535) (lf 837753097870065688) (lf 5301739535) (lf 5301739535)) (node (lf 35737416605713) (lf 1098994317488193556) (lf 35737416605713) (lf 35737416605713)) (node (lf 729171) (lf 765702107344224292) (lf 729171) (lf 729171)) (lf 3195173)) (node (node (lf 15944596496403) (lf 7822239229252087496734) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802505322663) (lf 122606955855914) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 1062957274937262148) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 10671579275) (lf 954863182198341686) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 846754804398145544) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059760200) (lf 801737494453698608) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 10939777052)))) (node (node (node (node (lf 1204363) (lf 98966986276916) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843104910) (lf 112162668904506) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259970569) (lf 765686707202113544) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1062952878098710578) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 711647910256951312) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 950352989259120652) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 6567779558648170446862) (lf 1712209) (lf 1712209)) (lf 138004951548090)) (node (node (lf 44531361898505) (lf 10201333784) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213598867) (lf 129756533358700) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826967) (lf 1062940782262845478) (lf 1826967) (lf 1826967)) (lf 3424567)) (node (node (lf 810731505810817156) (lf 7822230229749414133804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648939) (lf 1071972721737187378) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 7674638258362913259556) (lf 876647) (lf 876647)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 13087752250) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 113256140750912) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 936823496263729160) (lf 15772262603) (lf 15772262603)) (node (lf 1958125) (lf 114356189265976) (lf 1958125) (lf 1958125))) (node (node (lf 42333143932939) (lf 79173293441040) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390243469) (lf 950350790370050062) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432137) (lf 765699907515662356) (lf 14027432137) (lf 14027432137)) (lf 3293449)) (node (node (lf 114908697059465) (lf 927841584031383580) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 122608298524708) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564270233) (lf 104465417109552) (lf 14564270233) (lf 14564270233)) (lf 3178821)) (node (node (lf 10671546515) (lf 7527091336166825705524) (lf 10671546515) (lf 10671546515)) (node (lf 12685099180) (lf 130856045215854) (lf 12685099180) (lf 12685099180)) (node (lf 1925283) (lf 8781532974780047196196) (lf 1925283) (lf 1925283)) (lf 89619861864464))) (node (node (node (lf 4764803079) (lf 13423108168) (lf 4764803079) (lf 4764803079)) (node (lf 12282290311) (lf 13690994764) (lf 12282290311) (lf 12282290311)) (node (lf 112713566560397) (lf 87970326315020) (lf 112713566560397) (lf 112713566560397)) (lf 9224480056519836713138)) (node (node (lf 112711552868493) (lf 86871619387416) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485355) (lf 1071979316391034894) (lf 7449485355) (lf 7449485355)) (node (lf 102762974726248130400632900) (lf 792714902036152340) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3408153)) (node (node (lf 7674638256168252850312) (lf 954875276826345500) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499191) (lf 1004399485335765034) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 107762877497400) (lf 1827019) (lf 1827019)) (lf 3359063)) (node (node (lf 119307817394313) (lf 113261777895476) (lf 119307817394313) (lf 119307817394313)) (node (lf 1614019) (lf 122609505992784) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 936842186350592042) (lf 15906676901) (lf 15906676901)) (lf 98966985670684))) (node (node (node (lf 9740205143287027277830) (lf 786467) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3959775243) (lf 950352988990685192) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898083468) (lf 104466222252044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523800631)) (node (node (lf 87420906365063) (lf 954846689523925016) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686289) (lf 122606553661476) (lf 11879686289) (lf 11879686289)) (node (lf 974931) (lf 103365100175396) (lf 974931) (lf 974931)) (lf 3326245)) (node (node (lf 29139004497941) (lf 900806791725056030) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1071979318270083114) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 134151156957288) (lf 14832804045) (lf 14832804045)) (lf 3211625)) (node (node (lf 1279038238836817932) (lf 109963377180726) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 738678308946083848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 882802288551723056) (lf 1925227) (lf 1925227)) (lf 954870333990141982))))) (node (node (node (node (node (lf 90119) (lf 819749694678155308) (lf 90119) (lf 90119)) (node (lf 1302559) (lf 927841587252805686) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 87970057486344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 104466222546992) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778631) (lf 13087260768) (lf 10268778631) (lf 10268778631)) (node (lf 129205167022219) (lf 122608164077576) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929465358) (lf 1071960074803331084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577781943)) (node (node (lf 711647915559436422) (lf 7822320290746845429784) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92484965266054652776169490) (lf 122607358967856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038938879508502) (lf 1062939682751217700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3309867)) (node (node (lf 46732801187861) (lf 112160789856286) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405154423445291032) (lf 950367285326413872) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1040479) (lf 765702100364902436) (lf 1040479) (lf 1040479)) (lf 3178861))) (node (node (node (lf 7158066364012550996100) (lf 954863187500105782) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805821592) (lf 12483035194) (lf 10805821592) (lf 10805821592)) (node (lf 119310502109321) (lf 7674638242969750470664) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 936846586007912498) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 98965710602256) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 116011228561420) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523123217) (lf 846773496498749454) (lf 44535523123217) (lf 44535523123217)) (lf 3162371)) (node (node (lf 44533509398537) (lf 918821190502694940) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 950350791846445092) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 93469226237994) (lf 1777753) (lf 1777753)) (lf 3277113)) (node (node (lf 954862087250813060) (lf 7527172396562072010796) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138001528610995) (lf 129756532932664) (lf 138001528610995) (lf 138001528610995)) (node (lf 1892581) (lf 846774597486788644) (lf 1892581) (lf 1892581)) (lf 3359103))) (node (node (node (lf 10000375941) (lf 116561319460928) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 786496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 720657313635139596) (lf 1679437) (lf 1679437)) (node (lf 1941713) (lf 107764756840516) (lf 1941713) (lf 1941713))) (node (node (lf 42334217805837) (lf 9664462864) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 116008006647822) (lf 130304812884133) (lf 130304812884133)) (node (lf 696403) (lf 104464343269396) (lf 696403) (lf 696403)) (lf 3326221)) (node (node (lf 114908697043081) (lf 12482723868) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 1071979317867429924) (lf 134702322573477) (lf 134702322573477)) (node (lf 778267) (lf 1071953479075741744) (lf 778267) (lf 778267)) (lf 3342661)) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (node (lf 12819316894) (lf 14161526888) (lf 12819316894) (lf 12819316894)) (node (lf 7852597349) (lf 846773498109362214) (lf 7852597349) (lf 7852597349)) (lf 89620398440472))) (node (node (node (lf 10134610055) (lf 13691543628) (lf 10134610055) (lf 10134610055)) (node (lf 11208532105) (lf 13825212494) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301325) (lf 6567779557548658819084) (lf 121510062301325) (lf 121510062301325)) (lf 1675403389523623988)) (node (node (lf 918828891648401546) (lf 7379508360984463310872) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449436199) (lf 950352989795991572) (lf 7449436199) (lf 7449436199)) (node (lf 134705007206549) (lf 103364025581588) (lf 134705007206549) (lf 134705007206549)) (lf 3359007)) (node (node (lf 82814444134824463330082835) (lf 786460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104703966975552176150) (lf 116011228807210) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 12752224416) (lf 1728667) (lf 1728667)) (lf 3490139)) (node (node (lf 972865490711134344) (lf 98964503003188) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 97926681079912863791333380) (lf 1071986467847127148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 882808892466692138) (lf 7449944167) (lf 7449944167)) (lf 109962102112284)))) (node (node (node (node (lf 1138821) (lf 94568939765804) (lf 1138821) (lf 1138821)) (node (lf 1288081172555022350) (lf 12214599734) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 15503843527) (lf 87970057879560) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 1062952877964492848) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731907717) (lf 83572547584016) (lf 9731907717) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 1004417075240370184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 113813078204559) (lf 765699907113009166) (lf 113813078204559) (lf 113813078204559)) (lf 2056315)) (node (node (lf 927828394321764486) (lf 918817895323631640) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102816619602099) (lf 14966816928) (lf 102816619602099) (lf 102816619602099)) (node (lf 2023641) (lf 792724804620124198) (lf 2023641) (lf 2023641)) (lf 3162419)) (node (node (lf 99516071190675) (lf 116558836432926) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414162721943142426) (lf 1071979318672736304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12986944728738600517712) (lf 765702103586127908) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162479))) (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 927851479636181056) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 882808890184990728) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 9003074055346641010738) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 819734305474789392) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 122604942589964) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 936852086116188174) (lf 53331750363153) (lf 53331750363153)) (lf 3285391)) (node (node (lf 10035389090457605734408) (lf 810742494416699420) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864371) (lf 1004399484933111844) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288969) (lf 936842191719497770) (lf 6510288969) (lf 6510288969)) (lf 3350935)) (node (node (lf 3691175955) (lf 113261241024556) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029082) (lf 14966833340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 103365099323428) (lf 1876131) (lf 1876131)) (lf 3473791))) (node (node (node (lf 13221666949) (lf 548928) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 113263120072776) (lf 12148056197) (lf 12148056197)) (node (lf 59928820162629) (lf 765699906978791436) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 1071971073140834384) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017453136196747268) (lf 927825091356753944) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486564) (lf 122608298344462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728707) (lf 1098966279941685268) (lf 1728707) (lf 1728707)) (lf 3522833)) (node (node (lf 97317584773257) (lf 116553870213148) (lf 97317584773257) (lf 97317584773257)) (node (lf 134702859460757) (lf 116011094556710) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608356753915930) (lf 882803394237464626) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260747)) (node (node (lf 10330573028832560988180) (lf 12080119860) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 21475369016) (lf 130856045232238) (lf 21475369016) (lf 21475369016)) (node (lf 7315693637) (lf 846773498377797674) (lf 7315693637) (lf 7315693637)) (lf 900827138058944536))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (node (lf 11812520100) (lf 116556689047636) (lf 11812520100) (lf 11812520100)) (node (lf 130305886822541) (lf 846770197829599244) (lf 130305886822541) (lf 130305886822541)) (lf 16443547829)) (node (node (lf 43431850270727) (lf 7822239225953552613400) (lf 43431850270727) (lf 43431850270727)) (node (lf 4362477613) (lf 116011228626964) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406036) (lf 1098981673104474132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490079)) (node (node (lf 12013723795) (lf 7822230222052832739358) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 950373881993625642) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956932425629850) (lf 129754989854828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440993)) (node (node (lf 3959660571) (lf 837769594705231926) (lf 3959660571) (lf 3959660571)) (node (lf 125907840344261) (lf 846753704886501384) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 1071960076816597034) (lf 15503777959) (lf 15503777959)) (lf 116561319460892)))) (node (node (node (node (lf 1138823) (lf 98966986031156) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 12482773050) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 7674584199774221926408) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 1098975073887125552) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490069641) (lf 79169132396560) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 122606285062156) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 882793497424855054) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8255266875)) (node (node (lf 26939175854093) (lf 954846690329395224) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602810945683) (lf 122609506451536) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728663) (lf 882796797167697958) (lf 1728663) (lf 1728663)) (lf 3309875)) (node (node (lf 117108257235077) (lf 10604232734) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559987) (lf 950367285460631602) (lf 105016045559987) (lf 105016045559987)) (node (lf 843877) (lf 792723698129174564) (lf 843877) (lf 843877)) (lf 3195253))) (node (node (node (lf 4630618117) (lf 954865386523361338) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 109959619084352) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 1071960074534895624) (lf 5302231115) (lf 5302231115)) (node (lf 16040943823) (lf 134153036005432) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 927820693310537744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884139) (lf 122606285078542) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448521) (lf 1098981672701820942) (lf 14027448521) (lf 14027448521)) (lf 3424519)) (node (node (lf 114908697059469) (lf 927840484519739420) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 116011094540324) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777877) (lf 801737501433020464) (lf 1777877) (lf 1777877)) (lf 3506497)) (node (node (lf 10671562903) (lf 11543756844) (lf 10671562903) (lf 10671562903)) (node (lf 103916399665325) (lf 14161510504) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892515) (lf 103365099716644) (lf 1892515) (lf 1892515)) (lf 878288798419763216))) (node (node (node (lf 1006706695) (lf 918844288233209928) (lf 1006706695) (lf 1006706695)) (node (lf 3691307015) (lf 109959619280968) (lf 3691307015) (lf 3691307015)) (node (lf 100344237589254090412032012) (lf 103364831576076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515)) (node (node (lf 112711552835723) (lf 83571339657240) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 1062965520066510862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 9002749779680795328532) (lf 48933972254741) (lf 48933972254741)) (lf 3277077)) (node (node (lf 7674566190327676371080) (lf 918844280247222300) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1098981675319574676) (lf 1062965521677123622) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056413) (lf 1098976176351641650) (lf 2056413) (lf 2056413)) (lf 3457359)) (node (node (lf 84122774184073) (lf 7822338320538517733428) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 122608700686404) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 801734199140040746) (lf 6778560549) (lf 6778560549)) (lf 107212585287704))) (node (node (node (lf 9739988966106397196292) (lf 14228676692) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1004379691844468744) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 9002812825677532119052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523800691)) (node (node (lf 5301854223) (lf 7822257240352062128152) (lf 5301854223) (lf 5301854223)) (node (lf 1369129474381414416) (lf 90170691575844) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 729159) (lf 792723705108496420) (lf 729159) (lf 729159)) (lf 3227941)) (node (node (lf 46730922074131) (lf 100066161770526) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107989974220161174) (lf 1062965521945559082) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820749) (lf 114359947558992) (lf 6241820749) (lf 6241820749)) (lf 3539297)) (node (node (lf 12550660251) (lf 100062001102902) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 7674485120582419595272) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621353597059760200) (lf 7231925414389403238448) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 13087260700)))) (node (node (node (node (lf 1335435) (lf 107214464335924) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843072142) (lf 113262180548666) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874249) (lf 846770197561163784) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639370194860933164) (lf 1098981675117740082) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1006739467) (lf 86871082516496) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 1004396184787566604) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 846766899428884494) (lf 44535523156041) (lf 44535523156041)) (lf 1720444884832141406)) (node (node (lf 44533509398543) (lf 83571340214296) (lf 44533509398543) (lf 44533509398543)) (node (lf 6863008549520194945170) (lf 129757338665068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023623) (lf 1071947981517602854) (lf 2023623) (lf 2023623)) (lf 3506487)) (node (node (lf 954846693886673028) (lf 98967589650476) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001394393267) (lf 14161510456) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 792723701350400036) (lf 942183) (lf 942183)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 107214866989114) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 13825065024) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980235) (lf 8707800026287440527368) (lf 13758980235) (lf 13758980235)) (node (lf 16040960209) (lf 1071971067906097208) (lf 16040960209) (lf 16040960209))) (node (node (lf 15944059559941) (lf 109960827043856) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915728511117) (lf 1004393985898496014) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724066449) (lf 792721505279934484) (lf 114912724066449) (lf 114912724066449)) (lf 3326217)) (node (node (lf 97317584773263) (lf 954863182198259740) (lf 97317584773263) (lf 97317584773263)) (node (lf 103915996995749) (lf 950367284521107492) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777817) (lf 882802294725836848) (lf 1777817) (lf 1777817)) (lf 3195205)) (node (node (lf 12282159251) (lf 7822239241346715402292) (lf 12282159251) (lf 12282159251)) (node (lf 12685050028) (lf 130856850522222) (lf 12685050028) (lf 12685050028)) (node (lf 1990819) (lf 8781587017975575740452) (lf 1990819) (lf 1990819)) (lf 918841536031588368))) (node (node (node (lf 2617368583) (lf 13423370312) (lf 2617368583) (lf 2617368583)) (node (lf 15503646887) (lf 112158642536524) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 1062937482385784844) (lf 130305886871693) (lf 130305886871693)) (lf 2007157)) (node (node (lf 112711552835717) (lf 711652312464211992) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288653839) (lf 116009215361044) (lf 3288653839) (lf 3288653839)) (node (lf 102762089264516544363790356) (lf 846773496901402644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3424537)) (node (node (lf 7674638256168252833928) (lf 13690830876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772796967) (lf 950357389318963242) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 114359947362360) (lf 2056415) (lf 2056415)) (lf 3473751)) (node (node (lf 720660063086346376) (lf 954862083492184116) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630403) (lf 1062972121565462608) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 93465468141610) (lf 16443547845) (lf 16443547845)) (lf 98960543219740))) (node (node (node (lf 9740205143287027277828) (lf 1335392) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7181131819) (lf 1004396184519131144) (lf 7181131819) (lf 7181131819)) (node (lf 1695823) (lf 882808890453426188) (lf 1695823) (lf 1695823)) (lf 2023667)) (node (node (lf 113809185431687) (lf 83569326686232) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450129) (lf 116009618112550) (lf 1450129) (lf 1450129)) (node (lf 778263) (lf 104464611803172) (lf 778263) (lf 778263)) (lf 3162407)) (node (node (lf 46731190542357) (lf 918821190502973470) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 1098994318964588586) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832795852) (lf 1071986464424575084) (lf 14832795852) (lf 14832795852)) (lf 3228009)) (node (node (lf 10478164980977407000588) (lf 900819989488533558) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 747685508200841224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 936845484885475376) (lf 7449976939) (lf 7449976939)) (lf 10940039198))))))
set_option maxRecDepth 524288 in
private def p25347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ec0f4c46d08ba07a430b856f07420a2260dc79d0f1502ce14983a317f60dcc11a80b317e20124129834d067e310c6148c1b1d46111c2378c3b0ba6138c4de4ea387462fec024823504a60d346218c1b069a310c19f8c290c9e0dcc3168609188230f42e386631d463ad63cb87a30ef9306e26a84db187610061ee846f080126f61eb85d309b60faa059c29307462fec2198c27046a0a5c610860f0166310c1a68edd05190e8e11a804d0696094a059c2930866309c14b8c21046a183c0598373151a2a3c60d8253067e30a44de8c3b0c5a0e8c758c46b08b615ba1d1c60f046a0e8c1454c2d8d521c3c18549bd85260f5c4de4c1b8866309c14b8c2105260dcc11a800f00a2306c1478c3b18520e2c1eb85d309b608cc3278163061a1c3c35486d30e7a063406383ea937b18b42e984db088e138c1f547998f421c3a359c6b30f351e361ee84008e1301bc29246af8f221e62271c64f0e861abc3cc866286eb1e8c38443739d6a26f41c58329046a0dcc6168ed31852138c621833b06e9138e11a8eb086eb2fec026816d04a616ac1924373985a0dcc6148ed51d6a26f41c58329086608d41ba8c4306762fec0b68eda86eb3b541b98c291d6a26f41c58329086608d432b8ed906410dce616832f18860cb45fd8ed5184230e412683290866309c11a8a8d151e3a7416d82dd17ee310403485ed04c60dcc1ba84e30ce62a3454785b90c761a2c24885248d6b1ad43c64ee38f421bfa75ac23118423b541198c2904623ad46104ee18142115475382809dbb0a4c2198c27046a003c054825317e217741528c3e937b26f46148edd052630b4769c329046a0cb41978bfb1da6310a76ec9bd18520ca411a8edd184230b461e832d065e30c45fd8c43009a178412982c5058e2fc461f80a10b8a180414087010d521e1c3108edf888e11547468c3a9dbb30b41948235065a0cbc6188bfb18860ac4769c04d0bc2094a271c4e309d214942168e9b87be01ac24885eb082926f61948433046a26f45fd804d02da3b4c12985ab1cb63b6474d8c389da73b747698c308c1b182c306856e9dbb3b544de8bfb02da0ca421982351db70c7c76cce9d06da30e276bc1c506f526f64de8c211d6a3b561588c309d6b0ca411a8eb50b5216ac618839d064a00741474eb5865208d4129800f00223ad419285b9051d306e0248bf1001e10cc6138235054a30c461f839d18353b0611a85e10cae094c0088322937b26f41498c31058a0b1c5f88c3f0142180414087010d521dec3c38c3d0b8a1884223845518763b2c20b85f8937b30b419d8c3118860ca411a8ed4886708d47608c2d08662fec4de8329065a0cec6148c3118863b562f0825300223ae4769c397187126f613289bc9da31c0c1404ecf8c1e0a32766c163060d1c563578714937b30e44de8c430c9230c461f85e11d8208d41a68253001e01240288bf1187611dc22a899b053e30841cc82888e471c3c3d087229d4b08d419f8ea49d970f7402885e307f93b2626a84db18763b0e1ee80510bc60ffa60dc60f051d26f660d8ec1137a30a46188eaf867e0efa756c53709e11b663bd85f28d671acc36c4eab8f421c024decc2d06be08bc327843317f6058c185870f0d521dec61e85c70e2317a42f944338866192461f45bd8f461c42219cec308650026119835f001110ce2198bf1009a3b041328c1b0b7a30844de80e1029230324dec0a51d5516f676082350b7a10cc5f8847d81520a32219c61d009a3b0411a80b908fa308476182531d5e16ac2f185e104ca30ec23b8c3108aa3ab46168c1b18520d7c76489bc801310cc004830a9d931a0c1bc8ec78a221a32762c017051911f614f847d1d870d2c618447d817218740268ec1185a08d412985ab0bc617841328c3b18861154618847713360cbc614816d1cb60c9434183970d1a14441bd447788fa155423b4ec1857630c275fc43f08f13af629e84308d8b1da4362466789aa199a75dc6c30f3a1d0275cc65706493ade3c586f78f3a1bda759c5d10072091a757ceaf17f63acc6164eb5873a30c2759c32d067630c46148c43073a3ac62f08657064a00441294eaf809a094c2d585e1185a310c1978c3118523ab61ce816d06493aae1728bf69d5318541464ea78c421c043d087869d4b0e5c18f8321002216ac1294ea3869a30f462185c71d43179c2f9410f8f521b9a086c10d002e043a74fc5ed0c1218ea74ecc1b184e0b646104e7b8b1639ea5c4c0a9055a03825c3cb89170e1492553caa71552149274dc23b074a0c942dc828a9d33185c1464e9787663a5634d86990b813a4e73582211d2307d40134e8f8816103413144338bd2096a216c4330a1a10b2746c3dd09d2177c2004e8b8c2618442b74e898a7a0792743c53d03cd3a163b685fb8f4a1d622fcc5fb0b2e17e2741c1f5016d3a0637187a50ed9115e21b84569cff110c24d4e7d8332079227fc50509fe1a7a73dc409093139e621d84729cef18541484e758dce1ea436d4e738a7e079a738c69f1cdf1bbc3ba87b09cdb07bc1c941e981660a3c1d1856e83bf07a428881de81670e84059828e9cd706f40f982209cd316240f68e609ccf07dc10d4e6586fe0c0c1b24e638b0614a42b885909cc306c41054e5f8ae612b422b4e5d814e02ac2b745bd8b7a16a402682529cb705b41914e59845a090a72bc04701c5) (q (ReplayFast.packedGroup 6 0x3e3e27d84f91ce13e3634a8f489f171a5434fc5870d3d3e2606d802689bf131c26f4f878186080a775c17f1dd53e162b185249f071b8c3994f818eaa1b227b3c57b1ecd3b9e0c38ee69eff061c10046b180161da43584f7d8aea07b479fc5891e7d3aa611c8ea89ef706ac0e74ecf898e05cc2704e618b12398239dc52103c11b3e39d86ce8eab1ea43aa41d384723b3a0e5c1d309f6072a7bcc54d0a8608027bbc1cf1eeb3cdc39a4f73895215d42c184371ede1b2436687a90f261d543b8848509ee163a7b8c4fb09f20da2275c4cd09d53dbe06184a302553a762668e9c9e9714b47a54f6d836e1634111821903ce078c07c818f1eb139ee25b8e7a9ed705fc1004ed58b123b52277c4cd09dd3cb62c482f301e23cb41e84e718b0e39c277ac5871de9064e0cd8193004d3da62c681c303ee08827a1c1ef1e853d9e06181fe9ecb10ec2b74e719ce2082a7b1c53903c53d862ab8559075d399e2c68e669ebf3b441e84f5d812a3a1a7adc1ef0ee53d660468081004d3d5e3d2872a9eab131c1f284dc8e371ea438d475d8f521d742834f539e0e0f4a7a8c54d1df51ce639d87389e9f1ebc3abc7930ead3d3603a81d09e9705fc0e74f49860639b2277c19909dd3d1e268856e9e8b12ec24c4f4382fa08027a0c07503993bde29784af0b1d1e9e3d487a71df53b762ba8ef68ee71a5479e46e78e621cdc3d487750dce1dcc76e4f3d8b0e3cf279fcef703561ddc10586f18e761bc279ec76b0ee61ea43ba87290f4e1cdc1ca86a105ba0f4238ec79f0e393cee2ba85311dee073c79cc76f1e6f1e7c36f4f358d0219fc2e04eef8d2a3bbc7378efa9e671cc439b87a90eea1b9c3b9820b0a8a164276aced504153bce7798efa9da33b443d34f278b0e15d47934f119e221b9a782c047033a00740744ead899a3ab2377c6ef1e0a0f42708c2e91c213cc6266857d09dd3cbe26684ee89d70fb42754eef83623bba796c7371dbe0832795c4cd09d53ca63ba8772863f05b418f4f278a623c242c84f2583de0802791c6e30db93b160f681ab1d8a082a73ace75039d3c8620685249e3f0bcc1e84f1d87060f4a78dc2f307953c662c480f1041d19ae335866f0b813c5e0bf8ee7898e3b9a78ac53f03c53c4e1c083649dd3161c7744f118f521daa774c5910ed61ea437387a71dd13c3e29f8ee49e1b07d407c82189dd714b42638eea8e431cec3904f0b9cc63c261e78f078ee63c163ba87369e071dac780c7a90f4d3bfe34181c3061e0dda77ec76b1cc53bee2c3867d0d3d399e1e081c31ccd3be62c3859109f21a7a77bc5310b213bd634f8ef38f4e1ea439883ce9de310242184eef8b1207c4105475b8f3e1d6a742c4c70a5213847428e629ddb1e943d54eeb89c2073c3acc7590f4a1b72774c20b0a0a1a7a773c4e10eb61e7c37282009dcb06ec0f14edf8eea1bba76ec59109f6082a76dce8104011b8e3d286e29db339a476ac3cf0dce3b463d487309d9307b47348ec584023a9637387a90dc13a8e0db8e66848700f41214e9d8afa0fb42764e8d81523aa237fc0790dfe1e8435c44338d0210ca621c04701d1310605480e0987f1e643794375826a0382075c3750de9039e073800f01d530f62f686151d8a098a61dc60f05150dbe0db836f078530e611d816d06923ae2616c215078530a629d868c984f02bc1464c2187ae11541f54bfb8ade397422e80e897ef3aac37947458ed21d125f8c45f08e215ba547c40b086126660b688a3808e06723c3c40d004d1c3e1eb84db07d11c0611d85b10b72098c00c83268d5b08ec00b801d04c616cc19346a9813e045c06446058a6a149223ec04f09d20692219c5ef0a490dce0278e8c816710cc23e8ea31db230a46108c2718720d7416d8bf70c0a092c61e823101660dcc5478c3107160b1c1628c3f17e218042e280a105021c0438186a90d5a1e1c389862106123b343278bfb1dbe310a302c47d18421c3c3008605187e18f4620470f98621c3c616859f08fa308411880b306e610cc61382db1d4630e45fb835d1db230a44cc82f3151e3034451838b02660c245f8871301421ab4768470f985a167c2cb8c3d08fa30841188373067e0d2c1a68c2917f6310c0b18ea306ba0c2c38786a90ef61e5476485f8985b30e46188e9d187a11f4610823101660dcc2198c27046a3a9461482dd05b63a8c6208bf706ba30b44cc8a8f05e630341c588a30c7a04cc61f8bf10b8a3b8461d80510bc6094a616c47d184208c41b9834b069a2fec62181630c9e30b476a499981660dcc4cc4ed5987a171c1b9877b0f2a17dc764c663082e3b22752c36d1d491dfe3ce877e9d473a7423e8c210866309c11a8ea29da707ec0fc80269d470b7416d8c4117ee17b403482629d3b11f42198e9c8d831e8c36046a78d4e002a547cc0d151b08541e3447d886630e461883991daa08d4145860f0c2a19321d0c069051a16c413141e9845e0d7c18440b38866309c11a8293016616a42ee8c3f054a0a645f8847d184102ce61882930866309c1d18bfb016600a4019803b17e230ec1d08c3f053207a461043a188de3a8a0f4c235151a2a3c05481e901d102ce14983a317f610cc6138235016630fc152829917e2308402480a904a603a419f8c29069a310c0548235151a2a3c76984db07413b4e2238c3f0b9a02a41b98235151a2a3c27189bd0743) (ReplayFast.packedGroup 6 0x163a164c5dd0592094a83ac1010431073e0d681ce8cb7196c72d50738572074a390c7210f6541c620484b7086141be0d8906d8f260f3a835c09903763a1a834c17d0f2d414e0be9052a0cf1b8c10141a79e6e3d2a0d0c1a700220682832c17f0f2d418e29d8428a0c313040ac505f8e5e1b8282ec04901c11136226872ea0b702bc01343a1815e0e8282cc17f0af207b476d8edca0af3a0476e5055865a0e4a829c381039d4146731904f9fbe1daa826c4b3092d412e022878ca09303dc10450479e52398a822c5710b1d3d46087876b0ef13b7e7888e629cdf39bc35147ad8c3202d4146471f8e3e1c7476f87ad1ea13ba60f886951dd1410e2ee90418092094a81fc5d90c12170275dcebb07cd40f60798208a0771d1c37e50398bb60ff281bc1f50206086281ac1ed041540ce20a85249ffb3ff4104503181e20832817c5df07f140b660d8e810b2140ae7948590a053029407050278376079a812c4090925408e78687a0a0433ca42c9501f810e06e4802501d80960fea80dc52303c540662b58478a02f012c2ef83fea02b101474950138ae214a425583e51f75404607f80269f7f3efc270500f87fe176c23c500d80d2098a73cc4b31cf1402e04981e6a0130c6c32e50078a1a14840f250058a7e0792801c5e30f19400629181e68ee31d5c3b84fff836e079a7fec50309093fee2508e929ff301941374ff787da30827fac04b07f91b462c381ad0cfa1b443d886a49fb73f6c3d74f4f9e9e1a927f9c4bd1cf93fc605280e49fa312dc7e84fef8ad211ea7f6c0ed04413fae031809a9e431d5c376406780ce3c82767c65f1d9d3fa602380e09fcf10f42e04fe58eaa3c042418fe38a921a927f0c54d0d3d3f7e0878f011ea33d447304fdd8ea61df27edc757090d3f660fb82209faf010404d4fd587e610b2754c0af1d513f4e31986a29fa3102424a4fcf887e11d27e6c40509093f2e02283fa9f9310f42b741c5814a03a20dfc1c5037d3f1e3b5810f04113f1678185909f87025c29d84b89f83137c7dfc5fb0eda16427dec4891e9e1a827ddc4df0bf61db42c7474d8e9a1ec27dcc1bd004d3ec610f8fa5843207dc1e24f4580e6073279dc5df07f93cce21d849281d7396407582f69e2f10dc2424ef78a961212773c1bd02e13b862f682629daf3b2c1ad4ecd8272023c3c74ec584ba3b5a759c0510bc6094a749c43709053a1621d84949cfb0fb42164c3d8a7610bc28f868c98771a0c3464c21881210a23d4c041008a13b23d2c3f51e5506fe0df80268f4716147d847a18a723e923cfc5cf1dc11e762bc8ee68f2f160c79d47938b063cca2c4c5891d891e462bc8f168dcf160c37344e3865e138a3c7c58d1d251e262b88e848f0b162c7a247798b063bda121c5d704850e8611c83a08eeb08e461d47698b9e30823b3c23918791d961198ecc8ec708b475947618a7239f2106c589041916562c18594861708cc185430984660c22186c23306190c1e1198306850308c414043e787ae0f9a1f4c3d707d10fae1eb83ea848308b41204247845a091a242c5850909138626384e089bb131c26e45938b06164a104c5890411083e2c4820e8d43161c35046a58b0e1a92245c585091512262c284888907161424144878b0a121a122c22d048908fe116823e8e9b1dd43a646d18eea1b42005c79d00151d7e3d187968e7f1e8c39f46d58f461b5237ac7a30de91d4e3d187888d9b1e4c36640618f3e01823a4c7a50ea51cbe3d4874882cf1ea40b347298f521ca2355c72f0d551d4639787848e8f1cbc3a344078ed2101a35ec7690d791c9e3c887268daf1e4436b45a58f421692353c7a10d4d1d3e3d0878e8b4b1de42d2454f8eca153a3a6c7670a9d1d263b1854e8a0f1d7c28346d18ec2141a21cc74f08711ade3a684388d571d4421c44078e92101a0b3c6d102cd018635b806080171aac0054fb78bd2096e117825a84171624105458f8b06163a275c5350afa13aa760c1b704351a8e2c386a2863f08ec18f4ea38b1a3a8a4dec03b1379309e11c8c269d1b08e47464eb984763ae274cc3471d813a3e11b8e8e9cff08e474c4e778b1639fa60bc2391ced094e11a825287f30f741fc43ff87ba0ffa32ec4d10cb905c6269817084c708dc131428984720a22279c4cd09e513b626684ec89e3133427843fb87ba0fea1fec3dd07f912562c58494882b0f7c20a429184720a42145c23905150a3e11c828e851b08e414644978b16125a249c58b092512662c584988937162c24d40b38166305a192c23b06490c9e11d8326864708ec191432184760c8272dc23b1cb53ed60dd8e72843f163410f42198b1a086210dc58d043508762c6821c9ed30f047b44e6b8b1a39aa110c58d04413ece20585249f6308242a584848973102425c84309f5f00640d14fad887611e27d5c58b081214927d4c65f0d193e9e19d833d1b5d3e960f181e703223d62786c58d1e193e8e1e081c306ed306e0f682008e83306c3a04fa186ae0c041c94f9f8376079276ec5831db93e7607c80fd004d16462c185909f3716240d5820a9f3315e40bf8f249f2f3b441e64f3d8a523cf23a5c79f0e953e5679c81ca83a30f2c7ba81d08dbf1b7c3cf8735079d3e4e2988f3d83de15d42c186951e7a1642389c79d0e253e3634a8efa9ddb19f47c6872b9f163bb43954f918aea1a540f78ee99dd2))) (q (ReplayFast.packedGroup 6 0xd4194829322021bec3628a91076e04ec55f858b0a32146c28e850b15022efc594844708a611545c58b87084a13140a88b06979b146c285800f07fa2f262ef868c9653163459480ca977f027404f8b5115892afe1558a7f16d22c1209dc61d047a02e42c6827705a20f1c544813b159e0b941348b548277162c2c6813b02192a461618abf171a2a4458f8b698b1a053c1144abf85720b0c55f80a106520a4c88086fb0d8a00d428c851b0a3a163428582c115022da40658447160e089c114808d012a05445c5845120722e1a5b4c58d1653044c1148b06957f2afc15b82c116b92afe5c682ab16f10b0e1db8a87156216341614ab18b1a0adc1e38b68950f0ae454380b9047a0bb413b82d105ba162c5e882d91d3e2d52543c3b714f50b0e1e38bcc85730ae41db85190a3614742c6850b150e0b0c15c83b7057e2a9e5c28a7b8b1a0f1a161c2b9076e29ec161858d078e162c2c68b6905b60b64567911516a92a1e1e38aa694f70ad4161c58d078e2aa215ccb2904920a4c194858b05860bb45588a7b005e08fc37e8751150e0ae416b8ab30c1e2abc2e5863b0c7e17945618aac85730b0c5588a7b1652092454382b9157d2c0602d825a857318542c5863b0bca02a460b910706520a4c017823f0dfa1d4415c4ac3883e17d215cc2b90a3614742c68ac307920e941bc4ac3979a44745e44abf95622efa543c2ed059e0b342c5858d157e0294088810d00d204cc58082d9160929ee55882c305da09242c5858d150e0b3c1668abf014a2a6c0888a7f00d20b6453d4abf8b162df474f90a115860b6455f50a185b644125becb7d05b62b7254dc58b0b1a445a543cab105862a1c15c8ab314ee162c2c68e9f15360b7c54980af21412a1e55882c305da092416b80a9150d44762e885f296a3162c2c690a0950f162c2c68bbf150e441c5a882df15964286031811095630b0c55890a105c20b8c565858b0b1a043409990ff160142861618b4b156109062e585e72142090288dc5e70be92d2e2c5858d05ba0b841718b4b1586445603480a502212ac616182ed04920b3417082e3153643fc54942c39652092414983290a32146c28e858d0a162e0c16186f30dfa3b8c35a9115055e0ab45588aa70ba2446c54d9107156617fc1e4836d06a60d54558855d0aa2192c3108aad08f2113c1b98aaaa2370ab42c6911b1526017c5578fb706ba0f2288dc58b0b1a446617e810ca22b2e0c2c5858d22122aa45b4864317a20ba488a8acea213163488483c8a22f04c408642c3852609042e585d117c60b0c5575115826a0432884d109078d2ca61248b2915322cb42c68afd045205240998b2f05b62aea5a3c14304e92ca61248a99055a2cbc59490ff1576441c1718b46a20f162c8834b29855a162c2c68b29157604340998afc96532ca416f8b2ea20f18548835113815e305a888c1ed0aea07fa887c1e5044d44262b0855f221144362c68228a21719c487250458a524112884c30f0765441e2f6863aa1e7113c879510585be2d2a881c0630211440601a823ea1ff162c2c690fd815e01a408850fb83621c7c1b54363866e36ea1b0c3630a0a0d82037c06f00d2125275bc5d121ee3adc31050f98bce172c85090f7806a396287ac4251d95165e2cb859d0c4143ce016841b137a43c603c90ef8e8e1afa876c6330d4143ae20284a5090943a632b8322a17700fc09890ba892718e42078492a1cf15f421d84b30c4e0fd423950e58a7e30ea871c52f094a163a870c16b015a009a86fc52f0b29437625d82fd0c993f962978405094a18cc2ca8fe50ed53c4627b85030b1e3c4410547af8f5e1ec43ab8f29090613dc2c741e18a7202340cb81e0a1b715d47848590a1b331c46cc82a71c1d07a632781e8a1af0acc02480e8a1ab050c0a88474803f004c00f80e0a1a70d6c0b68326a197434c8658c6f053a31a2865c29f2195434e6428db9053637b2868c29f1c99433e007801d033d43363678776825f030c09750cb854e3622864ce810405386e30a828a9b5b0a746664ce5a0ae3d0a670c01d034933466708ce51b5a0cec6684ce586720cdc6724ce19c36338419e8da4a01b011c0d242058bda40320fec1fd0a8a0812863c487218b15042c750c382e63a72860c5730b1d42fe08290bd8206009a85dc0a501c542e63c185f4a09f013402884ec86cf413c2c84233845e08cc1b350b78a6a41c2737ce6f1cd142d62618430a167130c76550b18866098a735ce6b038208843c7856b215f104424a41c18a42070424a90ad8886009a74ec5351d3942ae601841d1a7d347e16f8d1ea153011c02584ec9f3b425c7ce8e91a12e087c10e81c11d21429e0478083004d0b2602482c8a14b029408550a3812e0572850c5f5213f1d4437e509d83ee087276fc5110a4210ba730cedf1cc1426e20880ff0929426604b9084a12f07cc0de821a9f7f15c47df5095a0760f9a773c1f31dcd424e2fa807921231af43c1508f835a41a2846c1f30add422e0d68796a11300fc0715087894210dc2434fb983823ee273ac17f0a5a07b473a4eeb8af206b47754e75836239d473046c38dee1b0a842c4c3085941fe83f9087210a373a843c295054231ba842c29b18e141fe6cc907f1b11420e14a82a31bd9420614e8e0ea0ff0a5c6344faf801a3eba83ec04d20f7178412950798a86164283bc6a31e06) (q (ReplayFast.packedGroup 6 0x219643284a510ad2c6e1ee83df012a14f42154b1787ba0f7c8314b158ae243248224b118a6e13b2583c53f099e0f7c34181bb0a492c160c0817d0fdd2b860c385791d912b76436886307ca21ea56cc3b704920d52221c0fb08861252569c4b718410e4627483fe871f0e442a6838e8f2314b43c84acf9dba2b2e7818f8c958b026413a4a918de21ecc7e94a898a86153479f444d889a2d745c782e9158929ee5c18a9116c9100602585db080114762318eca8a3726dc31989ae829f2f14552413b8a362c3c0a7851d0b76146c53d813b0ac2157c544828d07652a2628d8bcd175d053e28d8baf029e02a4884451d9512146c5d78a7b1596053c28e858d0a1644340a18133159e009c023910e959f146428e858d00e209741e44a8994f6158428e858d062a2a240b84acb8ac2157c55fc23b04720eca54dc0a920e529d633e90fa934f2d9414e8bba8a37053c194851b0a161a341a6834f134e29d454d86490c862bf458f8b1b15c22c8c2e880390bce2efa54dc14f14f6142c28d868d069e269c53a834d04ea2a6c588839915772c1c55b82db16090c1e1838b06955330fc1864a8b883e10645454a9f9da21a8a54bc5dd0c5929ee2c683c714f52a4614a8b3895032eec5c182a3167129ee60b8bae946319ac34649a78a3a16342858abf03c509b67a98e62829f269c0a78a7b152e09b45628acb05422aec1a68b1684db2a5c53d826d029e28c45d7851b0a162e141508e9f167928c609d85610abe16345488a81165228c45f04a818a3a16342858a80952f29ec136814f134e04ec28e858d0a162a4c5528aa915222a061a58227150208a253dca7b04da16345aa822894f709b44d38b2c84db053c09d8a97162a2c1c5a58b0e829f269c0a78ab7152e2c4458783290b16146c28e858d0a160f241e3830f06f209741c58399046e097c0888b0500420274346866b069a17f457e828117ee44020a7c58b0b1a09b454f826d134e2b3c549814f157619243258ad90c862b4c2298b5115b909b65d989a717862b2c5948be1175e15842af858d04da28c61a28a7b076643fc51883c884db09b48844b2da21a04fc5654a9f827e043254cc64f06192a4654c8a91153e2cbc14b8b3316592a7e150829b16662d7254ccaa115320a545528b33153d412e1e483ae96d32a94548cb3905422e0a0a7cb69221a053c5f0834514f609945484b698a3a1634285834b16d13a7e1a6868c982f04ec1de4bdd8c5e19325d9c51b0a161a341a68bb2934f269c5ee910d0b1a2e4428d850b17c20d443464be18a3a1634285910e97bb269c5e18bb3a21a16345d94bd1812609d25e6c58d14f60c3c1e44b69844e2da40f24bc596720a9c5dd4bc385fe44325dfc5f3213e09125d9c2751723024c1134b8b8d7a01da5bec0790d7a1bea5aac14f0a3a1634285910f069e2c5a4d3ca9716aa269c58acb1116fa2c3a4d3cb1516aa03b409d855d0aa2192c3248b17134e055c23c866f0ce2412a5aac0ed162a056c583813b161e2c441de83990c820c1e1838b04962f146c285868c962b2a5c5878b55160e2e2c58a81190c962c5a5c5ca97161e2d545838b1116fb04ec1de83990c922c1414f8b1e96ab04ec08b8b1516970a5c5828b1116670e641de4b15827622924d3cb15152e157428c85510a1619243258b1b08522c7c23d8b17083211544d34b298272443255fc22902860792518c51b0a3a0dec1bc8a3122112ac65258633147d29d62c68226889b2d2c5be430785ba2c8a15cc05700f109b6057826c855f045402b807684db162c2c690ff04da04e4881413b860e04ec15c80b904920abc166844d146316341d283c6855f04ec157910905fa28c2157c2af05fa4432157c2af04920ae41498afd14ea190c5914a75963e17fc55f4a31a21a2c42328c7af0d4116062978a30860f0c1c558844d82762eba183cb29089a146c28e830706ed11361ae82b904920a4c194858d1666440437c8727044e071c1c38b90860f16341e3838b027644241ae8b2904920ae414983290b02146c28e835306aa0de40b990ff221a044c59c8a75159600d4880809f0de61bec3cc86c506120c1c06580c90ca20594223857b04020dcc370844d17652d462ff8eb6965304ec5874abf8c963adc2298b16956316341e44aa78aea14bc1b34a918ac2157c28d851d0b1a0ebc1bc83c89513063c1134a8781ee0832540c13903c904ee124813a85870f1c1bb413b82760edc2c683c7167904ee15c80b905260ca411e803522021bec35e813b15022a1c17d82d10c3a0b0c5448ac4950f162c2c6911915020ae411e83b701720b445538a8715612a061db82ab15022a9a544c58d00ae045403b81c7044e2c1a540c3b70b1a0f1c5408bd1182e441c0578b5505be2b3a540c2e305c22b3c87f8b5482770ae41db8a810276027404f858d078e2d445674a818b1a0f1c544413b857202e411e8a910c3a00d4194829322021bec36283b702762afc1688a810b1a2ca405783c71716111c2298455178a2f0c21283b70b1a0f1c5e68bc2971716340658113022e08a455b4b298652440437d86c5006a162c2c68b290196044c08b822922062ada594c44708a611545948bd5008a2f745c5841707fa16a41484b8ba1f2305c5f04b2988aa111c5948417084a2f5c87c8c1717b52ca62c5858d098a04f41e38c17159e0b8c5e84a818572) (ReplayFast.packedGroup 6 0x7c434a8f8f0b2913fe780810f09fd3bde107820d09f645a23d2c6ed218e1d5c27b848881e712a477b876b01e507e633685370f4905c60fc81709d0b14a48b9470189863a1230cc685201102d630c80b48d5b0db41d286ad0e020a420e0c1bd03811e7e118879ea3270d1c8c1c6570ce541ce078876a9e4307c4780810f0d2a2c7a78cc63323253c0e0d8918281e3043c0788f1881e703cc25491990b2a15142a084f7041a3c848394107815e041a078c0f11e0546767ef9188979301145e483fe89ff0834107854d09fd466e25790dea33312a42c98ef70ed5465e2058428a32b0e141c089f88f4712a4079852f0ef210143b590c50eaa1e8a8c9c76b10cb043c78086a10d46153443251918bc219ca8c7c7310e6e1e4c7808f2920f213fa8c6c37f1de53c66780810f09fe3c628c5c2a518d146263b58592a30f0e5c1bd51858bb219ca1fad07b07ea094a895ce950d021a32837c3e107ba11ea191c4d309a20c8a738d12b0cc12a26298838320dd12163b8848486cf14c40d5867d06ce2a242a28e70a30719f473851818a6e3cc2810d0210f613bde3aa810f01e6083c10685031ded45fe7838594a2d7043c8b550118092404224cc4bb093145f61248352920b133474e856f087624128bdc0270122401a8bcc2ef07a1286e0b9910d143545de0dd82c282e30c640b84f5384763d4a8bac43b092d45ce2b884dca2e301cc0f24f338966439c1ef8f32a09b10ec82650e7899a162c21d84b30926439a7b2c58b1ec90fde1fb84eca187430c52c4e798b1610ec25984931cf2189c3118f46a2df17d41f3916d8e7e1df28b5c1f12061441e21d84b120494316376810f0eae1dac862848494cb294474e8a64a1cf439c8834f478b823a547a351698a8a163a7fec43701e63ff2863c6ed021e1d5c3b590c6a2cf103c3c251658a92120a8acd1590f551ebe2b987aea2c73a0426550018a1e40028b0c17f09c1457e00980230339457672e80e8a23f025c17c911e89e73cbc27985351d95456e21d909aa2b33d5c1ca478d8bb61e328abc29d1a51455601785d10489454e77a9147a28e0f3a8a8c04d0349453e1e48d6682ab2cf40aa4391809e0e428a6c6e707a1452e2f183fe9e7713b479d8f2e9ff7101486f876b0eaa3fea8a4d02b0e6d0c560c7831480a714f40cb80528deb1bd4122437d847608dc1be51478e661b8c7bc4bf785fe2fda88fc4bf223d451631582fd05ad03fe07f8b3ca287176c2ec8f2a9d0b147c2879102896b12d4742514181260bfc0af513f897e0fb423a513d80c6009a89dc4c102bd44e61e891379f06080a89ac9471dde250a899ce6312c944c60178244a25f25944ac83e512bd104e50c841314390c560fc8314a01f403c23a512d812206540ef512b8b4a1e52894c57b018e080a040c081167a056a893c4c108ed04b6179812c87eb0fd427951258982056a891c2ef1a75166e186859b048d42a617a83d08f53030410143f3812e057a083c069020d014e1f987a92152413c02946ef8dde082a80ac0ed0172056a7ebc49f20293ebe7d78fd6a2430fb429a8787010a10aa88fc0dd02bd4476052815ea23303dc5a54f2d83da3cb278bc4a11e2d445e04c9070a22b1a1c7d9501185664042887c5db07f144360dd910981323a22882c2492209115e2518456a20f3a542b7510585f60b5a3c3c3df0f0d104e1f28a2280e301c40134411882617c20dfc755091501c60df825d010603fc2088070a207025c21850ff9b5e38641988ce68937098c20785ed093543ee2f68272a1f3003407250eb8936190424a50d7814a43221d9c2b30765434e0dd837aa193018c08350b9884a09d4856c05120050fee1fd8ecb008a09d2851d0d306a942860528106a13f05b4192406d80da10ca05ac0b50521420611a8239059941f632a869ca0e703cc2424d639ac633340e48c10864f0db41934fbb84de3eec13a5063855a4042829c5df00961e32285c50b0add1ebe21b84a10c661ebc351440d881a10c2816c4a12181406e2ee8252a02302a407240fb81f64042805c4bb092d18162c584090c090f661ec90b89ff33fe413a45bf8d0a16fc80546258c4a17027fccff90135402e2048fab088606fa7ddc06504c53e1e7808f8a9ea708d41a94f3f84f20e52781c54d04193b7e006800f020d3ade790848499d73b542a68ef499af0c941be4c3f851e16a41294c1b87be133c2924b3d81a603640134315862a05c60da81708fdf143c80d47ed847608dc1bc47e38a2a134419283788fc306ec59e81e68e77143439d407f8fda1fbc013407d8fc61f84013400180fa000403f4c178376402a5fbc4c321452f862b58218979b0a9c75b4bc58aea0d9a5e1c57b1f0d1ade0d6905283d30cbc0f4436386760d8a355c2952101132e2ba8c1a82cf132c0b343db87b61ada21cc3db0d55101e1ed843887b30f6420343918bbe0e425dfc0a921ad2eee0578288848708b41214769806e1da25d9c5290ae23eea5d7c35120f92d460c38b508933126424b8411215918162668604890712942028482971f1484288864108612e1604c876096bb07dc10c4b55844606dc0f38f0d1eb12d462b8852920592d2e21b90ea967b143c1bc4b2f898211d258dc4bf16352cb60eb852496533344675832b19ad2c8e76f8e86963f1a7c432c50504150ea61d4856e90b3219425084ab10b1)))) (q (q (ReplayFast.packedGroup 6 0xe414984b1082e107420f91571a5e11948dd44b180e601ec00088e700aa015c0898c8f20524294073804b096210b2608d1571a011d7e67d829d1a4d1b5e1498baf0bc241ec820802900a2010c3af8d451822099462f8d33199a35d436b8d7b1ac6347411880a107ae17a402d807b0d723b8c3538b0102c60d7474c8d5498bf0a7c65e8d2d1a62349c686841d2332072402d87470d7e01ea3afcc47243e317c62d8bed04ca173c62e8c4d18aa10742f4805b03921d7a914c6bf0ea217d214dc29b18ad360669a829d1b01455e6ba829d1a5936b66d68cbc9d5b34c414e8d7a9a8f455c6b74c1198220a7c60049d78b7219ca3afc5f7212201ea2e1c2930746170c2ee802b04ca1d0c14f8d7b1aea1b5c68e85e900b617dc3be87830e7e1af41f380c500f11d0e6998d311a5a34348cc841d0bd2479236bcd7b083a35d214dcd6f053e34a20c6d227244a0a4c6918c51053634ec67b85dd074632fc019862d0c12351c9148d49031a3b2c0289003082e406c26a8d4306520cfc2e385e71a6e17d4327877d0ebe198a0c6c2931a760a6c67b85dd074632fc019862d2452352469f84db1d5a231406080c5137a1d0c36b818d13ae0cec69c418d86520cfc0c681631a6d3ab614d8cf71a760a4c2ee83a31d5948a62dc834d244619cc028804309aa34fc6018d430b9210741f4916da2da17e2913c29301cd48961498d4501ce487a911c34d20f5488613381de9a8b3514152829f1a45351669982971a89487e6288c5f0532313a90ec0931ce545360f685752299486e2eb83e9207740ec1215219845608a40db8fd89ceb0e0c73a45898af21622822cfb90a49122620284a709113ef63198fbc9fc71a543504fe19fc24112245c5490915120e33e90e30c661dac3aa8f011fc6120a90bc17f09bd48561c28f26a2c30c0412483589eeb15e48b043d587da10a20e5c17d070a3dd40fe86e50dc63cdc39981cb024e0f527bac12502460f547ba81caa4271534101521182e6483e338918088af15ec0618456a0bf161c2bc84c703de3e6434a905ea41b13ec2c8520b821e40d277cc6e10dc63c043b68ef8843707dc0db82230435453e1db914ea41306dc1118b5ca40f18cc07a8324a40b14fc7b652038a7e02340ca81e4a40302440f251ff8ce213ba8fec6951f1647ee3d58f57071d47e604981e4a3ef04841ea51f5878a359a89fc53b1f5519462b984a10ca144868fa856b0ab212fc74e913f00a605ac8d280d52242064a8fac56b0ab212fc1f880db08e947ce3718f24a3e314ec21851738b9245ca6e5cdeb1b960b9465851ef8afa0fb42394723865e1c8a8f6c0991d0d44c60da818f1e29420e83f82cd13493e567ca85909f4f3c2476e40e3814e038a717c32b1c5d3bfe0db82189c6f02c40854e198baa44c26ccc3c11dfd36260a4813504311aae6c490830d56373a6c4cd991b720a646c441f583ea0862673ce3719cd36be6d7832f0672369a6d7cdaf0666386271bcfa71c6d47ae31b9024a3d30dfc76c4f7f8af23dfa391c3870e46470a8f3c02d0b8e107426d83e923cb45b42fb51e38ba20a9c87b4fdb8c6603d47ed86a4a3c31a0c1bb4edb82e63b6a8efcf0f1f6a01040d251dd8b4e0f36339868c871f07bc79f4361871e0f341b046518c6610dc32851db86fe0f3a8ecc53f0d19475e29791d5a2920f42815c4f92055122e280848a879b0b641e651d39f9217028e8c67d22a5473e34a8ef2a31f092413b82d09fc30c943b54f218e62463c3738f0109f23f82779c3831de516562ca8f210ed545fe1c2853122fe0f3a383c6b10e0d473628b850903c9189e31385c0a397035c06f8026955316642d08aa9048d4726227841b07cd1c4e0a680e68b371c0c37b87130b35471e30082809f4b18ac23b4d1f9f4a0f2264dce1f1a8e347c64d4e1f9c3e0b8c1758d0e9c3f32441708c8c99330bac64c4dbb9c3e33546dd83351b4d387e70f8ce3066633ba70fc33d0662387a8e2c1630315470e327830aa383172c12251bf86be46ba0e7c383039d3d362998f4c885714f43c38027011210aa8d4c101097646a28dec06321493ff60f982189e231d5408781ed1ff93ade07b820d1e223ada029c0950a7a15f41f68e9d097e014c21581910f0e03547e746b382c6136c327866583161acc332405d80ba01ea8ddc5df1fe946e61a48e5aa36f006400e810aa36b11545e6495d8ae215cc2ba895c9f8f07b47e38592a36715ec52e51118aea44448d8c6e30eda164a866cf6f219a04aa8d7cee30f322c042cf830aa35b172420e800121de0f9a870c1e703c6018c02090e0a357134c26681a4a35306dc786821902ba07cc7ac51a180ae00ac08a8078958717142f48ac2a317003c08550d9a1b2462a277c53909dd30fe70f8dbb065638da192c7551e024682147c33f05620e741478325003a30fa669ccd3066a36ca86cd1a921b20a8464251a9854e0a8c638518b9b72462c86c51a7886640ca7c0c67d06d130862588c209edf15cc2568592894710dc25180f5090e3e047b751a582d606728d1c4cd09a219ca8d0c489090e14047f1519f8a4208627a7c20f041a140c282854b0a9a3d3c245428f8022003c1ce82b1051e16e419251998056171422a9173883a0f9a1b6c36d04093db67b681f316a945a63078c26a18f15d42c8458982fe1622804c8211f1f06ec34187ec8b2b) (q (ReplayFast.packedGroup 6 0x17dc65f877d069634aa02cc2b902ce173c004829f052601641328c4d191a17dc02480a5026a1df4072873f182101661b782b902ce121c2e78009053e180414c82311896322c679813500d21d7c852916f08fe312c64580a515ee2bec2e783d70526111c2278c431a0617d465c848d0ef61df43c181c91a121d3c2d2873f0d7a000402e863507d201ec095867709ae01643ae86c88573173c004829f06de0a4c17285c30efa1e0c39f86bd07ce111c15c848700ae01e408984c904ca039c62544c981ce313215cc00905320dbc67b8d0f031a099c08982b91805121e2258bff04ca2ff2225c26904d633ca13dc29319ee314464880430ccd059e2e78009053e180414c823106de0a4c13d82e505ce059c1ec85f50efa1cfc1f38447089e112c0c68c51028e3502225c26b1896322c01f81451fe10f661498bfd18062fb45f9830580920dd20b3c5cf07ae016c2e1877b0efa1e0c77185a50d4e1cfc35e8b01099247248b983e900f601e40d683050cf2112c296817702561b24366875502ce121c2a383d90a0d170e2e785f68963173c004829906de18741498cfd053634ec024826b04ca30246b68d15006210742f482e51926029409a80e5088e47948b943f58b9e198475a85f8801334a40048d2d0b9e0fd420b836f19ea187414984b10b861b5c13582651a6a34c46008d0d0bd21d0c2fb91e7189e1df465e80491a55170e1b78cf5001234b42e783f5082e12c430e82931a8a487c02492231a6a34c42fc877d0e7e170c65e86651802025c04c922509d606822e1c03b0e1d12c6357834b007632f2004c3f5082e0dbc67a82930bc6014412983291a4e12c460082671a6234342e285e90bea34a43bd9223067e3b8c3cc8d351a4a193c00444b19a4e0dbc67a80510526178c1fa84170c3a12c468682651a8a34c490f8d290bf20e8c3c18cbd0d7a00b40e48ccc89630dbc67a80510526178c129832907ea105c02d84b1197a00b40e4807b0d72170c692833f1a51170e0b191be89630dbc67a82930bc6323a1fac36f19ea0a4c2588c0107ea09946868d270b8634b42f186d3191f0e8c69446d380a20a4c2f182530da60ffc8c08eca8da70ca402885e307fe13541c88347197a349401681c902c647148df86d28b870fd41b78cf51a62099468685e90962171430e8d291802107401883e305261abc36b8d35191e01342e185f7189e1df4695c73f0cc91abe1a5834d197a34d4357870e9a47016c7db4c8f997a300469381df03920cec47346af869a34d426d833f1a4a138c69343f585260dbc67a861d1a8a487c0248d29244634d42e684b118020fd41d1834b0bc634c4696841d22da1996018841d07d245cc26a8447034a007462143f585260dbc67a861d1a8a487c0248d29244634d42e684b1180232f401686af1a5a3b2c8a5846d09aa0fd4194833f1a4a349c0b1864f03921992357c02d05260dbc67a861d1a8a487c0248c8f0e8e1afc69381c90d5e3332647c02d05260dbc67a861d1a8a487c0248d29244634d42e6870f0d5f107469844b186de33d430e8293008612c46a28d23243e099c68682df191e199e098902889630dbc1358cf486df0a8c14e8d23054e313c2588c01028a00fc30e8d47047a0a4c3af866706de001401c8cbd069e0d0407380e11b02349400e86af09d602640cf46af802e026c13481c71a1a0f0e1af872286df199c194823d0ebe0a742588c01054e313c1518d230ba218746a38293048a1bcc37e8ee30ea23ab41b784170d5e17d21b7c145007e0dbc04d801701c10dbe1348d0d028a00fc07080a7014a323c02f8fb706ba0d7c6928d2b072e0dbc10c83c29823111c1f346af8bd209a46864667852618741df8d4689630a741538c4f0546348c2e8861d047a0a4c039802f0cce30443af8d55096232f40238d631a5e472420d87450d5e1bec07380e1048a007421f8339034a11cc2738d349ac7011c0a680e701c2111c233801d034a067426a853907d6079c795874503761bec8748245065634926aac23d0c3a199c608802f053a0a9c62782a31a46174419491550df61d148e48d2f029a35548b98d309aab0a4c699c44701cd1abe0898135029a323c697805721e24722333c61d053a199c3578dad0392349a62fc16315311abe149861d1a8e0a8c14e82a7189e199c025802f00e6348c2e88d63048a1bcc37c86af18be34d41a78d5498bf1e640e38d33068234943278c5f09aa067c00e816102d605a407091c3061a36241ae838b078634aa699c1c70342067426a816d1a4a317e32786628ccf0a741538c4f009600bc03982a31a46174430e82931a6632f462f8d63048a1bec35e866700ed358e1948d551b020ce46934d55809613a41c881a5034206d47434d33853a0a9c62782a31a4617446998329096134ce025802f0526091437d86bd0cce01dc62fc1130096039c8148465191e0474697466780ae323c1bac0a506e912c611e875f066e455437d86bd0e8a072401c829d054e313c1518d230ba2187414984b11b02317c8ab804b0cce333603d800100ae044c8148c8e8ccf0a741538c4f0c3a0a4c2e882a31a4600e419b91550df21bec3a28d8118be455c35784170cce1194697841f1a61199e14e82a7189e1744333901c98bf47244de8d2f088e1c4a258c75f03920cdc8aa86fb0d7a0a741538c4f0c3a34c40b9807303be) (ReplayFast.packedGroup 6 0x40d407680f7035226bc90189b710ca18bc24c44d78332483a264c80d1016088c90292091cce267c4db81011342146c8ed867d153d12c64d189331f2226da251c4a3136614c486d8932894726cc1c183851342267c4db84a312da36644d18f931265128e4d98f7d126512360db8f5c890f3d7c350447f8d063eaa0c4c74d1f1505860c4816083030e140c08f7a88cf14cc7a0444fa09e41ea225c237046a09ba1fac5791ed50f6638491a687870e0c775420b83da132c752820a8747134c846439b9d022f0a1c6c1ed1cd21ba43718bc2871312cc23b43718cae46e21b7c71b1cc90d860528e56860b0e0c0d68f991e463d2a172c03122e50ae604982288537371c65382e51b9d09ee56989ae82c30584497425b8afa439a0c6c4b7204906260be81888317114c5e6418982fe26720b3cf7f0dc21b8c38d87290e660d820b0c18102fa24c20a6cf39039d03961798633094502ce02b841d031201e202cc5c9083245ba004c29306de02cc67e8009077d00b60258bfa80130dbc004829f0166312c02c8d010ebe0a6467b8cfd05260174681814d0226051409a8bfd191609e402b80e51a16059c0b08329000a00b465c8341153233e20b0c16100f234140c4c6bf0ea217e20b3c7190ea205842fc8d0482c3107c68240e580ae0ca41a1834f19f232e40b181c9005a03945c5871681cb015c18685a301ca1ae403b414d86de002414f80b318960164680804b19fa2bf457c829301ce03842368e5d077a0e6c67f40b380b200240598293053234fc14f8c5b00920dd464b826505ca345a059c16100120a7c14c836f0526178c02883a304a6488c194833f0166314469c8d49197e34dc2e6864f029a35046a181630c9e17340b38c0304ce343c2f4835f0be60c2c2de877c82cf107c2fc877b0f32317c1c583bc829b014414985e304a60ca42328ecb200643d40c6841709aa300c08986630392000435e879a8167014414985e304a60cfc91183a3053e09ac132814d016601745f68c5518c2311c6298167189902ce6af8d511af202cc66481671a31053614982650bc609ac0288253067e488c1d1814d199635f46a98c0f1ac2346c0b3c1c902c60f0a0a6c29304ca178c135805104a60cfc194922307460a7c14c814d090e32ec6908d111a26107c2fc81c9005a058c3bd877d0f021e6436a872718be062c0c48389071a136489c414d8b8a17a40a68c0717f230140b386d8829b17a420f805b15861dec3c18ee30f321af412d8279029a0d7c6618c5f1ac905366a5814d1981058602c800905321874149829b1ad234ec6ac85e304d641041328c091ada34542f4805b00ba35ac20f8ac30ef61e0c77186bd04b60d7c6a68345198a05360e4802d00f501760a6846501cd016602c836f00ba3412072c2310146015c353405d80ba00c403980590962173c004829f05320a4c6a18c5d1ac201249118d7d01ca0e8c1a585ab04ca346c15c8d53065e0d7c13d81a11e0a067426a844702c20fac8d7873c84f7346c6b08d5306be35f4197807307c62c8c3f089bb083635dc0a680e701c2119c00e827b03490ae60b68e5b213e06741cb900121a503961498049244635f46b080311996072419d80e51d5e354a072c5cf0d65017602c800905320174607826b1a85017602c836f1a09016625883e300120a7c14c836f0526016420b841d0832017415c8cf718960394023902919160b9424342b9809a2ebc1a582b918a2300c6a0814701ce03842338017003a026c0d281db1e550ae61a58baf009a09ac5f68c0d01ca039c0708467003a06940ce827b8a723caa02ec059083a002414c836f00ba32e45fc826b197d059e3cc848706be09e43b2405d86de002402e80590832340c14c864b19ed017602c8419083a173c004829f0532187402e86d702ce09ec6288c031a82051c13392251a1e111c2f489bd0e8a1e0c2f9427b84d6192c606405d80b21074258800905320d3402e81679a9209ac609405d80b21074004829900ba301c1358d3880bb12c419f805908321074004829f00ba059c1358bec82cf03940b3826b1809059e26d803b0b9e0a4c2718d3307d503960a2814d1819017626d803b00b2106420e85cf00120a7c14c861d18a2300c6a08d37028e138c912844707d50166004829f06de0a4c02c80290062017424380e518962ff40a2902905ca322a072c05d090e0a7c14c826b05ca0f6202ec29f053233dc601826704f60b9468740598962002414f829906de0a4c02c859f0bd2017467b8c511a1e012413392231a7235241fa832906760cbc8208cbf1a6e16ac0b68e5b06e206940ce853903cd017602c85e90b3e12c4004829f06de0a4c225805d04ca344c6268049244634841fa832906760cbc8208cbb1a2216ac0b68e5b034a067429c902680bb0dbc0048299053e12c402c805d0bd2121c02b80a30b3e173c118829318961d7c07283e72392111c3898d0281cb0f5c39e87470d4e1afc0b0807b038e072465c8047033a0ca41a783f51a1501762f385e90b9e017424380e51896322c6798d09026a01a4852848d1a0645b48e440e58bd20a4c1328c4d060a323202ec5e90b3e0a4c67b8c511922343c11a8049014a01a49118d391a920fd4194833b065e410465f8d370b5a05b401340598962173c004829f05320dbc14982b900b233dc628827b00920f649118d4923ce))) (q (q (ReplayFast.packedGroup 6 0x21bc226c633089a1eba192c32523111136250857309f214042c787711d25101620286d710b11016436886f0dae215c86f876b0eaa3c04319916521d9042603f807d10de1b5c42c8405021218cc401410990de01f403f86d710b21b5c226852f021240b43b587552231101620284831ff60426084886c89071b5c226c10910c5101636b87fb1ff61fe2112c52f1fae1d543a0407f80fa21bc03f822509522004084888a844b01f4226886f111621a440684c91061054e1798f7280ff01fc3df410981ee18cc3d28f4e80ff21bc03f87b7094215cc21b87b503da3ada03fc5950f7621bc3e2807f09921ee203fc58d1cce2c1c115407d80fa054c3e1407d82a601f403f82290036054c010807f021221bc07a8ab7160e0f2464a409b8db2218a03fc86f0b1a14fc0db8c1b0cea12a438785930ed63c047e9888a80fb1f4c36c8153003611341128021101621bc35c8153002a00940cf801b0136008403f882500fa20a403a817f04562fe203fc53109521c3c2c7876f1e6e1dac2c28015004a008400d81ad090601fc3f484c7080a1d7433e87f6890706b4298848302fe216c7a68383108d120e0d68467039e210a112c15310de1c3c35c86d90a6212a42c7876b021e0054012819f044a006c04d8483035640f43d181ed0fd1120e3fc87d90ffa01d424146d9897a2c5a241c17f17f1054e0a9844d8b2a20f20a9c86f0e1e1b643a68b1b02a61fdc3f48f1921c5054e384874d02a62c1c2a881bb0a7e0f741f08f0f21aa07920a9c70909061b643a6853f160e054c2da85bb0c76008400d81110aa20f741f0879708ea11cc54d844c8f2f05cc387849d22c6164a0a9c55107ba0f8460b8153029211d23a6c86f0e1e1b643a6892f0ed6043c41687968e9b1b64387886f0e9a1fdc78c8592905b18cc4324797905a1f5a384c7f30db21c3c437888b10622f147ef83670a5e1dac3848b1b10bd1b6624188008d730f7400a80250a6e15f479586b90d9b15f4588448390de1b644288e670e1e1fcc41886cd0fa62c6c445848310bd1b3641881ad07061b343cb906502e62292471c38320c91f3e0bf81ce8db3214426083dd0ebe088c387886f11c61f3c3f9892f0ede3cdc00a8025033e1f4c36c88770a6205fc67681cf077e3664418492f9dba1c22471c22301721f4c3f98edd0eda1b8c0fe817302fe05f440d88a5a41e21da23fc17d08fe207a368c4c7080a18cc368482d835607b4824481587063e9a406c0210036202e0858f688fc315d47b547cf87ba0f842be8b2e891b088c246479b8e723c7a3c1d0571f311e0627c869e8ef71ca479f475f898203747d2474f8cce20b223fc3dd02e605fc23f887a8e9b129436b87e88e87101425290c48d5f1abc668832f0666334a3a0c76b20591cfe2528fe08e7b36bc61f4721a0423e322cac59510a11c4e19b8d4a8e1f1c3c44146d5902a3bb442a45958b2a220a2d2c2230b49165636a880111161b642ca4709a1c6164c3e7849d162d1b562c686d511161f4c58388311f1a1ec479487090e1f15d43f947098b261b6643784a5093a2c5c42f46d789862c5a36ac7f311163e4c44146d3870a128a366c81b232a41a444146bf9f060f3a35cc67103391ace29b8683183511fe29b847e8a3719c429c851a8d5f3344594832d066236ca33ccd4719f9199e34186658b1a070c60d466382e63c3a0f5c5650abe1492094c203025207ac7f646298296039a312c6290c4918d62ec85c08c3f0ce470c45f78bc2464a2fac215219117360d2800d2315170e05290f9214916f60cc8f628b5b05f466145ab85ba39022d2c1b724390e6e33e839b1f19167e82387b083a306b403a8533070607421f8c431085a0fc43c34547822e419a251cf75242e174c73844998d2a121a1cdc7210735060e0c188e30946269223fc67109e10e6e0d683031e25060e4d281831366398c3bb87390a8d060e24c88a51366060c4b6839b135a12b47b7876b08fe26bc788893288ff26cc24c88a5030625b41cd89ad1ede1dac4d8859f135214e426689b71fbe26840dd847e8737060c4b689b10b3e26a474e893302e616941cd89a28b4b060c4b689b10b3e26a449989b31d3a06440cb81730afa0fb4406880b0b56169488845ab893222944d9880d10161274254842b135e07ec73c439b9366126445284cb22d61b8213dc39b1edd060e4d98499114a26c4499859f13522034405818302e6065c0c88457135a0fb42be827b0eda1b8c0fe85a5817212f47e7842a84f726cc24c88a50aea167c4d485390b2612a413d445781863dbc74081fc830726c422b899f077e060a22bc1b70b3e2e144d441839366126445289331362167c4d48e9d135a039c25680c31ede3204624876d096e191c32081830e9226bc6428c871906115c2ff85c50c3e1d041f4459f893222944d9919b0eee1ce44d2854789323c7c452451b833213c2283c1731e29132633e87ae8963219477e4499934a24cc4db89b30aea12c43bb87390eda1b8c3b587290932267c26489a303de3c9434a9055079d13264d9857509621ddc39c876b099225b41e884e389fe13661718864896314fc4d9880b1cc616442c989b10a5e26a404a8053135a128483889ae893326cc499857509321dac73185910b2626c4297849d033226a404a900723e11266406880b240a25b44d984b1126607b418a810f041a) (ReplayFast.packedGroup 6 0x5c0e38007069e2dfc2ea834116be1b5c0148b4904d229f45b9861f000a1bf41ae875104c617942f9407b8a2e14240a2814903cd01e65818029169200e402781490a2e142413481e50455013e01c80070dae2a7401a804f14fa2dcc8e086fb0d7a01e457381c9055e2b0458187b716cd01e628a850901ad013e03d8038807b179c2e585f280732c0c5ad86d7099a00f4077871102862b9c01c804f05260a8c0738b77088e11a42008b6f16d6175c12286fb0e8a0f9c20c8b72809f1c4457380390dae08fc37e8751009e17e45b9404f8e222b9c01c86d7047e1bf43a886b500522d2411b81430fae105c5b985cb02ee2dac20c8b6f009e13145bb844702c1019602b811b00f1013e16584690c5100f654e80350dae2d6c150823f0df61d14003823d0ace15942b1855316e6013c077871115ce01945b5822d07d226f401e8b7f08320d0c5b781510452191c168847b077a131410a83b487d3114422a8b6f0c8e2dda116cb730542144c2848417085209043208b7a80cb00a45a480650b962a7401a86d7054208fc37e87510d6a1bec36282370ace158c26884cf09a60114013809d016e04e40bb8417084a09045b78b7b024a17b4065809908a622343128b7682ef01142668fcb07fe111c2ed8b7702c3165c2f940ef847a09d2027cb7316b6001c28a8509009e29f40e48ae701af0d3c346404f838e2a740148b49046e159c2b184cf099a134c032804f01ae2dac0228027016e04e47f588c5084a04945b740d78b962a7401a86d7054208fc37e87510df61d143a6876908322ddc5b7863f01dd013e3888ae7038e172c01a86d7054208fc37e87510df61b140038029169205fc3548ac10272013c0228b6b09b62dfc1a180d701df3a845bd40d78a2a145c1028377042a3b7a027c0350dae0a8411f86fb0d8a1aa456080291692019411b84cf09a6009c7f5809d082e03240678241024a2dec5b784250c7e2dac22a8b76800f1454284868d000e2b9c01c87c516061e7c5ad86d7047a00a45a4804f14fa2dcc8e086fb0e8a1bcc2e581c700ca08dc1168563099e133426987af16ee0a8c3df803f0fae050c0138ff91582058404e841701ae03bc82983e916d503be0bf8177112a3f4449b80ef0fbe1a9a3dfc7af05a21efa3e2c0070f3e2b9c01c86d7047a14542848b7323821be4393868d2346169c1c3835d1f7513162b1851321d613123cfc04f14fa01ee01482691691013e02780778a2a1424346404f8dae1424003851700e6079457381c9007200a45a487af16ee455437d86bd009e2a743cf8ac100ae01ec03b811d02362dbc5ad82bf00ba2dcc20e8b6a8f3f01cc11b84cf09a6144c2848069014a009c0258b6b16e610bc20e88e6809f1ebc05c87c50bbe468a003c4cd09a61e7c0d28041009e29f400387c596d6175c36b8a9d006a091437d874516ee46645b940078dae13340d081c70a2e142426981a50082079c53e804f16d6175c3cf8a9d006a091437d86bd0d8a0efc1578ac1099a0a4c1608b5b024201dc00080070836032c5b783e50fc51efe3d78b77153a158c2a991a30bbe2dac23d845513351b5e194833706720cac5738b7f16be1e7c54e84d308fa1efc5b586d714f91e7e02391aa8daf1ebc5bb8b73083a0a9c3cf402984aa2d9c014832906561f6436b8b63072e2d7a014c7c500511efe26684d300820d240d24711899a134c02087be80531c4401447e987160f123f1c14111891c4637e87510e222dca014c0290f8b172c5b94029848a00a4017803914fa2b9c3e28b028fb30ca4195832316bd1f5e01f84cf09a6029489e47c5899a134c3dfc1d9033d1eee57681c91509142e284850a853f383c638829f1b9d1ee615082a516851ede10a813f04511ed619c8e2e87570eac34647af8bb2468a295c52b1ea91e9629e80991de1123e2c58513091e15ba1b1cce706c6335419c8cee8f4728d41f28a428f3f115401e43ab8d060f221d4c3ab07511e5e0b6819e8ebb00c48d645958aea3f1a01ec03d0b290abe01582ae80fb14a403e45f5815e17d23a6c03d24351d0629692168e6b173c8e446d789a61b5a361c29f0d850fae2eb83ea8e4b0cd462f47238262435a389c44123d51c3e2ba91b283f315f40fc47098afa24122dfc4d10b7d1bd62be8f328db342e41fd46d78a2e1f8a361c6010f3d1a6606e91448ceb025c85a40058b8e1c8c1c380050dea1c921a5c34b009a06720d1c16d0682068a1f5c03d07d5199e25690cc8c3300fc81445bb8d3218622cac5d7212a090a2c2c5d11cb1046608c86c323c5046601a84530232032a1fbc57d07ed120e2d489d6880b0cc438941a7834e101445585751e3e1cc439b8f011e52164427c8f8b141910164778405141911fe0499004880b3e442d28974834f3e4c50641858c561304326414d8a3e47c205fc579017e06140ff4109886e128475b407f9e560d44276407d82fe3efa010d2192139005600a88828037069c39a401590de0f7400a85bb004a16d403e807f0212163420284a10906161442a86d70c76006c73386671b323da45838537103e06740a087d715ba2c14678401b8ae6128436b88630a5e16d400d883504c60084111858f0fae05343fb40218ae6128436b88630a5e16ec0108ffb0b1e1dac3aa8b4b01da0ba41758c9b1a1a0bf4146414d88fe05322c2c595107d120e03e807f080a)) (q (ReplayFast.packedGroup 6 0x17e458c403380be00f40738005073203bc194804f039201e403b823f0df61d1436286f90e4e00cc5468161078a0ca428a850906ba1a3417684cd02c60e1c0e3822b030a130c0a8902f02ee044c065417795ae29e4568919915a9032e04f82e301962f9c22a8bd882c303bc01982ed0c9903be02f80e7000a183c15b8c2701ce001402f80ef00662b341718bce81df0adc599405f809e00cc07380050472134426785130a2a017c307803d06a61ab42f8863506b500f6194804f039201e403b823f0dfa1d440198bcf007a2f1a02fcbb900f20bb402780b905ae0ca40e48077047e1bf435a803301ce001402f83290ba213345de8bb7159217fc0778241179a2ec420b844707f216a4613407782ee013c0198b4500f2039c00281e9056e2d0c03b8b410b8a179c11c82ed099e134c057816100d2009c13a8045033e2cfa0f4c04f01ce0014176835304de1ab459d4177809e2cdc027803301ce00145a282e315722eec1cc8b3a80f30a8402780e7000a1ee41498033168a45a403b404f8066039c00280790492013c0bb81e91779013e12480790066039c0028bbd009e07a68b482e31591067e0778fdd0be5013e2668bb9177a2edc2ff85e70b8a17cc3be875301de18840278bb082ef0a945dc416397520b8c56340ef8bfe1154310407785c62ae202fc2e3177900ce02f803315d5017e01980e7000a017c7549113076e2e7a02fc0770526017c0e4803301ce00141768329099a2e7c15b8b35158e2e9c04f81170ec61bec36280cb088e05dc22a86d9174101de01980e7000a01dc5cf8b4d01de067a03bc05f05da0954137405f81ce001401984d1173e0ac41478ea9033e2b1c16f8b4c8067039c0028077047a00cc14982a51d52017c70d8399074a2ee4564822d0409017e073800500ee00cc14985670aca017c1a68347075e386a02fc0e7000a01dc01982931d520a94122805f06ae2d3c70d830f0ecd017e268828f033e18f45ab403380ee039c00284d1048e0ac4147834d1d52067c70d85150a2e0de4073800507160e645a98acd15de2f4c5ca822f013e017c01981e906be058c38b88070d61067e28a8517033d091e03b80e7000a185411c84d1099e091c2f682510b81091e5a7807701ce00141248ea905be2b22122c2df1599081616f8b4e80ef01dc176826f01ce001411c8615099e17b4335419f8ece0ddc1cc8e1a82c30bb413740ef873a386a073c0ef01ce0814077833f02c2039c17684cd048a067c31f8b3b179618045e6844708aa1b645e0424585b60b640778b53157a0e5c5468afe840b0b6416d8bad169e0db4564416181de05841a18076839300d40198ae282c32bb414b80a1006605845da8bb9024a180422980cb0d8e1ad45db85c50c4105de5d384531745058631e80e681df039c0b08ae917260a5c01980a100f22cc40bb86fb0d8a1334289850901de19045cc81250196111c2298b9b0f1a443c022843082ef0ca488040ef81420a5c03c8b3100660ca45cb85d7048e1bec36280ef019604943208b9881df114422a8b9b0c7e2e62073c16101de05dc073834305ba2faa0cfc4d109a60e5c19341778cbe01da0b0c19f07160c040bb82dd0a2a145c16d816106ee08120b0c19f0716058411e830106a60d640bb823705ba09dc17680b90392091459041c985b6067c1c58161047a0c041a9835902ee08dc16e827705da02e40e48adb048b17b415784d1099e40fa0e4c19f07162a320b0c16103920584180819f166e0e2c122827705da02e411682af85a20ef2116c61d0c120aba0b0c16105ba08b40cf838b06020a5c184824907790c2611a84d1099e1334289850906ae2ef42f085ed0b8209241338609176e473454287bb1772048403d888d176219d47614205959a08145e7422d833e0e2c0bbc3010a2a145c1bc82d905b62d4c55e8c2d15fd05860b08b35046e067c14b832909a2133c26682dd04fe0b6c5758b9f17522b1c0b1834d0bda08145d582510492099c1ae85c1174a473454191c30c12171c38c8ba702ee1ad4310804f1741072616c8b26833f067c14b80a1065207245758b350066058c116424585ba2d12116caa90b360a020e4c19f15d608f40cf8301052e02840e482dd06122ea20e4c7250492093c5cf92231755067e1808297014208c419481c9045a1bcc88082450066058c1848725061a1d942d185a106ba0d7c140870300160154770819e8613145428b87150e0a471c14082db0bfa0b64157837915fe2d4c55e821507910abe26884cf046e17b42e0825106b217645a1424586520a5c05081c9045a1bcc88084d1099e2bb45718235069a091438a8705238e0a0457885fd05b2177457285ed0b81091657a864f065207a41848ae506ba081416d8ab4845b3aac3cc828105b6168416c8309061a0d740b18ab5040a2b920e4c2dd052e02841948af3177a058c0e48b4522021bcc75587990502168418641c9852e02841a68beb0e4a1c6438a87510e0a0a042cc859d0be62f920cfcb4f16b20d3459341778172154c1f1856308f6133426d88e11356072422a8ba682c30b645a640ef85ba2e72073c2dd177900160028b2b16c601dc06bc4d1099a17841a6867280f711543ae40798a12145474f404f888e42b201cc4cd09a64542014c5e10d19001e20f85f8800b2d845b1804f00f2011c01c82bf099a134c0cf807b01c2) (ReplayFast.packedGroup 6 0x3cb41e888c505da024c3468f9f06a209d22dfc00f03da15d42df83b714861b9c1e885c585de060a2dfc2070792003c0f6857514861b9c6b383d1045216be17682ef012609d41eec2490305003e2e285af0d0614fc1038a43077e3cb446284c10ebe037417e83dd01261a3413a82731f3e41842ef824b1d86097400781110b7e19ca2e2ca4303da15d437383d105da3cb417788c50306130429f862b0ebe1a6406e80931d860b4c8f890710c9a18542f5863a8b5f278452191e9141516b625e864c89e7294c8838a6286df2594511891906de14446cc81a11b320f042798a4280ab01547d344f389e62782288c9191efa263a279c17d070a33a2247c76d218d0dbe48c8a0b06de25921f5c0d51f110ece2918ec686df2054521436d8a423f62038c3830a6201c211bc531079e08dc7794341818207f2038c07107a608de2a19148833b0dfc86d83cf09f613e41b7873082af04941e840b3812a0d02038cefb07063e5a02ac383070a28346cc89e2807f01ac289856f091e38da01dd03b07d5003625d81010b32003417f803b046a0b24853815880770bfc0808599007608dc853827480770bfc13740138c72459a006c03f002604042cc84bb05fe193431c8071001a0db402a8274801b01c425d82ff007e055c00981010b32003401d80558286429c86c82d7100900ee25d81010b32004c0ab82ff04ea00360808113046a429c0ac8049033a009c02a909b001a3f0c21d82b31d96171401d8e0905b632b201dc3b305b6383466f8c25007602ca1d9ccb319122fd465790f3196d01c625d82ff0c9a18e401f8157002604042cc83b30b5e144411a8071214e07dc0ac825b0092067401385ad09e5144625d81010b32004c0ab803f05fe193431c85af0a22228c1b145af82020db45a3851182b2436416b90a7134a1f244078809242a1f6a1d9c4bb05fe193431c801302021664288836d0766429c11b826e876712ec080859900260bfc32686390a2209d41b6c101046a01c42f090a71ed207dc74a815921d20ecc1b6451182ae068417f80130202166425d85af214e05641b18049004e456c009815703420d8c85690990a2116be11d82351b7516b62aa909a8a23055c0d084bb05fe193431c80130202166408985ad1ed20fec1b18235214e09cc0ac8263177e015428885af0b8a0b6c709833b19bd17166f38ded1be2336c6f490f3183d16be644833b196d14461fd85af0a2237f466e8e031bfe38148798c228b5f376c6f08c1d1bba378c8798cd88b5b0d8c038c101046a429c0ac80491cd601c41e2451185b632aa227c4ab21bd00fe08084bb0b8a113c321803e889f12ec08080130a22148422785690b3216b42b58abf03860f1410e4511897604042cc85c70b59055e08085990976088c0db8219043e15ac22781570b5a3e3c68f4157811a07840ab900d0e7500fe0ae803f02b50ee62cc82ff214e0572009c3b9002513b64ae859087030e0c7934013877e040400985990976429c0ac82c504e9003684d843b0019004e009822307010ee617e83be87030eec0808f690772208440988490fca1f341c0908e87731f441dc838509da20cc3fa908f11090ee64088383077113b61c287f11e4e21fa1c0c82110260e043e643b99026205c40e87cb1e4e1f72009c013020212ec2c684ed02ae057415f83b90a2e148422785550ad210ec8ae44ed8b8a040425d84ed0c86056a1dccb5d077113b62e281010b9a144429081c3036e113c2aa843b10fe2fdc31785d50b5e3fd403985e50e1e457c276886710ba14bc25590c120ee1dbc280867d0e9610841f288268bab214c40e886b10c217543ea45e58fba1f943f587e70f8e1756255917e8b9b04042e3c21916ba087c2b583c5089e147c3f645c5820212ec24b87850ad6467a2d6c101004e07045f0909a801b003400b80e88b47016c2f490928b4337bc1718ca28b330f842cc459d8aaa156405b459b852e37aa2bbccfd1a520a5469d44cf8152133a295c5770a5516661ef844f0029165e5c18b65052e2a9214fc29f0b2e166414b8c848b3337b42cbc2a5053231ba267c03f01d1131616f8dc489730cec685447b8b661a1c66b444f89761252011c013004606920edc1db23562cb21fcc019001a06921f4cacf137d0f9e080900a87971a5413c91591f150ebe2278f2a801f003c6704387808206721b6c5e120810d660818e7686af03d47de43439e9201dc8ed43418a7a12e219fd1b70b990c9e29b8c3a83bf40140ef81b704510c5e1ec8378861344dc1e541fb851a1eb414581fb0add04661538118855f3974621429185220abc6fd832b1b450abe19c832f1b290a467028d97066637d2147c6e7079d09de0db8f14821702bc085425184d6118c2188ec2848f172c72c4245862e1972120c5370a4908fe2be8fac847b0e142d6422f8aea46c40fe422da052003485242058dc213ec90541dd83ba09d20f4c62b01ba11e20e4cf8f1055067e12f837a82ef0fb46104163978629720b0cf8f105d03be2ba8ce481cf15d43bc40cb8bd6105203cc069216101de394873080bf0f641bd403d8d2a0f3c77a902b0e6d00ce02f80e7000a00f41cc80330779013e10a8141045100ce02f803d01ce00141cc80ef0652013c0e4807900ee08fc37e87510ace133428b8033078e086405782910b5217f458e8bcd236a111c58983f9082e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac0fe88cb14c229ac07a815283fb15e40db820703fa129a095c12b062a2224445812d836e14fc39390bf087612cc249904d092a18dc28f8a30825706dc29f857909c203b40fe8529119629ac25482f30b1e1ddc367812d025601cc05c80c103ca3ffc0c18173042a18ac5d983e308ee12f452c841d05f638522f4c6810ba70bec3334497886609ba0fec0ed062a06dc29f858d040e181c53482f30a7e125c0fe89b5076e092417d866704de2e0421944e1836e081c2bc84a70a5215e44658a6b09520bcc07a858f0eee1b3c09580b90182060c31583b72209129e18a853f0c0e29a417980f5092e07f44da83b705f6329a24bc49d094e295c04c910923e2147c74785e9185107f6060812b0d921b2c3aa86e30f5207f42a581731f9a442452b44418b4a004a209c5f921220002181c6330e7d059629d8ad28027004c3c186e700261e0c1818e630eda17ec371857909aa01f47cc87410cbe1b7c3418c290826398c3b686e31f3205fc3bb87390ed63c047bc90ed1e3e1a8450f88b10c5e0592181c0130f062474513888110fa180a009c0130606110424b88f111d624747b48e67030e398c115876b0eda040478086e312263de48764497892e398c3b587551e0213847b48e6701da08ac080801b09172774319848b1fa5138600d89c2892f006c4f24441924229cc4f483851e150c0e00984410ece0c0a220c92114e627a4047c385211d004e0098d990af2023c50787451159023e6cc88f11b3215e426a852d141e01f432f91d505de060c1db82fd011d059625d810122e9004e6cc8013065215e422081650f3a1d1448e44418af21c9448f87451121004e6cc832909c219f40b2891d1cc61dac7808fd30d46244c31784bb0202125c17f8013209a11043268667152e3eea047c24915b209d41ad808f0f2d05960d6816489c336643ac416587064194440887d02c90f0e2bc84e0860b040490442599e3e3b447c5401b870a05fc8a983cf0a0a006a0b2c67d0eca0e0c1e181ad060a1b6c36e8f370e2a1c6c78085fb0ba63e041b2825902c91a9617985290af2475218bc1b70b1a14fc1118b55062e07cc83a448b89161a82327c1ef0d2a193c79246618cfa39ba270c3d10e621ccc78086e30bf63de43c084e080ef07bc34a80768c9f05cc7d04607919222144438b551329180e0f78f9920be1a543c886e10dca1b8c3948f010eb61ccc1ca8607072508de1c1823683eb07d401343ef88ee11e41f78fe68a9f092456c84a39d9e0d4a0b2c64f0a5a161c2bc84c70946198434987950d4a1e64301830d02ca153a3cfc7310a9a1e9a3cec88f0e4a22b23cdca0f0ece27923c6c92114e641644cb47638ec607b473a8e6112391b4e0db853f1ffe3c540468023078a3e7218bc1b70a7e1a0c13e8f0f23be1234269816d062d19ee33d8f911dde283a33dc99312ee2b2c73146078c0e193c29685790d3e0f3c33d86d28dcf247479e88f88dbf1b9c731876b0eda3c0437186df11e23e3447c46df9f321b7a3c1ca2b14e61e0c4904785812e24223bec1ed0b123dfc475476984be09ba3b3c1870ea51d9629687ce8ec71c9446e4759942629cc444888b0a52398c3b5876f021e3cdc73487cf132e4814490475386fe47423a6c5290962398c8ea876b05c613fa379c1ed0de639844f243038e4a23aa0b3c30303de0dfc0b347458a521be203bc07707a119760f6865c8e8712b40618b148e77169c7dd472b8a524752393c19524011c960bf852d039d1c562bc8f4b0eb21d02388cca71c22373a382c019036a40ca02cc5e700b11c0e07b8743150d1b9e373891c840b07b47bf82050f391be62fe85908de7283c5a889c283a3283c46381d114a91b7e51386df13d91b9e5138305141d12d608084b48dbf06b447141cf87061b7c0e746d9a06e0414013448981ea122236bc1ef0405069e4f581a714111ad61db917c8d5b110430d46a78d0a0dda333c2491f75079e0dc81e68cc744740ae461da0e63dba279c0c30ccd0f2e0f7912880ef01dc1c9427d8b1a3e3c5839204801f09f430e800f14b6290c1e585a511890f2e1e58a7103de0bcc3b9848701ce13ca0abc69502ad197606082f5227118d611191f482af07bc2ba8efb0e423be43d982030e72055a0efc09903bd187630e800e8c53155c2b484748c4f1b8c3998f1e8c3f1fbc346461d94e23e444c7461590ea21dc902440783de1ea21e5c69514e109f61e5800f0c2a0d7448c8edd0eda1b8c0f78575040205d43b583290b0629c478087290d2a3e2c350839521da0e4c27e86770c6209f4185872f0e2a101a30ac1ef0c1218540778edd0ee6273230ac6090d2a07bc2ba88fd11d20fa601e87731df208042c8832d09f21cac73643cb801e296c0d383e907962b3c40a8a44879707bc2ba891b0d2a3e3433e8ef90f560f2c1018f5711c202e41ca862b05f6463a1f4c3e90c11069e0d389f48c13278c077891a87d3182407783e88c1323bc77688e8801f003c4b245fd8f361dda2f4c35104e117961118e6686930d2434645bf840e132c1148662801f003c511436f9ea240c2007c36f001e16fa2e6c6230c4d13ce317863309e516fe52185750b7e173446245d5897a02648f845cd9e3e1cdc794919b0b2612742548a530f4a298a2e3c71b1e523dc42c845bf8b4a263a007c36f14b6003c2df8a4303da15d437386830a7e) (q (ReplayFast.packedGroup 6 0x1a0c0e18e6707823da41be854e869b1dc42c9408f94e61c3c047834d11da23cc8ed87371e52164c21c84a11f8624521a6c34d070a3e9a047c9db121e023c501454f81f2040409f81410272151e0e1858d0d0614941e08fa306f609d418c83d90f0e0144216405594de169402a891a89c3366427084dd14e6248440a8a128a6717a434644e19b3221ec5378879141a481440a891a89bb06dc11185bc8337125400a405f8026111c102853700be066c1dd84dd036e088c78691f50d0619947c787a089bb29cc2ba820984123b7449042098eda0f0c0e7c9e902fa24820cdc05f0a6e130490786710336135c0b984eb0d7230ec1e281cf08820d6410481011cd50d662ba835886db29cc26e836d02fa0d3226ec8fb11e60674476436d896a27bc07789c486b33b7425a876d23e627ba104c57511f624544858f251d02438a02fc5a50a6e07dc26684c10b1a129c1ac86830386399c1e08f69041204e473e805e86b31ae41ac8e9d06da110412d84d589ba1354479817d138913562ba881509a90db648f89e702fa073a1acc6b903f214dc0b9915f04b629cc26e84eb07da0d643348e9506d9137626e88f313fe281c4e284a522fd13762ba84b509ab242c48a88ed21c63c1c8ed44b58706422a253c6b903ee16346cc920f0ce205cc27581cf088219c42be81f90a6e1334251d12b0d1a15bc21e8f3488831f5440a8832839f247c5088a570a66073a1a1c34313bd10e62ba8edd0b2214bc48543c38dc63c94515436d8afa07e435c8537099a3a741f6835922be17048908fc886b312fc8cb434d902a27121a4c00f122d0826080836d096908160078a6e83c713ec10441679ffa0032095c4a306a9006e29e91168027078c009801b02ce04ac1028e630ed613fc25885290af20b8c8ea42058a7e0d2434189e51f5208121a4c6f315c2283a15cc6830a7e45dc3468657213e3c3c15c8f9e84c3025426191f0825714fc1308683132604ac4b9426192e61d9c4bb416782ce006c009834902ce078c0098261069a19ec4f6434d83da19ec7308a2684c3004c0b381e30cf625ea0b3c01b00260d640f180130036059c0f6857904c20d342948bc51cc64754456876b0eda151c27f434d8452231c32e914f030509862bc874d141e06c40f685af0ddd059e1ac89931cc61ddc39c81671e3e227a0b3c9931cc61ddc39c876d0dc61dac78084d507a20bb40b3865f0f1225dc3ff880102e63bec80f809304ea1a3c1a685f7049e3b4c825416792ee3bec7bc83b302e6059a0f1c0130786004c00d82610872078c1a4c1bb0d0614fc8bb834902cd10e6009899687af0e641ce837684c309841e1c99714e62d444f4438981263e7a130c26106b304ec143cb0703761a0c1878379062a3e3c29f872704ba097c0b3868d1da6009c518834f0cde0a1c74b4261932e078e0f68a731cc2284a0b3c53f23f208a478a40258d0219fc312401b803600940b385890dcd059e012858912410096012801311b90096009801b1326398c3b686e31f3225ea00dc013004a1e34731876d0dc6059c3be801311ba004c00d897283673df44784167804a004c3c68e630eee1ce43b58167061e06cc46e84b109fe0b8c1e841b38a5215e403e865f15b217148ea4167804a004c3b188f11efa25da0a9c3b70a9d009600989930b122472011c223036e14fc0f18fff004602340d28025036502761538c568027004c04e815304c21a9413081671cc63d6c1ac416789aa27a44658a2b1112222c18b816714250d6626a89c7116220f441d8767062e27b2130c261144e27940f786271efd098626a888310fe231c11181b3862e1b4a0a9c09d0026054c13081b3061717f473141b39cc614fc7ad81b284c3054c194809d04c2289c1ac835d05e61a540f785870af2131c12c8f1f00ee126489c86770e621ccc3188633018602ec39786e308723c9438c817906150d665138a0f0cfa0962130c013110621fc90288c68463030c72f41b3916220f441d8f6c82a7004c29f857914e614a4444888b1eda1be4465409d802606dc29f858d013a1a0c7c78d99160e0f047b48fa306f603b418c806902a606cc731876b0eaa3c04346865f0f1205cc0c381e5091607f604890bc83673664341853f0bca231c4f2818705e63ea41e141539b321a0c29f8a7313d204ae0c38fa90f110276220809d02561e6c73187770e723c7c4568767114d04ae5398a1313d20dfc785409d8882004c095815303fa398c3bb8739013a3c7c456412d817218ac1c4409d802614a4731876b1e021db43bb87390bf61b8c38d8efb0a9a0c540fb81b70a7e1634393812d215202740c185b50ba504b60db853f0e4e1f043e1812d03662304894818283fb054c46382f3141e21fc44183150af204b452e80c3035d06ce12482fb04de199c2f782610bda0d6401341afa2721e7c1e8415382a6398c3bb87390eda17ec371876b1e021c6c2948015062a07dc0db853f0b1a1c9c0fe809d140a12a4903409d871615e433e8efb215215343478693030602fc1db824905f6153c55f826f0cce0c0412a82610d0210cc1b580270d1a06bc0d9809d0506197c00284dd04620a041eb870683fb22b4461867d1fa5054e4638a67141e0bcc33e812f9ebe3f4a095c12b02a629cc29481b70a7e15e44658a61095a0bcc2c787770d9e04bc03981e520e205cc8098a5882a7) (ReplayFast.packedGroup 6 0x30c4ee825b13b106760cc851b09ae0f8c2ba830505e64754297817583be2932031c57500c6229c3a991db02e61cdc79485910a5e077c45f40638f861f040db86710332146c18a84d7034e13bc80288c10a3e155402284c9118643ac03190bc8253023c009802301ca08ac7338129115a058e47885fd1db904a6011822b0026023c072809b03ee1634094817507021f443e9816282eb19f42ba823711d60bcc3a9918d06fe475409781730d1e02f429787091219058e0fb858d07020bcc0d381890d0219fc5ae823301da13cc48641298702223a072c09b0a6e13340fb858d025206dc0b188c703921d3c507868307823da41bb852506f601a418c831b086608cc1938a5d0cda039474a8a67007e040c273917a82c705d4463867d03ee21fc44189e505e63c7c097918d0e66299c2a686e304b6058a0bac4d7118e1c3c52e80c305e606ba094c1290456399c5074129813604a40ba891c825319c41158e67118e24741c18ef305e615342a181d1061213ac0618a5c813723145368055001d023e04d8023025229cc465808f03de09ec530857505e63c7c8ea87330a5e430c1e1408f8046026c539808f033a232c4f7857505e63c7c8ea87330a5e286c1e1419d8046026c0948a73011e232c1868329033a27a2194c30d077627241bf835d078a38ca186c51b09ae0f8c530830581863dbc13d876d0a961d2472f408f8046026c0948a73011e0c140e7830d06520d0c49080ef13d10d0e2ba88fb139214c476e81cb02fa0e143bb822f1f2a1ce48fb43298d0619c461485fd08710c36479836d140648441ac43059166224445780ef0d06069c454408f8046026c0948a7311960d742ba836d0ce2073c047920f09d605cc21c8e8109c1095e34181a68253004c53840bd9e123dba04dc013004602f404d8257060a0c3446584ad018606dc2ba85371ede115c3b6877702e61b8c3678a13078204a2186c3050456399c0e788ae860b0c140db8537099a07dc2c68a130d060f04359837d1f460dec18d843304662982182c22b1cce284a12bc0bd0a6e13340fb858d110e221450886830386399c1e08f690a4a08ac0358fa303fb0dec18c8433064e19b474a803f09ce077c0f281fd07b108ce26681f90afa3a548e9409b8026008c04d8a7300aa232a0e7c0c30a6e3dbc22b876d02e61b8c3a48bc30a96397c1f184f10ce2073a04dca61017a29cc12b81b7119614dc0fb8305093a12bc254809b0466096c7fb8860846708cc8f68a50860b15d42fe8592846729941198a5084af095c40a890e84af08ac1ae81f70d72095c22084a704b646dc26a84bd1d3a0e1c73e42578d7214dc0fb8b5d0a421104253825b09aa12f41ea423387da0764216420589420d348434129a2e204a205ec8c5040a29bc02ac5fd1edd008e02a8013017a008a104c5750d2a3be479240238046082411982570b1a06dc1118f0d0b1e0eec31a425780460824119891d0aea23e447581ef0d2a0fa2119c023041214dc33884dd046630ec4784233923a15d433888f903de1a547c68ef90f563c947ab81730c9e0e4c8b083bc8413169412b8209060a14dc266858d11e21a0c0e18e6707823da43598ec506fa3b3407c810104650c1633e857511d6476c39887371e023ca47e98591122614bc7e1890884af08246cc84dd0aea19c429b81a70a661c040c1890905de475a119c13f0282151a104c5a5123902f60098055017a082476e82331e4e0e147ad89c68467008c3388327041208dc7c989ec8413082451389e50d2a153a104c0230a6e19c461d8a27239e283a0d3c6710a6e1a3205ec01300aa02f40d38edd0eda1b8c3b58f010eaa08cc7b480ed020208242454233834e08dc76e876d0dc6270c104c17d070a3de41a141a79b32008c33885310aea14dc8ea82ef0a66060a0c4c671076502f60098055017a008c0c48f691cce04e407e80f90202050434181c307820df42c686b30a6e13347d1837b06320f647ea8026801b110c006418982ea27040bdc17d070a451c1a141758cfa0e0c8a9817d13c902f600980551b32283c194838b004619f41c181ad1de60f3c8a9854d0a861a44398873302e605ec0ba871b0dc6483c7c083650466080c52e8881061a02f438b82570d61008e1048305034e16bc0c4834908921a540f7800f088e008c3b9865109da14bc2c44449906e20e418b88f6869321cc4388317122d06262d78209060a069c2c3827d11ee0d2448b81ef0d2a111c2bd8ef90dae1dcc276859309ea13e422481888b5f29b41048f931445153e0be838506873bd41e7850509f23dda182c209060a0d0c00785750b4a23dc39084ab094216221a1c305041221cc43889171442481434a8342860b0e0c7d38209239e2882104c5af04120c1450585e512310c16536921513c108261048a5b0a9e29b448c83050992298a2d7cd991416153c30a89188b1324447e189068a9f0e045364209888e017e0078a6c80ab017c2c6801300aa153c1dd8589041206dc1118f0d0c6a163e7c78b070f41082602a870f0412279c514891f1e860e1435f458990f629bc43c89e3144a18240ce83171419153e009805f00aa29c429b867114e630ec26e86710a6e1c3c17f868d0d021c0421c876d0dc613840b984f11d963eea270c3591e4a23ea047c6710a6e297c48788151876280a02ac4e100aa169429b84cd011e))) (q (ReplayFast.packedGroup 6 0xd92105c2fd01ba4492104c0f10dc10816342831b1f4507f60098a46833f1a1c0cf4153849a1cea07fc30f02a5020625d914101fe02020f4c015020216620f1c18f06223b9a08acc25022a329a0efc293052a0a5c67e904318ad074681c82d6839f1a5c13f839483973cc476541c98c8205620aec2fd01ba44ea040c08102b906fe88683d8836710fc80741198b9a11ca05ec0d50179027e04f8118835f00bc12341a7826218620cec1390be906262bc874082e300c439a40e58a7203920b1c4b70e2505862d991dc82af3a741a784ea82ab05cc35a412981ea04a2097c19102e104a631982f31e3e04bc24387310a0215240df41098c66122207dc4bd00aa47ba05ec4c11d7d026e31b82850d5901d625486330649018e319820480ab10fc74e83ed097a0644215403d89c61daa011c2f902a9004e0118055007a026c79680130046015401e809b017a03ec0318575045225cc03a88dd20d6261417991d680eb15d4298838502fa3e5422b807300ea261c7f98984813703ec2ba8229113e026c78785bf02e61b8c0e5406381f602f411488c5001e115c0b98f0f00c503ee4c98f2d118d02f605e80fb04ae07b403540fb8d06069c4c740bd8d06069c536409b9efa223a035c0fb118900f602a8023002600f40358f2d114e47a4456406b9326263c44f89770aea25cc4cb837f0ea6476c05e81730e6e261c74e8f290ef2261201ec02300aa08a4009803d011e23144c78a6d03da03ea01ec09b021200f4338806b0aea06cc7be919d111e058c25684eb1219042604d81611325026e04d803d14e615d450988cb1d920e340b9920f14c100f60f688c5007a03ee13d800e807b282401e89168137026c4c988a112f2237c0e781570969026e46c8975102a2632047c53f0ce2066430f405580460154047810901f6026c0948683031206ec0ce8f8f03da0ae4049832705fe09d423f82730cd205cc0c88197175e13a412f825d0c4a1d7c2e08e95004e1c3c14284450402186c370862f10c904a60848a730aea1a0c0c481bb033a3e3c0f682b901260c9c17f827508fe09cc33481730322065c5d7825f04ba17041008027167a3b4c14286e10dc61114087876d016e164407681e28137008c07d808f021204a404d85751e420f3c1e884e30dc21dac265859102e614bc0ba89fd06fe274a094c023011e03ec0848129035e072450941cb84161db490641c98aea39a41bf8ec9021e05cc3b581750b2214bc4ea41af8aea07b41474129942247a44f340fb8046015404781290212264c15c81bb033a1a0c0c48f8f01260c9c17f847f04ea09cc33484e90322065c129825f04ba170431290990ebe2cf476980271d2a111414280b70c3603ec3178985130e08944c5419d802a162c35941898a6e19b434641298046023c0848993004604a20bdc4c103d104a62ba809305fe09cc12a812912ee0dfc4b94129879e1cc439b85c712ed0426113812903da0bfc0bd857502123df479083d109c61b843b58203218e164c05c852f093a1e140af41098aea0bfc0f68f7d229a0bbc4728189223e3f0c4878109122906262ba81ed0872242c3b5876d0a5e1c0c08786e3122a083410184bb202905ee0f6891d13ca06ac1c28ed4825304a44cb88dd242a25ca094c97111b605ec4ca408f80aa14dc3388c3b00aa04a40474175812a401c1304129833214dc0c491f8811f01540118129011e058c38081a682c73df449088f1154e24220b0c977046e2372047c08f11b9055e0b9920f131104a6011806b132503960cb83f6813727948f48a0e811f25dc1c0899680d7247401e8a0e80ab008c009805514da018c29f806b131e024c7cf817300ef132c10586e309f6123a035c98f141647a44f04063844e018c0d0896f047a236202ac02300260154536898f14463e44538405580aa04ec53682870a21018e7be891880ab29b450580550a7e15d44c78ec91cd205cc087876b218e164c297849d14a60254803843080ab01540d9897480ab0154544891880ab23641c08990807b0e0c76c402380c6023c0118013013601dc2ba805501ca055c01e81b700d60bcc12c84f923a901ae4f682f30d06475427c852f025e28643028a1e807b15d40948209007a3e4c475832d00d504a647c89c7039645fa072c575013614dc0ce81b7116207bc104877302e616440f2852f013222fa02ac09b01ca04a40b0910b09ae01545004161813603940948671064e058a094c6710a6e0d740ba816081cb026c0728129221622b2094c671064e04a20cec8b11f26223a072c09b0ce214dc1ae80e502eb06dc0cc851b09ae14cc88483bd1dad055e0ab8575138e0dfc3a991db017a05cc39b8a1d1d3a3ca43bc8a1882c308dc0ab88f8825322b4072c237111d01de011808f00c6231c51381ef0d2a0bcc78f84990e621ccc31786330e521b8c5338f3f1786060c52e82fb0c5612cc326406b85e601da031c1f7011e008c2c680130136133429b80e5025206dc031816102ea067434183c11ed21acc035419d82c20bcc2ba8f1f23aa1cc439b84f91e023ca4351812f1ede18bc50286f5140105d60b081b70a6e13340fb858d0f8622b434183c11ed201ae1bb852500d607f2031c1f700c606742ba84cd035e1d4c8c6837f23b605cc34780bd0e6e3ca43bc8593095205d42be8f651d3a293a0d7c67d1032206c17981af025e) (q (ReplayFast.packedGroup 6 0x18bc319854d147e07e451c80c703fe05cc2788f2f062e15540c68eca86b7004c521801300c200f45258d9902fe3b743b686e31ef21dac7808efb06ab004c4fc40618026240201ec061002626941aa8257142e3b743b686e30ed63c042ba801303de0f2c01e8201242214b21aacedd0eda1b8c009803d142d018600989a50aea23d448180610e5a40ac8fe4353959e292a189c3130d4d0d3e32f8173062d01561f080548383066c0e0409b8d36026a18bc00b06b50c26005835484fb002c1a9425180160efa104c00b0775080e237830883e3002c3d741db80163d4a072d06f07dd0156072805480c715cc031412b801604aa0e7c1bb0b1d05e67c7831682eb134c38241618082076a0abc223235102fe3408160807f146401f408d84a242b203bc581044607bc0db85750b221db43718507040100f61e585be801716842e9800b00ee0edc0c1803d0a7215148bc403d80ee0edc0c1800b00261fcc3f8803d240a226c17a83d10e6e3ca47318f6f0b8e259203bc00b002600f42c3894700ee14e477481f11e0615c44a1910b12c901de0058013128e00f403b85a5113501de0058f1f02ae1cc427c8f868017002c05f83b70306254c4c0857503da01dc10488ba80ef02fc4a9800b130200f40f6857510a20edc0c1807702e605d451a852f0b222f143b689f90dc602348948a38817f002c4a98a171f222602030c695071d002e01e800b076e36640c18851109a254c4fc92050cfa22ec06085750176398c7b7806081771dac3b68f010dc6484c34f400b942e002c01e8851109a254c4fc9205117607bc2ba83f504f614a4030ca3909ae290a005c03d036e160c13e910b109e212c4a98a171176290c2ba869503de131c7318ef904061d0c3b5876f040202fc05d87291e021cbc0b98179039e0e54350869f21da0f6c80282e905ce1414280800b00e6018201ec3bd00262354298823712860d3c29c81ab0f260f4412b8965007a398a1a7c3bd0026235411b8943069e095c0c180130a6208dc4a18d9902ae226c17e858712ca15c473191d50ed63c0412490ed0d420b7413a854b0c5e0b8c04b90dd097604048ba912f07f60adc65243f59f8a3e321dec90112a60ef47be8980877b0ef44fc867d1202128c50b83b703ee060c4a9884d10a23b743b5876d1e021b8c34f86a30a9a18cc1fa91290a96290c12d8a3889470ef44fc8901159e254a1dec3bd03060edc48084a30b5f095c52144a3942e1a544a985751df216d21dec34f1202254c4c081ed094616ba1a7c293077906ce31580dd09821112046c6030d0606ec1eb83150a7e0d3c260910b1f1e14fc7cf8175011a06ca1a7c34f18750ef66cc83bc83eb06dc89881f4843f06dc10f8ec08c073c3c1a790e48b3b27dc009894089473a947cd41f98a6e13340fb858d0afa07e425141b3828604e47ac859d036517d6496801313050ece1d991088bdf197c61d45ed85260ef22f4c3d10a8b1cc4790810f1e0215142a18b1e8ba7292c009896a8b130bbc2c445c789ae257a2c0c5290b01171611c905b0f1d16fe2da800e8b7b254c7be85388b6b07bc3f045af83da132c3f0912902e6290c9078a3882af004c78f82f30e6e475479485710ae6466c4b2895f02ae25622d0ca470b33004c4b34589a2f2475439885450a861dea2c3c695128d15ee341854f83760de22a5c9630a8f004c51f45399302004c495452d94763e344f9451187920ed227dc26706f113d644e8013112513ce4be8013124913be4e79195120113b61f5847689c334f462c812118150f965218a3507ca28e218ec31d0769135607887311e3d131620f8b7d035d10e621c84c4893f127c25584a1145d132609891bc898b392c618841d1c890f7e0de8ffc83370f7c1f0819a85432cdc5c082a1154500ce0198b80893f28cc24f8a3c896b04cc25a436d86da1c4225ac069042a42821c6c215020d046e08d838d18490fe61fc901e851b089c6b7411785260a3208ac1170229129e0a19088893302a4159905c871b0e34705448f883a45b4172448b883e104a1bbcde921a2320214dc377053512260a18d6e81c30a4c070438782da0e1a243cc0918ae048c6b544578a6e14ec76144498aae3fba222c5592031110e0db8220843b08ac10e4441845219e2190d0a3064110e621c8e47083e30ba21cc419083630ca1f4c3e91ca110ae60a8c35053a307a1fbc3f71b4e0cb466a43f786560cdc6714393872639321f4cdb7053a37aa1eacc9f053a328a120c4cd04810f0e7268db5054e32021c9cde9053a36d208ac11518e10e3608e8ca6847f3b2c11f8ec285170a4c14543818b1a41121becfb904410dde1bb8ca305b232821bbc2db09890d7632c81ea82370d74618811f17e9034613785ed1f750336066800301a100ce0198aa2822f046c5f7811717e9046e08d812118890db62d082dd05b632d20cec19d1add0d0e20e834286bb049c08d8cae86b30acc746434d842a1c8a1a4c06902150d0e01885c900ca424488d4329a4524682186c037024a114475d80d08613176c7fa41818a5a0602182c67d19d50ae62e4911a851f185c34e4287801235fa142c1ad039a119c0398c3d146d09fe009889d018625fa12cc0091add091e1508cfc813b35bc04e8cfc847b2a4454342098182082410142338026030406388b481f7039407d421fa1c2087a112c3350676) (ReplayFast.packedGroup 6 0xb4e0e690a6859f07347dc429f839a44aa142c1cd1e8d096e0e6825a8503073459e427b839a3b4a13bc1cd1d2109260e6866a832707340c9423b839a3a52118c1cd0f1d08060e685c0804f073401341ff812609ca0fcc1cd09d907d64bf8013124d005600a81f5066e12e20facd65067a33ea03ac1f5080a01d20faccc119860cac65c4015802a333a0f7c5d9230507a60f48c7b066631ca0f4c32b067231da0f3c1e71bc60cac6ec41e786720ccc6e941e3866a35920f0c4e70afd077e0ef884c8303398c79c818083bf004c3f841db847208d4840907f0305073e16786ab0305073642880130fe5072e14f82d3030506f60048d6f1a52077c69d41ad85aa432c0c1419b8a8a0f3a0ccc6952319065e254803d0a8615041ab85011fb5065621184270a49062634385b306f60de41cb909e830f00340fe4015802a330a0bfc33319f505e60a881390336429a0aad0d918821aaa03bc34700ed04be75983ae825b05b41a541198cd216ea084c52b069e404a063c0c7128d04162d98681079902fe05f8fba8207022c2064087810e079a07ac31702da0c22073c10f09b20832063c96b128624e41cd88d4818725ac49588d506ce250a05dc1990ce20ecc0354077868a072c278407599f20cb467d4055854a382a00ac3391971003e312809b02a90036009884d0026292c02a8015001e15d4009800d03ee01d403b80c700e627e4428867d04b628e47b780c3017501ce2c68b0700e5031e0098a4280ef15d400985291cc61dac3b68f010dc617ec4e781870f120d0426f865f134a0f8c03b89f90cfa1a7c2a68f6703fe04b451c4077a1ca003a03ac0550aea004c01e8a3e80e714fc0db8f69025e04140818027032e4802037c1b72045015600780130b4a22ea00ac0150026292c00781b700aa0664884806a80ab00346cc800f062a15d40098a4313f2398c2cf867d007a1a8c3b6869f147e18bc3a4854900aa39ec82683e5046228e202ac85100a9003600681f880ab14fc0db810502061c9c013403d81ea01d200ac013001e22ec29f81e91ed900360078013002a003480481ad0332076a006c07300de005403b800d03de003c0db858d04f6031c266853d007a004c0bf805513e63bb451d4055897a15f41f684eb00aa19a408c407383de01dc13d800f001a14f42c68015099a06dc88a8013160e1a0c61486691472173407d406f802a01dc00681ef001e066474e827b01dd0056009800d03de15d42c18a431496131c73186950ed63c0439786a121da10d4317818d147d003600a800d00de14bc0098575031227e47768a4a80df004c4f881cd1395003603b868300de07bc00a827b001a15d425780e71db601ca037c01314690056006800f0aea004c00a87bd108214bc073876d0bf608d411d806b0256211200ac00f002a01ae0cc86710a36135c7658316802b004c037800d03de01ac00985810aea16443b685fb002a004c007853f01de1e8c2f78e8481df004c51c401580260054037ca4b002616042ba85910ed63c047c689f8802b003c00985810aea00542c8876b0eaa16345838109087612cc249806f042a413424a86370a1a19ac61d406f802616042ba85910eda1b8c03b8407134a18ac259843b0b1a003c58381e3001606dc29f868306f601bc393824905f603ba084c01300ee292c51a8109147d01de00680131175005600985810aea005403b882307ea215203bc00f0a7e0e2c0bc4015801a0e2c00781b70b1a004c0f18015087640dc2598077032a2c1c01386d9215d01de13b800e802b005400581b71e2a3ed434190e5032a30e41a8808706f207d413483490992420a006c00f091a003c111807709ba003400a81b703c2059c0de87e91f3907367768a36837b004c80481ad90263bb44294077801e004c03b40738aea164c3b7874b001e14fc0db858d0026079403981ad0482100c51a8a390a5e10841f186cc835b15d42c9876d0dc607bc100801300d6061c4e7418993a20fd44dc417f80261b544114179878a087a0b3c1b704463c342c681cf160e05e2077c5c5059d00f63408fb2801f00f4007822b1cce03ba0aac24d0b8101863008ea70501003e007803d802600f403085311dba1dbc79b86b713f101f6204807d1fa1003e03080ef1ed2399c0768141020204e40098a4b1dba1db42fd85750026151c0318633064a12940aa800f14723fcc51a41558026062451a83e3085903be0308013007a03bc50b403d807a031e00989ce801b12ec0638521037a0032063c1011e1a059a03ec53b1f0900f606382fd0456399c030803d002605544fd88bd00fa0d6c5224155818e0bf411580611dba1dbc79b876b0e3614c401e817f035a19f412482fb04de09d412a807306d60734180815482ff399c1aa407d9dba1dbc79b876d0bf614c4009807d02fe062432f83e305090bf601e80c71b32018417e835b8ce214dc29942fd85fa3b743b78f370a62004c1aa81ad06b6290a1a9c1390455074676581d0818f004c03080c706a6285a1adc24902fe3d1413a435380260d4c4fc40c780c2031c0fcc013142d031e0098a4b0d2a07bc76e876f1e6e1dac78085750b06004c7c5850509fa1a84876872f0c5e28fc21a83e7031a22ec51a846702fe16ba01ec03d00262694030835b149614dc3388edd0eda1b8c3b58f011b3215d4009884d10a227e433e86a30d3e)))) (q (q (ReplayFast.packedGroup 6 0x17c06741899c7e0cac7144179929a24a409ac1350b31010e8c383788053010c0148252826b04d40bc853f0376004c128896b0bd21354271889b0ed611fc0498e631876259427483bf210a257c2278958826b04d4009894282f316640bc801311a905e603f853103560e148364135802601fc1bf8135033625aa09ac07f06fe06c4009830512d1032e2ef8bc923460652063c4c307e501fe005807f139d020e00583d90312105203fc00b002f004c49c4011846a1634260801100fe0be41a783bf0366082c06e81350bc6056400b81790106025c16784d3047e3b0c0c1857d1d16032c17e824080ff0bfc0c380c6802f130411a8017003a035405e81f902b215f403f40c78022094406389530326251c1ca827905de373a0c9c9531ed248240f940c7802208d4063822303263da410cc1870427254c0f9c1a712cd031e260815b01aa031a0c9c011032603542f6828906d9064e2608235002204d40ac815b0c9a177431182fd032610fc1cd8e82834f25ac4a1823711a9064e1d08083046a0b3c0bc8231078a0c4427d41358092010c0ac40c787be0ee203fc0971d85004607c807f069e074c00880c7042a04fc2388212818f03e403f834f002211c431185dd0afa155c260823505fe057c021826705a6094c063863d05fa0a54122850d0be2080203fc0110afa01fc1288135026604fc89381cb1d860e3c2d64135802215f4260813508da3b0c17f83f2826b130403f825108ee04d4326838f04b101fe008857d01f203f411a83bf00a2178c761802707ba0ebc380822303423b9c8c18c2880ef0824158831c8023004417f810101f21304326807700fe18ec2d385eb0d0205ec2b18193077a0eec23b4193846a0efc1258457068105ee260817b077a11ca03fc0f901fa184c308819280ef040407c80fd046a163400583dd049e0e3c01381cb09a607cc0d38e8b21f618ea008c2ff020203e407e80ed046a163422385dd069e074c00885090a1a143c29385370a7e14ec22b82190016093c01381f3018e18f403f807708be069c5f882730d1e088412f83030026003447f8a3d146627dc52486d114810c0e18982ef06ba0e8c1c188d7119a233c469830311a10e8e2ce893b128a24fc181893c86bb37f4700848f184508860f9800b0c460d3c2c682850442448c189c94f12a225244a6830312a90886009800d142a28f452491fb21d901de17f84c1046a11d40af856904ce01da03fc133042a01fa10cc0f9069e074c26082c90742010c0af82150427094403fce0718fa0a5c6f240778be20914192401181f20d3c31185dd01fa130411a80770326116c03f801100860b4c1298295018f0d442fb8ee6802303f411a807701f208641a78623022e040426082ff0b1a031c0c985630ad6117c00840c7846a01dc07c8219069e188c08b810109820bfc2c685530ab211c4008c15f0446084c10a825107620044013824f044210cc23d8187018d088619284150cfe1492008c34f0bba08d42c6801104a609cc219826306260c920c9c58d074608d4013833503250866260858d213219d41f8846b08b6144c8464077846a01dc33a870108160c9432a8c2880ef130410c856905fe08d42c680770a42148c16780d501f20564741826704420a3e31e85f084430d3c2ee856d0ad2155c3118235050a0a2a03bc34f0bba15a411a807706ba18f41f34077898208642b685690aca155c17f858d0b6610cc03b80d501f202dc11083a9051d08662b485570092064e028847480ef15b42b48557046a094c013827300ee3b0c80790d5034e086203bc235032601dc773435d864a10541ae43eb8b9210742d143e5a2860d2a149c15b172205620c2c53f0c3d01fe149807e830706140c14155852605520a9c1530305003e0078182868f0d1c0c1417b82f6060a0e8c1d1030506ce0d9818287c30a4c267401f8526007a1edc2931fd1026e04d81828417082c0c140818102060a0aec15d030503fe07f81828047008c0c14025804a060a0e9c29303a5071614981c4855f0a4c15743d1852641720fdc29303f5069e14981a6845b0a4c11642d585aa060a1e7c2930b850f2e1499168877f1d7c0c1437585260dd202ec29300b900b6149802c877b0a4c75943bb852641021dbc2930f590ece34c8182875f447c0c143a18526406a1cdc2930ee90a061408182872b0a4c70d438f85263aa21c0d0dd03050df6149902886f70a4c5dd436785262eba1adc29307410d5e1498e8c86ab0a4c73f42c7858e060a125c24b0305094e149825285830b040c142bb8576060a165c2cb03050b16162818285670acc0c142b5856a060a15ec2bd03050afe15f818281bf037c0c142b7856e060a158c2b103050aa61548182855b0ab40c142ab8556060a144c29305110bee17d8182869f18ac0c1434b852618b2074c29301d10b5e16b818285a30b440c1424d849a060a166c2cd03050946149825085f30be40c140d381a6060a06cc0d903050a0e141818281bb03740c1429585fa1a32097c00517020a5459b407f80fe04ba0f3c1e71b0a364c1978d86839b39346da82a31c1501be0e6806e801f07340074347839a472a1a2c1cd217d087e0e6821e868307341c0433d839a0df2040c1cd010103ee0e680fa804707340114025839a009219ac1cd07d50c960e685cc85fb073479a42d5839a18920abc1cd02ad) (q (ReplayFast.packedGroup 6 0x32a419583391aae1edc710404f86720cac01b87b5006a37ec1958339013e0ba471586451c6100d601a85d121ee1bec362806100ee03ac02780130d5232a203bc1211aae0654615404f8ba243dc37d86c5006a03ac00980cd1aae3884229804f1c5501862e890f70df61b1401a811301d6004c06686a91aae114c65481411c55000e39e806306560ce435782bf056a0a440f3800300c20b6c65481331aad01861b082db1951000e39e806304121cf422380370f6a0ad40f386010ba20e2c31080610f16000c37b858480c7094439e405983d2016201dc10f0ed61bb43ab902d09ee3c5a011c0131cd21ba437180230dd61c7433e81b10016018c01d84ee80c701fc73486e90dc6008c33e86eb0e3a06c41b2833106d209540098173044a05f44808019030a36cc11482bb03fd00ee03f8173065a0dac00c8255030a08a417c81fe8047004c2658a46803301fc00c802312a607f4480817d1dba458c29c4023802604d449540198032008c031868905f609bc29f84d3036a01fc78a816d00ee10cc8f6839102e639cc90e801d0cbe00940ba852504120e2c03c82b52112111c259864d1d3601ec0d5803b0f12168203dcd071a02173c67a80610146322a03cc2fb004a0b441eb8fba80ef2bf4585832b1611018e0118019036a3c540c8816b02da39cc133800b2322195432980770a9e0f22011c0190046018c17d800b03be02042c5853f010e0094162834704de09d485d80912112038c05582090936026c77291df0ed2078433682848047006429f808705f6077c03d82c5056a0d1c1378ac504ea42ec04886890016006403c853f004606ec55d83d880f70064031c53f010e0bec01281df00c609d41688091004e0a0c1044063803214fc125820900461a0c0dd902704ce010a011c00b21d2006429f808703be009c104828304f60bec01281530792018c1da80ed014a02c411d82d10d02008c0408493081e18e424e81eb0be206a4910855f0792002c0b9847d0892058403d8083026a138427a408392a22554491894b0c3a225a03dc1fd045e165413f402380460432031c2fb02a614fc043800b03be01fc10491a304f60a0c1da855f0ad202dc162826f00ea09d40eb90b0804714fc04382fb03be487404980230352057433180ed093a01ec4a981fd0b2a152c031898280f7004c09a896702f217d4031c06303e901e62ad85130a2e3c540b08e72803308a4113853f00320e240dd868305f2024c08981c7004a002c139827504ba0ac416285e1234608241c580830a4a09842a8855d072205ec0b780c901a20504320807b00f2060c5c682dd17d1060e3618b8705ba2f6a0b7cbe316ea2f5c3618aae81a32f7c5ea8b710d862ab2064c58b151613cc09a849f1459020e17c800b010619041498e9b09224264088801d08f9020e28c82f9004a19341c084c30105006611482f9044e024c29f800b03fe09d415885e10412006429081b503aa06e413090e903be0be413a824b04f60f2413183b5020a43ec2ab81831e750066005822704520be40498275049640148d58371056207fc29f81df0412006423e81a5210a19a40648433001e1a241ec40c98abe1584288401980160be40498275200a17840ff853f00320644082826280f72a4c5598aab15420d0c53b407996f22db403d8a7e804b002c01b8025019201e40c490e902de0344113847f0451034601b802500160624874816f03be195c16a81ef0a6e07c415b82c7058203441378307086506260ef8037004a195c16a82c705821da2064c037004a195c0ef82d5058e0b043b48370804b01e401b82c70582077c01291d9044e01fc0058275070e005203cc187019200dc16382c103be0824077818900f20c6c0e1819f05a901e6104858d00160c8c0f9826f043606dc01081dd00f1062610480c901de399c75181f281df061c4a940c9806e02fe1cb820880b3319c1978c6c806f18f406480bf069e0adc16382cb00fe03bc63181e71b220dcc6c580370c8e363402c8d8e81df0b1c16580c9036631ac05f834f1b5601fc6d8832f1b860dcc6de8189056e191c6df8dc10326114407741b385ba06220cac1d90455064e0c98d8b05ba36f20c4c0c9017e0d3c16382cb058201fc63286470c7a36746cf8da105220dcc6cd803700b3114402c40c9831206542e582b7058e0b2c160807f052207a40f3803521ee028437d86c50366044c0758013019106ce1638189058202fc00581df004a1a348ec8c290a6e3ebc13a4189832a02fc1a782b7058201fc1b986470c7a06240d9832b1c76376c16e8dfc836737dc71282dd1ba906262e582430dfa1d442fc85f30832179c0c441ab9a9e0cac6ae4195832a01fc0d583330582385c15b8df305ba18f472a41ab856e0b046fc8dd705ba18f47164195817e0d3c15b82cb058201fc1b98195065637e46eb81ab0c7e0b7471641959c0238e463c8ddf032a38f431f85aa8357389c63a8e231bf2065609280350bae114412180eb0df6004c36280cc832710642e4830c817f064c00581ab230a19540ca82b7058e0b0410481f7076a0f04005868b017d06ae0ca858d032607c416382c103be19a429b82d5035606dc24b41ab832a08640e191e1078208220cac07f032a089c1638074832b0b1c1608bd100fe08a403a419380fe0b1c357417f9aca05fc6a540cf806e26f426d87470d8e) (ReplayFast.packedGroup 6 0xd2c22f812f08e229ec023844b0402092432a8669028e0692026c229009900c6001804900620994032808506fa32c2042c0651712000c0768dca80cb000c0a48d6c8063000c1de8e470592394470680891c9602440428133028632c421c8c33006205c487780648123000c1648e511c1a0a6424c8dea8113000c1648e511c1a0a646f584990006052c6b640858006012412985a9018e06f202fc00304b101360018576806f19c432f804d006e174c29c89531136259c17a85e8806f000c11480131176030462b9227088e017c2bc85d30a72291c0a28ee920a21e244808a1713f205cc01b404d8ce2061c4a9889b12ce259417a85710e55010e001873d010900fe0018043007e013403fc1cf00eb0d5c326403f800601340218153008e01d45c4803e80eb000c0238b8906fa08ac0ca83e9072610ac07b81c7083e0474209404d800606b402681530612023404491d921ca19fc19083a51d4600840ca835b04e10136001804d00de054c8ec90e50cb501be0018088809b000c0ae4043800612740218099010d010e3258003039e02a41ed8152807f000c33c4035844e00441154025805e1312011c38f03910066641859b1c1900566b78d3b054a315a005c63d08220c92001c0230086089c128800300fe00540058cc71ae60cec6ad400b800601fc00a80bf02c2002c667832d1aad002e197833b1981000e0018023025a002c0018367002b010c00c400b80060094104800304a209340268023001606848d28015008614dc1d5402584a20ac200ac537016e0ed2001c02504a201bc021802304ea010400c807f00160054001831f064e068a012c02500fe01d41048397198e01fc19b8d5a804b0094104839719fd009603a807e802b00940058015006a266401f406f84a20bea021c02303be082412881f7004a01bc04881c30d06399c1e08f691f460f5c18c822b008604fc07c80fd05a2092c0134091830e01ce0d3895280df061c4b340438266034c06c833c807f0e7416840238046061c01f402384a205bc01f8539002627e41288023149500fe4a981350a72259c021803f03be01ba01fc043041207dc128802512a6077c01f80391e361cdc7948f6f233601cc4b080fb12b501ce094895f04b6258a01fc03f12a601cc03f4043807e254c03f85a512ca010c039c37f1285010e01c82f304d900fe87282090d063e8c00581df02ce06dc021839f007e17dc7b4831907ae14fc128802500e60d1404882fb04e901ce034833f214a079413482d0807f3da4341853f03ee06dc2c684cd048200fc03984e7037d05be00c90e482db0e3c32641619a96078c661405b80b61bfc6914035806a01fa0a3c16b0add00d6113800382fe00d40018d0a802b01fc113801480c3036403041458b7a291a06bc3ed02c9033e1718cb2806b0ce41978034814335a46b88c091ada34ec1a18c92813b08d411c81ce8103020413e80d08133192c32483c2811b08a404e408984560272042c30901a1020e05480e881030fdc87f403783764014187803704ce15ea01cc8bb0067004c44d40298d0614fc731876d0bf63ea4742400580521334002800b0bc6134428a8509079900162898509010610c401484cd215a178c11a856309a214542a9803304d600e413380050932020423c828f040100ce01484cd0a2614240418431215a08d42698033010a0d1c044816c8067026401485e309a2133433983510066020e04c8029084a145c04183511d1200a4266816f2159020e01484d308fa00a426690ad097e109428b8e8902d900ce01984cd215a158c28985530a12023415e8478800b133400280830802033a01cc5130a1212fc8814029805200e41a880998a2a30a201cc099007205842898509057a10bc0a29226813300a404c800b1701026601c8099000a00a400582350a26142416d8ac90fae10ba04cc161177d0216042828080731424289842f005209ac019c00b006500a628a850902f200a40a3817902f60ac4002802501ae00e404c8097045602820bdc1790132144c284817908522c340a8822a82f31424289842e81432a5458e8b1308aa02820a3c5130a12051c135842e828f144c284842f0a261424214814702c2489c1629011000a08d43eb8b81058a0b6c5644175800a033e5518297170102862668a9516262c9456f80a1019d058625e816082df12fc0b6c22b16190586289850908510316062823312bd03d60a980f502da057639e80d0806b00d46d24153862e0d8c068410da12e0d1413b40f787aa32ca062c233018a226a00bc01712690396234922681c7134c1a240d1802e273a064c3d30e621cdc7808f2920f23bea063c0a9022d00ee21b84a101ee00ec1078ef70a06121205ccf6906a6399a05bc1df053d02c60ef829480fb162c03e40ab80620faa051c2ff018d027e17f81fe80df088c037409ba0fe0b32043d0d905ad020e0028b8105322ee2040c2390b6216e430780e480f741fc32481ac80f300441d94077966e2ee41518b8080c700145dc829d166d018612582d680b330d461282a31829013e69d824718ad00de187827c801b22e40068896806b018c01a805900061cf415a81e7057e0a4416c8d8305b6327467c84b51b5100d639e8037017200d417d82d0806b000c39e8da907320822001c00300b21cf403180370f6a0cac19c86af006a37ec15581e7009e))) (q (q (ReplayFast.packedGroup 6 0xc61b40c1800632d205fc00318d102de00181ac815f000c60a40ab8006073a051c0031acd02460018b0c8113000c58740858006383203fc0031c1501b60018dc880d3000c640406580062fba030c003186101760018ca080b7000c60c4057800631c202ac003184901360018c448093000c6f440338006328a018c003183d00be0018bf48057000c02a8c808047000c64182a51c190036001836c800f000c61b8c3117de17fc0c54001800635bc0038001045200cc00640078006001c729864100450096001804901be0e3c0e740238006008c7078e4d024a321408f8cb3024e30d46b7834d1c85008e00180070c86394a003c025004609940038bdc804b000c6e680310006009400180071c9a013461a8e51083e38d402e802f00c2321401582e700b637b41af805680c3000c017802300ba013461a8e5101563924028837480bb000c0268c35005e001c7268023024604746428cb300920dd2026c26b004500be001802f1b9a00c4001802305520132017c003004600bc1328e0e805f000c017805d00020bb40e581071c8608546b7402f8006008c65982e91bda0aa4017405d8006008c15e8e0f05660182003c0030c96383c721800700ba000413980cf000612d41c681ca80bb000c3258e0f00ba018616e8dec80bb000c030805d1b990186133802280bb000c1758e43033a32ca02bce431c3a0e941bd403185c2383a011c0030062383c01180031ade1edc721404d85ce37b2023c04b06f900c600182ed010e008c02380031c8612d46b74023800632cc011802f85c6383a011c003004630d40188cb28047000c0178cb31b7200040119227088e013402e8e511c92172c2f3841d23ca0b92026c003196618bc0008e4d22ea047424088b700262262011c003055a008a017c0031b72021c017802180060082017c003196600bc61a803185d609a46e6402f800632cc7268c851ca2172c2f3841f065100961758cb280470ba46f640218c96021a000c00300023942003c0031add000600182ff000e021c2448003004232cc17f8007010e073c0548e0f000230d4011807506ae130c72983431c923fd42d481168047000c0108cb300ae001c6dc82ff1c1e044c0128e4d05c61904729402180060bfc0038031010d001e0018e51000600bc61a802105fe001c0e58e0f000209cc0268cb302b2130c765802300d1013617f838f06b60dec032864d1cce12ec87e402f8006008417f80070396383c1338dcd05be32cc1c7813d0c99008600182ff1c1e008461a82671b9a0b7c65981391add0086001824d05fe018470780010226008417b870b0efe01fc728402180060bfc0308001022638d400183dd01a209341c28e5100da104a003c0030226001c1ee802101a200bc61a8e35070a35bc0a58e4d09163942017c0030911001e0018007091230d2003c003000e01347244007800600bc17f80011d96130c003404d8006394417f8e0f010a04dc659864100990216001802f05fe001e707864d06ae37b416d8007196500be00182ff05de383a010c00305fe383c08982f70e161dfc01080d3049a01240008e51005e30d403fc5f900db000c20b841d07fa3922017c003094e35ba010c00305fe383c04e8001022636e40e78087015239442e5806d01d600bc61a809305a604c425383df004101b60018e5105fe073c04380a91c1e00041f080e9000e30d40258cb306ae01a6724804d8686394a003c00305fe383c0008113009a0bdc38586f7000e36e404390bb186a06bc72840078006013417f8e0f02260bdc385877f00d200045df806d0272050461a8e4d000e3942036c00305fe383c08982f70e161dfc030800101460744724806d0c8204f47288e53186a107415c406d800632147268451145a1064728406980060bfc01881ca809b000c17f8001009a072c0e780490389013600182ff1c1e0e3c7298047009a0e3c1ad837b00ca399c010406585fe0504326404d80060e3c72980af05fe383c1708dcd06b60dec03485e5022212ec3264031826635ba000c003000200c417f80868063000c00083b309820bfc03f40018006004401882f907ba383c00080208063000c0188c350022111c08982ff1c1e013401081c70002013c724875d1ca1013e260823505fe036c06a804f09ae3b0a027c5ad171e3af4884818f0f0d013600182ff006213040e580230c9900c600880930041000600181c7098239342238113006203746428093186a394420f80010d761af4360870d019a004c17b404785c23732018c003038e111c08983bd012639248938c350eba00c2010c0030519002e00183670016026c30786470bb20d2c1508b6900420e44314804709ce07ea023c36704ea000c1b3800b0136191c02383cb03a6056c0ec90ce8043008400183670016026c30786470bb20d2c1508b6909d2139c31481fa80430d9c0108275008f000c1b3800b032a013a010c00306ce002c04d860f0042025486781168043000c1b3800b0136183c2ec834b07964182005c00315360d9c53d812f010a019403685b70bb20d2c02386890d1641f40058089004e0cd40528037009a228c01083c1036e42c414d408980060d9c0978a7b02d2125a005c5b70b66002a036c5b70b661764042834b08e2011c5f88e5d02d6009c344868b001701b400540858c16188c0f082ae80cb000c54d83670bb2) (ReplayFast.packedGroup 6 0x474008400b800a002c913801585fe0012004c649000b00240028015009611bc1018401099a14d407480a70032147c28c8035005a139434640198012001400a846f244e080c20085350ce9005600c8003000a03940044005803e008c00a813d003a12f400292270011008e00e800500121194913401f800a0bc401c401d800a00e4004811b003a489c1be8025220e08b200ec009000a00e408d80a5027a00741e8811e803b001400e80390012046c052812707a2016200ec039023600240238132800b00740028018803b008c3268009003a007c0118003215a0ef429a80210c9a040c12b8ee080471304261801f801200640258ecb003d00660048003026e052c32080a08013008c00c80010066009c017813d0012449c015804301a900be013803f0859009e01180270986002600c802300120562013c019010e00147654019804e026c01780490a3a012409e80270032005401b841d00610126017803f8986008a018c065052e00c201bc0d5052e034a017c027013617740178003215a3b2c29a81310252008c0ac814d00ce3bc40af834b006e18342728c28806f02b41088110806b155c30583e4805f001400140278046191c0174023807200fc07d80230072041c01384b306920082011c049010e03ec0008039006a041c013802100460d2425b8036809300e401fc647004d00de09e8ecb002a107409080d4806b009c01986470001005602a8015010900ce02a82a500c900be0ac83cb001100860108272804f009c017807f0246015a017c127024201a2013c05500c20494032402185fe00e432580030c860bec0058271077a42b476590b70a6a10c408185210ec200bc01983cf0042009c08e80c0806700e411580fc805f01b406682e700920bac08580ce804f00e408e812300ba0134173804b20c600ca010c05b018e0bac017401f810602aa00ac41d01a10046091804c801319341c780fa800b00142ac85670ac215b4005801108de188c00481fb0135002600886230bb6118c00483bd08ae0bf4058863d0ce20924761840b151e099c2f84011801600140088445010e12f41de85e300a20ffc04380bb006a005200ec3570155004600580110156119403a4011877a0014232804b00160044326835900be050c02780348023029c070400b800a0044053804b001500463248011000900260048649046a08e400480b705fe007a008c64b0889002e17f80e0801302742378116800b002400284630bb6188c324811700160ef422b80b10ce209247618063012e2a3a005c0050012192400e807b0c92002a002c00900420ef4002813b0022130423084590ade12742f183bd025a185c22b806280230084004802705fe004407d816d0525009e01085e3077a002422b803701621a3421e851f08f215f476191f10baa09ac11580148043002407b80b7010e0bfc07183b70bbe008423c806f011a15f40db80370a7e1a2408280cb090619cc1fc82710516081413140218012008200ec0f9010e044c758400b87360eb40054009801211bc23282ff003a178c03a80aa803b002417f846d08de02f4013801d06aa02aa00ec46f001211b40138465077a115c2af856505fe02743268e8b016219c412490170bd619d2004c0270abe1594237846508da007411a83bd0bc600fc24c807704760204132826b006e178c1de804b01621a34745814d1d8601ac1be80088103157c2b2864d1d1641f40584077803a178c01f83bd0b62018e01b80b0801308ac00482871932347201fc457003b11bc025811508de00fc013804b1712018c27480e1007e0074052812f016a020433883a71d71018e2378027007e19542ef80370ce5009e237845d08ca012c236850b0112144c26984cd000a018c03b8239015200fc0139017011610c203bc08900ee001626680051d8501de237807702920242044c46f08ba11b42b7813b077a037c044813b077a037c02580db171203aa071c2ff007d000e001842d027901160b284b7081247c4022810d01c6085c0e040e382ca12dc20491f1008a058c07a913f01c601f207ac10d0d0603d41a28d1e81eb1a2417e85e301e9050635186a109f241e205ac4430439003605a800c827f08548988344827b28d4009895881e7004c07981350ed604e6078889a826b004c8cd889a81e714dc00981350ed6226c4ac80f31ede152c0bb895e826b219431784ff01da004c44d895901e639ec2a5413380fe015420d80d08087107406c402b854a021404384c31d96034401581330026010c4ab413380560a94042808709863b2c0688a2d0087107402a8151002900ae043844708a6010c859802b000104b6096864b01f502260a480888087115415280d08017020400580428007000c21c401580060052098c00302e904be00184408143000c05040198006006204ec003013903d600180f48103000c0404077800601da04cc003013104b600183768253000c2cb408d80060232031c00300c5046e001811a80b3000c02c4079800601e203dc00300f5047e00181cc822f000c0ed411580060552089c0030541041e001811481fb000c24340fb8006072a043c003010d03e60018b6881ef000c0a740eb8006269a06fc0031501026e001809a81bb000c7b040db80062ce206cc003190503560018c7e81a7000c6f340d180063822067c003195d03360018e4e818f)) (q (ReplayFast.packedGroup 5 0x65c2268fd31fca00e44af87b1027a3ca402991328003254c00285390006250c00081df000e00e4004895f05e601c446a81b71f62002c00b837f033203244a3852903ee096c4b2400b836e44c47398f1500820d12004c0070072000c4a18953000a14e400081df0ae63dbc25687770e421ce44a381f705e60f4c78e837f11aa005c29f821f1dfe44b409f4007800a14e400181df05fe055c03940058006250c0008953040e06c42e9867d1fbe1dac4b380c31cc62594047801706fe33aa001c0050a72000434185d312ce00244b285291cc612c43b5862f09fe03b400388d51e1e05cc3c480030c66197c2a58c290015001e00385d312a600044b380050a7200244b28e630ed613fc076876d0bf612c42b885290302005c18780ff027204ac17782ff17ee387c7618d43027a099c855400992a6174c4b380050a72002446a8257002e0e140cd40098a6e001429c85d312a600044b38c1701e5001e0028001078e028a002c00103be001c2a580450002399c4a98967027a001401c85fd0269001e4a980011cce174c2c390ed0f661ce478f8039000b169400340018002002429c896712a6174c0028943044600e429f81970a960bcc0db867d03be00343b5876d0eee3c043a485fb0e723e3477d86a307a6251c2a4862f06fe006c00b813d062a1c9c035834512ca41344af912f0212397c06283dc801b0004004853912ce174c1118039032e152c7318f6f233625944af80d70279002600282070792250c0d885d312a600044b382290e3e44d47ef876b1cc6259404f82551f0229d41bf8301002e03748ff4005800206ec004803908fe088c341800521ca30e41614005800206ec004803908fe05cc04982230a72259c00281df05fe027c872827504be197c1c883670f120efc4b2895f023200ec007854a801741348974009800a04f44b3919b0eee1ce478f8952800b00141148683000a14e400081bb03be259c004896500a618144af803b0a9500260008967012a00a41f19084800b00044b38223007206ec2e98683000a44fc0cb854a800b00044b382230072254c266830b12c900061098009044e08ac05c80011ed204042a589670ba611340024009844e08ac003c953128e23544b385310b120bfc46a8967000e174c03c895f089a152c080800d07cd001e4a989470ba614c43178fe30f621ecc79487390b2245e42b9800580f2257a001c5711f81000600080050c96000a000c00b000a00240008019016d00060058005002a00e40048001076e00643258643013200741538011000d007605f8123015d00661328020802300e4325864300420364034841f002204f40c683488023) (ReplayFast.packedGroup 3 0x80130ba6291c077853903da001401c8003027a14bc863876b05fe043c0738865041a18bc55880ed05d212ec8268a39095637441498a9b0c99000e0008013148e03bc29c85d31efa240400389f903761a0c0f68003218e1dac0878865041a2ac4076807c800700040098a4701de14e42e98f7d1202001c4fc81bb0d0607b427c8529047a000c52140078002004c52380ef0a72174c7be8901000a00e45e286610a5e2ac4059813c800b000400980ef0a7207b452385750ba60dbc01e861d01e240c409e854b14721dac37891070f6618bc0a040038c0a152a000c5d312ce000c03980010a96000c4a1867d03be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25347 : (runProg 6 (evenMask 217) (s25347,get4 s25347 0) p25347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h62 h64 h78 h84 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s25347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4248 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z5685 u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1782,(R Z6766 u16 16),Z1782,Z1782⟩,⟨(R u49 Z2688 49),(R (R Z7647 u92 92) u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z172,(R (R (R Z4703 u62 62) u112 112) u126 126),Z172,Z172⟩,⟨Z1067,Z5984,Z1067,Z1067⟩,⟨Z2006,(R Z7003 u30 30),Z2006,Z2006⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z335,(R (R (R Z5019 u62 62) u96 96) u126 126),Z335,Z335⟩,⟨Z1254,(R Z6240 u16 16),Z1254,Z1254⟩,⟨(R u43 Z2222 43),(R Z7300 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3517⟩,⟨⟨Z475,(R (R (R Z5275 u62 62) u96 96) u126 126),Z475,Z475⟩,⟨Z1416,(R Z6458 u30 30),Z1416,Z1416⟩,⟨Z2382,(R Z7393 u16 16),Z2382,Z2382⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4474 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z776,(R Z5738 u112 112),Z776,Z776⟩,⟨Z1859,Z6812,Z1859,Z1859⟩,⟨(R Z2757 u56 56),(R Z7710 u31 31),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4783 u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1107,Z6056,Z1107,Z1107⟩,⟨Z2051,(R Z7086 u30 30),Z2051,Z2051⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z365,(R (R (R Z5056 u62 62) u126 126) u127 127),Z365,Z365⟩,⟨Z1302,(R Z6282 u16 16),Z1302,Z1302⟩,⟨(R u107 Z2239 107),(R Z7318 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3579⟩,⟨⟨(R Z508 u78 78),(R (R Z5452 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1500,(R Z6542 u92 92),Z1500,Z1500⟩,⟨(R u49 Z2499 49),Z7431,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4554 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z905 u20 20),(R (R Z5774 u96 96) u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u109 Z1930 109),Z6871,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (R Z7760 u92 92) u116 116),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z261,(R (R Z4881 u62 62) u126 126),Z261,Z261⟩,⟨Z1136,Z6118,Z1136,Z1136⟩,⟨(R u120 Z2091 120),(R Z7177 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3373⟩,⟨⟨Z388,(R (R Z5133 u78 78) u112 112),Z388,Z388⟩,⟨Z1339,(R Z6330 u116 116),Z1339,Z1339⟩,⟨(R u45 Z2299 45),(R Z7337 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3635⟩,⟨⟨(R u107 Z556 107),(R Z5593 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1610,(R Z6602 u31 31),Z1610,Z1610⟩,⟨(R u113 Z2521 113),(R Z7480 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨Z113,(R Z4618 u127 127),Z113,Z113⟩,⟨(R u84 Z972 84),(R (R (R Z5837 u62 62) u126 126) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1980,(R Z6930 u16 16),Z1980,Z1980⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z294 u78 78),Z4960,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1155 23),(R Z6172 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2178,(R Z7238 u92 92),Z2178,Z2178⟩,Z3451⟩,⟨⟨Z406,(R (R Z5171 u78 78) u127 127),Z406,Z406⟩,⟨(R Z1381 u31 31),(R Z6410 u92 92),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2321 109),(R (R (R Z7357 u16 16) u92 92) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3722⟩,⟨⟨Z613,(R (R Z5641 u62 62) u126 126),Z613,Z613⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6664,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7593 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4350 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z746 u16 16),(R Z5693 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z6770 u16 16) u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),(R Z7653 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z176,(R (R (R Z4730 u62 62) u126 126) u127 127),Z176,Z176⟩,⟨(R Z1089 u87 87),(R Z6000 u31 31),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2021,(R Z7044 u30 30),Z2021,Z2021⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z348,(R (R Z5027 u62 62) u126 126),Z348,Z348⟩,⟨Z1276,(R Z6252 u16 16),Z1276,Z1276⟩,⟨(R u107 Z2226 107),(R Z7304 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3546⟩,⟨⟨Z480,(R Z5291 u127 127),Z480,Z480⟩,⟨(R (R Z1439 u20 20) u60 60),Z6468,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7414 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3811⟩⟩,⟨⟨⟨Z35,Z4492,Z35,Z35⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5746 u112 112) u127 127),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R Z1884 u116 116),Z6833,(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u120 Z2773 120),Z7720,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4837 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,(R Z6072 u31 31),Z1122,Z1122⟩,⟨Z2058,Z7126,Z2058,Z2058⟩,Z3318⟩,⟨⟨(R Z375 u16 16),(R Z5066 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,Z6296,Z1307,Z1307⟩,⟨(R u43 Z2243 43),(R (R Z7323 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3589⟩,⟨⟨Z512,(R (R Z5479 u62 62) u126 126),Z512,Z512⟩,⟨Z1506,(R Z6558 u92 92),Z1506,Z1506⟩,⟨(R u113 Z2507 113),(R Z7436 u31 31),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4570 u96 96) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),(R (R (R Z5782 u96 96) u112 112) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1947,(R Z6908 u30 30),Z1947,Z1947⟩,⟨(R u128 (R u120 Z2881 120) 128),(R Z7778 u30 30),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z268,(R (R Z4897 u112 112) u127 127),Z268,Z268⟩,⟨Z1140,(R Z6134 u30 30),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7182 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3392⟩,⟨⟨Z393,(R (R Z5148 u78 78) u96 96),Z393,Z393⟩,⟨Z1343,Z6350,Z1343,Z1343⟩,⟨(R u45 Z2309 45),(R Z7341 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3649⟩,⟨⟨Z579,(R Z5607 u127 127),Z579,Z579⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R Z6612 u31 31) u116 116),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2525 49),(R Z7533 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4644 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1021 84),(R (R Z5846 u112 112) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1985,(R Z6937 u30 30),Z1985,Z1985⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z298 u78 78),Z4985,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1164 23),Z6190,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2201,(R (R Z7249 u31 31) u92 92),Z2201,Z2201⟩,Z3462⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5186 u78 78) u112 112) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1385 u31 31),(R Z6420 u31 31),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2325 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3756⟩,⟨⟨(R Z617 u92 92),(R (R (R Z5652 u62 62) u126 126) u127 127),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1755,Z6692,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z7599 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z752,(R (R Z5701 u112 112) u127 127),Z752,Z752⟩,⟨(R u107 Z1828 107),(R Z6775 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),(R Z7657 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4750 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1094 u87 87),Z6016,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2041,(R Z7056 u16 16),Z2041,Z2041⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z352 u87 87),Z5036,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1283,(R (R Z6264 u16 16) u31 31),Z1283,Z1283⟩,⟨(R u107 Z2230 107),(R Z7309 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3555⟩,⟨⟨Z489,(R Z5302 u127 127),Z489,Z489⟩,⟨(R (R Z1488 u30 30) u31 31),(R Z6496 u92 92),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7420,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4508 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5755 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1888 u116 116),(R Z6850 u30 30),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u23 Z2802 23),Z7730,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4857 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1126,Z6088,Z1126,Z1126⟩,⟨Z2076,(R (R Z7140 u30 30) u116 116),Z2076,Z2076⟩,Z3325⟩,⟨⟨Z380,(R Z5096 u78 78),Z380,Z380⟩,⟨Z1315,Z6306,Z1315,Z1315⟩,⟨(R u43 Z2249 43),(R (R Z7327 u16 16) u116 116),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3614⟩,⟨⟨(R u43 Z531 43),(R (R Z5497 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1516,(R Z6574 u30 30),Z1516,Z1516⟩,⟨(R u113 Z2511 113),(R Z7450 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4584 u62 62) u96 96) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z924 84),(R Z5801 u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1956,(R Z6920 u16 16),Z1956,Z1956⟩,⟨(R u49 Z2911 49),(R (R Z7787 u30 30) u116 116),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z273,(R Z4915 u78 78),Z273,Z273⟩,⟨Z1144,Z6142,Z1144,Z1144⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7191,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3401⟩,⟨⟨Z397,(R (R (R Z5152 u78 78) u96 96) u112 112),Z397,Z397⟩,⟨Z1353,(R Z6368 u30 30),Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R Z7347 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3670⟩,⟨⟨(R Z590 u16 16),(R (R Z5616 u96 96) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z6620 u31 31),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2529 49),Z7572,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,(R Z4674 u112 112),Z139,Z139⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R Z5862 u62 62) u126 126) u127 127),(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1989,(R Z6973 u30 30),Z1989,Z1989⟩,(R u124 Z2988 124)⟩,⟨⟨(R u23 Z308 23),(R (R Z5000 u62 62) u126 126),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1204 23),Z6218,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2205,Z7272,Z2205,Z2205⟩,Z3467⟩,⟨⟨Z455,(R Z5242 u112 112),Z455,Z455⟩,⟨Z1400,Z6428,Z1400,Z1400⟩,⟨(R u45 Z2330 45),(R (R Z7367 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3761⟩,⟨⟨(R u45 Z634 45),(R Z5663 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1770,Z6725,Z1770,Z1770⟩,⟨(R Z2626 u116 116),(R Z7603 u30 30),(R Z2626 u116 116),(R Z2626 u116 116)⟩,(R (R (R Z4182 u62 62) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4462 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,(R (R Z5723 u62 62) u126 126),Z772,Z772⟩,⟨Z1849,(R Z6797 u30 30),Z1849,Z1849⟩,⟨(R u113 Z2726 113),(R (R Z7688 u30 30) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4761 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1099,Z6044,Z1099,Z1099⟩,⟨Z2047,(R Z7064 u16 16),Z2047,Z2047⟩,(R u109 Z3150 109)⟩,⟨⟨Z357,(R (R Z5045 u62 62) u126 126),Z357,Z357⟩,⟨Z1292,(R (R Z6274 u16 16) u116 116),Z1292,Z1292⟩,⟨(R u107 Z2235 107),(R Z7314 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3561⟩,⟨⟨Z501,(R Z5433 u96 96),Z501,Z501⟩,⟨Z1494,Z6510,Z1494,Z1494⟩,⟨(R u49 Z2491 49),(R Z7425 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4532,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,(R Z6857 u31 31),Z1913,Z1913⟩,⟨(R u120 Z2819 120),(R (R Z7749 u92 92) u116 116),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z247,(R (R Z4863 u96 96) u112 112),Z247,Z247⟩,⟨Z1131,Z6110,Z1131,Z1131⟩,⟨Z2082,(R Z7173 u16 16),Z2082,Z2082⟩,Z3351⟩,⟨⟨Z384,(R (R (R Z5125 u62 62) u78 78) u126 126),Z384,Z384⟩,⟨Z1322,(R Z6316 u30 30),Z1322,Z1322⟩,⟨(R u107 Z2272 107),(R (R Z7333 u16 16) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3619⟩,⟨⟨(R u107 Z547 107),(R Z5588 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6586 u30 30),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2515 113),(R Z7457 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u23 Z954 23),(R (R (R Z5816 u62 62) u126 126) u127 127),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1970,(R (R Z6924 u16 16) u31 31),Z1970,Z1970⟩,(R u113 Z2930 113)⟩,⟨⟨Z285,Z4931,Z285,Z285⟩,⟨(R u23 Z1149 23),Z6156,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2174,(R Z7217 u92 92),Z2174,Z2174⟩,Z3418⟩,⟨⟨Z402,(R (R (R Z5163 u62 62) u78 78) u126 126),Z402,Z402⟩,⟨(R Z1357 u92 92),Z6394,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2317 109),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3708⟩,⟨⟨Z602,(R (R Z5630 u62 62) u126 126),Z602,Z602⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6642,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),Z7586,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4690 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1044 23),Z5958,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1993,(R (R Z6996 u92 92) u116 116),Z1993,Z1993⟩,(R u43 Z3015 43)⟩,⟨⟨Z328,(R (R Z5010 u62 62) u126 126),Z328,Z328⟩,⟨(R u84 Z1239 84),(R Z6234 u16 16),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u43 Z2213 43),(R Z7296 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3493⟩,⟨⟨Z466,(R Z5257 u127 127),Z466,Z466⟩,⟨(R Z1410 u92 92),Z6436,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2336 45),(R Z7386 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3765⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5670 u62 62) u96 96) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1778,(R Z6748 u16 16),Z1778,Z1778⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z7638 u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4252 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z5686 u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,(R Z6767 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2693 49),(R Z7648 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u84 Z173 84),(R (R (R Z4704 u62 62) u112 112) u126 126),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1076,(R Z5990 u92 92),Z1076,Z1076⟩,⟨Z2017,(R (R Z7004 u30 30) u116 116),Z2017,Z2017⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z341,(R (R Z5020 u96 96) u127 127),Z341,Z341⟩,⟨Z1255,(R Z6242 u16 16),Z1255,Z1255⟩,⟨(R u43 Z2223 43),(R Z7301 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3521⟩,⟨⟨Z476,(R (R Z5276 u96 96) u127 127),Z476,Z476⟩,⟨Z1419,(R Z6460 u30 30),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7400,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4476 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R (R Z5741 u62 62) u126 126),Z808,Z808⟩,⟨Z1867,(R Z6819 u92 92),Z1867,Z1867⟩,⟨(R u120 Z2763 120),(R Z7713 u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4800,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1108,(R Z6066 u30 30),Z1108,Z1108⟩,⟨Z2053,(R Z7098 u30 30),Z2053,Z2053⟩,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z366,(R (R Z5063 u78 78) u96 96),Z366,Z366⟩,⟨Z1304,(R Z6284 u16 16),Z1304,Z1304⟩,⟨(R u107 Z2240 107),(R Z7320 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3581⟩,⟨⟨Z509,(R (R Z5462 u62 62) u126 126),Z509,Z509⟩,⟨Z1501,(R Z6546 u92 92),Z1501,Z1501⟩,⟨(R u49 Z2502 49),Z7432,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4556 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z906 u20 20),(R (R (R Z5777 u62 62) u96 96) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1931 109),Z6872,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u128 (R u120 Z2875 120) 128),(R (R Z7772 u30 30) u31 31),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z262,(R (R Z4887 u62 62) u126 126),Z262,Z262⟩,⟨Z1137,Z6120,Z1137,Z1137⟩,⟨(R u120 Z2094 120),(R (R Z7178 u16 16) u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3375⟩,⟨⟨Z390,(R (R (R Z5136 u62 62) u78 78) u126 126),Z390,Z390⟩,⟨Z1340,Z6334,Z1340,Z1340⟩,⟨(R u45 Z2300 45),(R (R Z7338 u16 16) u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3637⟩,⟨⟨(R u107 Z557 107),(R (R Z5596 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6604 u31 31),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2522,Z7486,Z2522,Z2522⟩,(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4620 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u87 87),(R (R Z5841 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1981,Z6933,Z1981,Z1981⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z295 u78 78),(R (R Z4964 u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1158 23),Z6174,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2197,(R Z7239 u30 30),Z2197,Z2197⟩,Z3452⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1382 u31 31),(R Z6414 u30 30),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2322 109),(R (R Z7358 u16 16) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3733⟩,⟨⟨(R Z614 u92 92),(R Z5642 u127 127),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1731,(R Z6676 u116 116),Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z7595 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4362 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z5696 u62 62) u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u107 Z1818 107),(R (R Z6771 u16 16) u31 31),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),(R Z7654 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R Z4732 u62 62) u126 126) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1090 u87 87),Z6004,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2022,(R Z7053 u16 16),Z2022,Z2022⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R Z349 u87 87),(R Z5028 u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1278,(R (R Z6256 u16 16) u92 92),Z1278,Z1278⟩,⟨(R u107 Z2227 107),(R Z7305 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3547⟩,⟨⟨Z483,(R (R Z5296 u62 62) u126 126),Z483,Z483⟩,⟨Z1466,Z6472,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7416,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4494 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z5752 u62 62) u126 126) u127 127),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1885,Z6837,Z1885,Z1885⟩,⟨(R u120 Z2776 120),Z7721,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1123,Z6076,Z1123,Z1123⟩,⟨Z2060,(R (R Z7128 u30 30) u92 92),Z2060,Z2060⟩,Z3321⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5071 u62 62) u78 78) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1309,Z6298,Z1309,Z1309⟩,⟨(R u43 Z2244 43),(R (R Z7324 u16 16) u31 31),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3591⟩,⟨⟨(R u43 Z519 43),Z5482,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1507,(R Z6562 u92 92),Z1507,Z1507⟩,⟨(R u113 Z2508 113),Z7441,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4581 u62 62) u96 96) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z921 84),(R (R (R (R Z5788 u62 62) u96 96) u126 126) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1949,(R Z6917 u16 16),Z1949,Z1949⟩,⟨(R u128 (R u120 Z2886 120) 128),(R (R Z7782 u30 30) u116 116),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨Z270,(R (R (R Z4903 u62 62) u126 126) u127 127),Z270,Z270⟩,⟨Z1141,(R Z6136 u30 30),Z1141,Z1141⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7183 u16 16) u116 116),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3393⟩,⟨⟨Z394,(R (R Z5149 u78 78) u96 96),Z394,Z394⟩,⟨Z1350,Z6352,Z1350,Z1350⟩,⟨(R u45 Z2310 45),(R (R Z7343 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3654⟩,⟨⟨(R Z586 u16 16),(R Z5608 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z6614 u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u49 Z2526 49),(R (R Z7534 u30 30) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4646 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1027 84),(R (R (R Z5852 u62 62) u126 126) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1986,Z6943,Z1986,Z1986⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z299 u78 78),(R (R Z4989 u62 62) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1167 23),(R Z6194 u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2202,(R Z7255 u92 92),Z2202,Z2202⟩,Z3463⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5192 u62 62) u78 78) u126 126) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1386 u31 31),Z6422,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2326 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3758⟩,⟨⟨Z618,Z5657,Z618,Z618⟩,⟨Z1756,Z6702,Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R (R Z7600 u30 30) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4430 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z755,(R (R (R Z5707 u62 62) u126 126) u127 127),Z755,Z755⟩,⟨(R u107 Z1830 107),(R Z6777 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2719 113),(R Z7658 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4751 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,Z6032,Z1095,Z1095⟩,⟨Z2043,(R (R Z7059 u16 16) u30 30),Z2043,Z2043⟩,(R u45 Z3119 45)⟩,⟨⟨Z353,(R (R Z5040 u62 62) u126 126),Z353,Z353⟩,⟨Z1284,(R Z6266 u16 16),Z1284,Z1284⟩,⟨(R u107 Z2232 107),(R (R Z7310 u16 16) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3557⟩,⟨⟨Z495,(R (R (R Z5305 u62 62) u112 112) u126 126),Z495,Z495⟩,⟨(R (R Z1489 u30 30) u31 31),(R Z6498 u30 30),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7421,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4510 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5756 u96 96) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1889 u116 116),(R (R Z6851 u30 30) u116 116),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u23 Z2807 23),(R (R (R Z7733 u30 30) u31 31) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4858 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1127,Z6092,Z1127,Z1127⟩,⟨(R u120 Z2078 120),(R Z7141 u30 30),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3326⟩,⟨⟨Z381,(R (R (R Z5100 u62 62) u78 78) u126 126),Z381,Z381⟩,⟨Z1316,Z6308,Z1316,Z1316⟩,⟨(R u43 Z2251 43),(R Z7328 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3615⟩,⟨⟨(R u43 Z532 43),(R (R (R Z5501 u62 62) u112 112) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1517,(R Z6576 u30 30),Z1517,Z1517⟩,⟨(R u113 Z2512 113),(R Z7451 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3886⟩⟩,⟨⟨⟨Z87,(R (R Z4586 u96 96) u127 127),Z87,Z87⟩,⟨Z934,(R (R Z5805 u62 62) u126 126),Z934,Z934⟩,⟨Z1959,(R Z6921 u16 16),Z1959,Z1959⟩,⟨(R u113 Z2921 113),(R Z7791 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z276,(R (R Z4916 u78 78) u112 112),Z276,Z276⟩,⟨Z1145,Z6148,Z1145,Z1145⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7192 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3412⟩,⟨⟨Z399,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),Z399,Z399⟩,⟨(R Z1354 u92 92),(R Z6370 u31 31),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z7348 u16 16) u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3672⟩,⟨⟨(R Z591 u16 16),(R (R Z5623 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z6622 u31 31),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7578 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z4676 u112 112),Z141,Z141⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R (R Z5868 u62 62) u112 112) u126 126) u127 127),(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1990,(R Z6982 u92 92),Z1990,Z1990⟩,(R Z2997 u126 126)⟩,⟨⟨Z309,(R Z5001 u127 127),Z309,Z309⟩,⟨(R u23 Z1209 23),Z6222,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2206,(R Z7293 u16 16),Z2206,Z2206⟩,Z3488⟩,⟨⟨Z459,(R (R Z5245 u62 62) u126 126),Z459,Z459⟩,⟨Z1403,(R Z6430 u116 116),Z1403,Z1403⟩,⟨(R u45 Z2331 45),(R (R Z7375 u16 16) u31 31),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3762⟩,⟨⟨(R u109 Z657 109),(R Z5664 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,(R Z6732 u16 16),Z1772,Z1772⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7625 u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,(R (R (R Z4184 u62 62) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4464 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z773,(R Z5724 u127 127),Z773,Z773⟩,⟨Z1850,Z6800,Z1850,Z1850⟩,⟨Z2731,(R Z7695 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z189,(R (R (R Z4766 u62 62) u78 78) u126 126),Z189,Z189⟩,⟨Z1101,Z6048,Z1101,Z1101⟩,⟨Z2048,(R Z7065 u16 16),Z2048,Z2048⟩,(R u109 Z3151 109)⟩,⟨⟨Z359,(R Z5046 u127 127),Z359,Z359⟩,⟨Z1293,(R (R Z6276 u16 16) u116 116),Z1293,Z1293⟩,⟨(R u107 Z2236 107),(R (R Z7315 u16 16) u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3572⟩,⟨⟨Z505,Z5435,Z505,Z505⟩,⟨Z1496,Z6518,Z1496,Z1496⟩,⟨(R u49 Z2492 49),Z7427,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4546 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5767 u96 96) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z6863,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7751 u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z249,(R (R (R Z4866 u62 62) u96 96) u126 126),Z249,Z249⟩,⟨Z1132,Z6112,Z1132,Z1132⟩,⟨(R u120 Z2085 120),(R Z7174 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3352⟩,⟨⟨Z385,(R Z5129 u78 78),Z385,Z385⟩,⟨Z1323,(R Z6318 u31 31),Z1323,Z1323⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7334 u16 16) u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3620⟩,⟨⟨(R u107 Z548 107),Z5589,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z6588 u30 30),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2516 113),(R Z7459 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4600,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z960 u20 20),(R (R Z5826 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1975,(R Z6925 u16 16),Z1975,Z1975⟩,(R u113 Z2934 113)⟩,⟨⟨Z286,(R Z4932 u112 112),Z286,Z286⟩,⟨(R u23 Z1151 23),Z6158,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2175,(R Z7218 u30 30),Z2175,Z2175⟩,Z3432⟩,⟨⟨Z403,(R (R Z5164 u78 78) u127 127),Z403,Z403⟩,⟨(R Z1359 u92 92),Z6402,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2318 109),(R (R (R Z7354 u16 16) u31 31) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3710⟩,⟨⟨Z606,(R Z5631 u127 127),Z606,Z606⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6644,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7590 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4692 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1045 23),Z5976,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1994,(R Z6999 u92 92),Z1994,Z1994⟩,(R u43 Z3016 43)⟩,⟨⟨Z330,(R Z5011 u127 127),Z330,Z330⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z6235 u16 16),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u43 Z2214 43),(R (R Z7297 u16 16) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3495⟩,⟨⟨Z470,(R (R Z5266 u62 62) u126 126),Z470,Z470⟩,⟨(R Z1411 u92 92),Z6438,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2338 45),(R (R Z7388 u16 16) u116 116),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3793⟩,⟨⟨(R u109 Z664 109),(R (R Z5671 u96 96) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1779,Z6758,Z1779,Z1779⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7641,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z5691 u62 62) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R Z6768 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),(R Z7650 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z174,(R (R Z4706 u112 112) u127 127),Z174,Z174⟩,⟨Z1077,(R Z5994 u30 30),Z1077,Z1077⟩,⟨Z2018,(R Z7005 u30 30),Z2018,Z2018⟩,(R u107 Z3041 107)⟩,⟨⟨Z344,Z5022,Z344,Z344⟩,⟨Z1270,(R Z6244 u16 16),Z1270,Z1270⟩,⟨(R u43 Z2224 43),(R (R Z7302 u16 16) u116 116),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3522⟩,⟨⟨Z477,(R (R Z5283 u62 62) u126 126),Z477,Z477⟩,⟨Z1425,(R Z6464 u31 31),Z1425,Z1425⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7412,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4480,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z5742 u127 127),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1876,(R Z6820 u30 30),Z1876,Z1876⟩,⟨(R u120 Z2764 120),Z7715,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4811 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R Z6068 u30 30),Z1111,Z1111⟩,⟨Z2054,Z7100,Z2054,Z2054⟩,(R Z3237 u31 31)⟩,⟨⟨Z369,(R Z5064 u78 78),Z369,Z369⟩,⟨Z1305,(R Z6286 u16 16),Z1305,Z1305⟩,⟨(R u107 Z2241 107),(R Z7321 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3582⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5471 u62 62) u96 96) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1503,(R (R Z6550 u92 92) u116 116),Z1503,Z1503⟩,⟨(R u49 Z2505 49),(R Z7434 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4566 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z907 u20 20),(R (R Z5778 u96 96) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1936 109),(R Z6892 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2876 120),(R Z7776 u30 30),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z263,(R (R Z4892 u62 62) u126 126),Z263,Z263⟩,⟨Z1138,Z6124,Z1138,Z1138⟩,⟨(R Z2097 u112 112),(R (R Z7179 u16 16) u30 30),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3378⟩,⟨⟨Z391,(R (R Z5137 u78 78) u127 127),Z391,Z391⟩,⟨Z1341,Z6338,Z1341,Z1341⟩,⟨(R u45 Z2301 45),(R Z7339 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3639⟩,⟨⟨(R u107 Z558 107),(R Z5597 u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z6608 u31 31),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2523 49),(R Z7492 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4624,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1016 84),(R Z5842 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1982,Z6934,Z1982,Z1982⟩,(R Z2971 u62 62)⟩,⟨⟨Z296,(R Z4965 u127 127),Z296,Z296⟩,⟨(R u23 Z1160 23),Z6178,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2198,Z7246,Z2198,Z2198⟩,Z3454⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1383 u31 31),(R Z6416 u30 30),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2323 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3737⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5645 u62 62) u112 112) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1742,(R Z6678 u116 116),Z1742,Z1742⟩,⟨Z2575,(R (R Z7597 u30 30) u31 31),Z2575,Z2575⟩,(R (R Z4150 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4364 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z5697 u127 127),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u107 Z1819 107),(R Z6773 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),(R (R Z7655 u30 30) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z178,Z4736,Z178,Z178⟩,⟨(R Z1091 u87 87),Z6006,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2032,(R Z7054 u16 16),Z2032,Z2032⟩,(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩,⟨⟨(R Z350 u87 87),(R (R Z5034 u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1279,(R (R Z6258 u16 16) u30 30),Z1279,Z1279⟩,⟨(R u107 Z2228 107),(R Z7307 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3550⟩,⟨⟨Z484,(R Z5298 u112 112),Z484,Z484⟩,⟨Z1483,Z6480,Z1483,Z1483⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7417,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4496 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5753 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1886 u116 116),(R Z6842 u92 92),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R Z2785 u126 126),(R Z7724 u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4847 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,Z6080,Z1124,Z1124⟩,⟨Z2064,(R Z7138 u30 30),Z2064,Z2064⟩,Z3322⟩,⟨⟨(R Z378 u16 16),(R (R Z5072 u78 78) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1310,Z6300,Z1310,Z1310⟩,⟨(R u43 Z2246 43),(R Z7325 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3595⟩,⟨⟨(R u43 Z522 43),(R (R Z5486 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1510,(R (R Z6570 u30 30) u31 31),Z1510,Z1510⟩,⟨(R u113 Z2509 113),Z7442,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),(R (R Z5794 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1950,(R Z6918 u16 16),Z1950,Z1950⟩,⟨(R u120 (R Z2889 u116 116) 120),(R Z7783 u30 30),(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨Z271,(R Z4912 u78 78),Z271,Z271⟩,⟨Z1142,(R Z6138 u31 31),Z1142,Z1142⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7184 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3395⟩,⟨⟨Z395,(R (R Z5150 u78 78) u96 96),Z395,Z395⟩,⟨Z1351,(R Z6362 u92 92),Z1351,Z1351⟩,⟨(R u45 Z2311 45),(R (R Z7344 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3665⟩,⟨⟨(R Z587 u16 16),(R Z5611 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z6616 u31 31),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7535 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z4082 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4648 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R (R Z5855 u62 62) u112 112) u126 126),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1987,Z6944,Z1987,Z1987⟩,(R u124 Z2986 124)⟩,⟨⟨Z300,(R Z4990 u127 127),Z300,Z300⟩,⟨Z1201,(R Z6198 u30 30),Z1201,Z1201⟩,⟨Z2203,(R Z7259 u30 30),Z2203,Z2203⟩,Z3464⟩,⟨⟨(R u65 Z440 65),(R (R Z5220 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z6424,Z1397,Z1397⟩,⟨(R u109 Z2327 109),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3759⟩,⟨⟨(R u45 Z622 45),(R (R Z5661 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1768,(R Z6715 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2614 113),(R Z7601 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4432 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R (R Z5712 u96 96) u112 112),Z758,Z758⟩,⟨Z1833,(R Z6784 u30 30),Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R (R Z7662 u31 31) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z185,(R Z4755 u78 78),Z185,Z185⟩,⟨Z1096,(R Z6038 u16 16),Z1096,Z1096⟩,⟨Z2044,(R (R Z7060 u16 16) u31 31),Z2044,Z2044⟩,(R u45 Z3121 45)⟩,⟨⟨Z354,(R Z5041 u127 127),Z354,Z354⟩,⟨Z1286,(R Z6268 u16 16),Z1286,Z1286⟩,⟨(R u107 Z2233 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3559⟩,⟨⟨Z499,(R (R Z5306 u112 112) u127 127),Z499,Z499⟩,⟨(R (R Z1490 u30 30) u31 31),(R Z6502 u31 31),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7423,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4512 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,(R Z6852 u30 30),Z1890,Z1890⟩,⟨(R Z2808 u56 56),(R (R Z7737 u30 30) u92 92),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4860 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z6102,Z1129,Z1129⟩,⟨Z2079,(R Z7142 u30 30),Z2079,Z2079⟩,Z3328⟩,⟨⟨Z382,(R (R Z5117 u78 78) u96 96),Z382,Z382⟩,⟨Z1317,(R Z6310 u92 92),Z1317,Z1317⟩,⟨(R u107 Z2270 107),(R Z7330 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3616⟩,⟨⟨(R u107 Z542 107),(R (R Z5502 u112 112) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1518,(R Z6578 u30 30),Z1518,Z1518⟩,⟨(R u113 Z2513 113),(R Z7455 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4588 u96 96) u127 127),Z88,Z88⟩,⟨Z936,(R (R (R Z5809 u62 62) u112 112) u126 126),Z936,Z936⟩,⟨Z1962,(R (R Z6922 u16 16) u92 92),Z1962,Z1962⟩,⟨(R u113 Z2924 113),(R Z7846 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z277,(R (R (R Z4919 u62 62) u78 78) u126 126),Z277,Z277⟩,⟨Z1146,(R Z6150 u116 116),Z1146,Z1146⟩,⟨Z2155,(R Z7193 u30 30),Z2155,Z2155⟩,Z3413⟩,⟨⟨Z400,(R (R (R Z5156 u78 78) u96 96) u127 127),Z400,Z400⟩,⟨(R Z1355 u92 92),(R Z6372 u31 31),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),(R Z7349 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3680⟩,⟨⟨Z592,(R Z5624 u127 127),Z592,Z592⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6632,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),Z7581,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨Z159,(R (R Z4686 u62 62) u126 126),Z159,Z159⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R Z5918 u30 30),(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨Z1991,(R Z6987 u116 116),Z1991,Z1991⟩,Z2999⟩,⟨⟨(R u23 Z310 23),(R Z5002 u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1215,Z6226,Z1215,Z1215⟩,⟨(R u43 Z2210 43),(R Z7294 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3489⟩,⟨⟨Z460,Z5252,Z460,Z460⟩,⟨Z1404,(R Z6432 u116 116),Z1404,Z1404⟩,⟨(R u45 Z2333 45),(R Z7379 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3763⟩,⟨⟨(R u109 Z659 109),(R Z5666 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R Z6739 u30 30),Z1774,Z1774⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7633 u92 92),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,(R (R Z4186 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4466 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z774,(R (R Z5730 u62 62) u126 126),Z774,Z774⟩,⟨Z1853,(R Z6808 u92 92),Z1853,Z1853⟩,⟨Z2734,(R Z7701 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z194,(R Z4774 u96 96),Z194,Z194⟩,⟨Z1102,Z6050,Z1102,Z1102⟩,⟨Z2049,Z7071,Z2049,Z2049⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨Z360,(R (R (R Z5049 u62 62) u112 112) u126 126),Z360,Z360⟩,⟨Z1299,(R Z6278 u16 16),Z1299,Z1299⟩,⟨(R u107 Z2237 107),(R Z7316 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3575⟩,⟨⟨(R Z506 u78 78),Z5437,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1497,Z6522,Z1497,Z1497⟩,⟨(R u49 Z2495 49),Z7428,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4548 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R (R Z5769 u96 96) u112 112),Z883,Z883⟩,⟨(R u109 Z1924 109),(R Z6869 u116 116),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7754 u92 92) u116 116),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z256,(R (R Z4867 u96 96) u127 127),Z256,Z256⟩,⟨Z1133,Z6114,Z1133,Z1133⟩,⟨(R u120 Z2087 120),(R Z7175 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3357⟩,⟨⟨Z386,(R Z5131 u78 78),Z386,Z386⟩,⟨Z1327,(R Z6320 u31 31),Z1327,Z1327⟩,⟨(R u107 Z2277 107),(R (R Z7335 u16 16) u31 31),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3632⟩,⟨⟨(R u107 Z551 107),Z5590,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z6590 u30 30),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2517 113),Z7471,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z4010 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4614 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z970 84),(R (R (R Z5830 u62 62) u112 112) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1976,(R (R Z6927 u16 16) u116 116),Z1976,Z1976⟩,Z2942⟩,⟨⟨Z289,(R (R Z4935 u62 62) u126 126),Z289,Z289⟩,⟨(R u23 Z1152 23),Z6160,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2176,(R Z7228 u92 92),Z2176,Z2176⟩,Z3433⟩,⟨⟨Z404,(R Z5166 u78 78),Z404,Z404⟩,⟨Z1360,Z6404,Z1360,Z1360⟩,⟨(R u109 Z2319 109),(R (R Z7355 u16 16) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3716⟩,⟨⟨Z609,(R (R Z5636 u62 62) u126 126),Z609,Z609⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6656 u116 116),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7591 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4701 u62 62) u112 112) u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u23 Z1056 23),Z5978,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1995,(R (R Z7001 u30 30) u31 31),Z1995,Z1995⟩,(R u43 Z3018 43)⟩,⟨⟨Z331,(R Z5015 u96 96),Z331,Z331⟩,⟨(R u120 Z1243 120),(R Z6236 u16 16),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2217 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3496⟩,⟨⟨Z471,(R Z5268 u96 96),Z471,Z471⟩,⟨Z1412,Z6440,Z1412,Z1412⟩,⟨(R u109 Z2360 109),(R (R Z7390 u16 16) u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3794⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5678 u62 62) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1780,(R Z6764 u16 16),Z1780,Z1780⟩,⟨Z2681,(R Z7645 u92 92),Z2681,Z2681⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4323,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z724,(R Z5692 u127 127),Z724,Z724⟩,⟨Z1807,(R (R Z6769 u16 16) u92 92),Z1807,Z1807⟩,⟨(R u49 Z2700 49),(R (R Z7652 u30 30) u31 31),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4708 u112 112) u127 127),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1088,(R Z5996 u30 30),Z1088,Z1088⟩,⟨Z2020,(R Z7006 u30 30),Z2020,Z2020⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z347 u87 87),Z5023,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1275,(R Z6248 u16 16),Z1275,Z1275⟩,⟨(R u43 Z2225 43),(R Z7303 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3524⟩,⟨⟨Z478,(R (R Z5290 u62 62) u126 126),Z478,Z478⟩,⟨(R (R Z1437 u20 20) u60 60),Z6466,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7413 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4490,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z5745 u62 62) u112 112) u126 126),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1878,Z6823,Z1878,Z1878⟩,⟨(R u120 Z2772 120),(R Z7718 u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4836 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,(R Z6070 u31 31),Z1114,Z1114⟩,⟨Z2056,(R Z7109 u30 30),Z2056,Z2056⟩,Z3317⟩,⟨⟨Z372,(R Z5065 u78 78),Z372,Z372⟩,⟨Z1306,Z6294,Z1306,Z1306⟩,⟨Z2242,(R (R Z7322 u16 16) u92 92),Z2242,Z2242⟩,Z3585⟩,⟨⟨(R Z511 u78 78),Z5473,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1505,(R Z6554 u92 92),Z1505,Z1505⟩,⟨(R u113 Z2506 113),(R Z7435 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4568 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R (R (R (R Z5781 u62 62) u96 96) u112 112) u126 126),Z908,Z908⟩,⟨Z1943,(R Z6901 u16 16),Z1943,Z1943⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7777 u30 30) u116 116),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z267,(R (R (R Z4896 u62 62) u112 112) u126 126),Z267,Z267⟩,⟨Z1139,(R Z6130 u92 92),Z1139,Z1139⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7180 u16 16) u31 31),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3380⟩,⟨⟨Z392,(R (R (R Z5146 u62 62) u78 78) u126 126),Z392,Z392⟩,⟨Z1342,Z6340,Z1342,Z1342⟩,⟨(R u45 Z2305 45),(R Z7340 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3641⟩,⟨⟨Z565,(R (R Z5606 u62 62) u126 126),Z565,Z565⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R Z6610 u31 31) u116 116),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2524 49),(R Z7503 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4642 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z5845 u62 62) u112 112) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1984,Z6935,Z1984,Z1984⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z297 u78 78),Z4982,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1161 23),Z6182,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2200,(R (R Z7248 u30 30) u92 92),Z2200,Z2200⟩,Z3460⟩,⟨⟨Z429,(R (R (R (R Z5185 u62 62) u78 78) u112 112) u126 126),Z429,Z429⟩,⟨Z1384,(R Z6418 u31 31),Z1384,Z1384⟩,⟨(R u109 Z2324 109),(R (R (R Z7362 u16 16) u30 30) u31 31),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3739⟩,⟨⟨(R Z616 u92 92),(R (R Z5646 u112 112) u127 127),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1754,Z6690,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z7598 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4154 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4366 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (R Z5700 u62 62) u112 112) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u107 Z1827 107),(R (R Z6774 u16 16) u116 116),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),(R Z7656 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4749 u62 62) u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1093,Z6008,Z1093,Z1093⟩,⟨Z2035,(R Z7055 u16 16),Z2035,Z2035⟩,Z3105⟩,⟨⟨(R Z351 u87 87),(R Z5035 u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1281,(R (R Z6260 u16 16) u30 30),Z1281,Z1281⟩,⟨(R u107 Z2229 107),(R Z7308 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3553⟩,⟨⟨Z488,(R (R Z5301 u62 62) u126 126),Z488,Z488⟩,⟨(R (R Z1487 u30 30) u31 31),Z6484,(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R Z2457 u16 16),(R Z7418 u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4506 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5754 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1887 u116 116),(R Z6849 u30 30),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2787,Z7728,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),(R Z4848 u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,(R Z6084 u116 116),Z1125,Z1125⟩,⟨Z2067,(R Z7139 u30 30),Z2067,Z2067⟩,Z3324⟩,⟨⟨(R Z379 u16 16),(R Z5089 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1311,Z6304,Z1311,Z1311⟩,⟨(R u43 Z2247 43),(R Z7326 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3613⟩,⟨⟨(R u43 Z528 43),(R (R Z5492 u62 62) u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1515,(R (R Z6572 u30 30) u31 31),Z1515,Z1515⟩,⟨(R u113 Z2510 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4583 u62 62) u96 96) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z923 84),(R (R Z5800 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1955,(R Z6919 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2902 49),(R Z7784 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z272,(R Z4914 u78 78),Z272,Z272⟩,⟨Z1143,(R Z6140 u31 31),Z1143,Z1143⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3399⟩,⟨⟨Z396,(R (R Z5151 u78 78) u96 96),Z396,Z396⟩,⟨Z1352,(R Z6366 u30 30),Z1352,Z1352⟩,⟨(R u45 Z2312 45),(R Z7346 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3666⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5615 u62 62) u96 96) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R Z6618 u31 31),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7569 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4668 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R Z5856 u112 112) u127 127),(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1988,(R Z6962 u30 30),Z1988,Z1988⟩,(R u124 Z2987 124)⟩,⟨⟨Z307,Z4996,Z307,Z307⟩,⟨(R u23 Z1203 23),(R Z6202 u31 31),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2204,(R Z7263 u30 30),Z2204,Z2204⟩,Z3465⟩,⟨⟨(R u65 Z446 65),Z5241,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,Z6426,Z1398,Z1398⟩,⟨(R u109 Z2328 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3760⟩,⟨⟨(R u45 Z628 45),(R Z5662 u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1769,(R Z6722 u30 30),Z1769,Z1769⟩,⟨(R u113 Z2617 113),(R Z7602 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4450 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z767,(R (R (R Z5715 u62 62) u96 96) u126 126),Z767,Z767⟩,⟨Z1837,Z6787,Z1837,Z1837⟩,⟨(R u113 Z2725 113),(R Z7680 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4758 u78 78) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1098,(R Z6040 u16 16),Z1098,Z1098⟩,⟨Z2046,(R Z7061 u16 16),Z2046,Z2046⟩,(R u45 Z3125 45)⟩,⟨⟨Z356,(R Z5042 u112 112),Z356,Z356⟩,⟨Z1290,(R Z6272 u16 16),Z1290,Z1290⟩,⟨(R u107 Z2234 107),(R Z7313 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3560⟩,⟨⟨Z500,(R (R (R Z5312 u62 62) u126 126) u127 127),Z500,Z500⟩,⟨Z1493,Z6506,Z1493,Z1493⟩,⟨(R u49 Z2490 49),(R Z7424 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4530,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5760 u96 96) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),(R Z6853 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2816 120),(R (R Z7739 u30 30) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z244,(R Z4861 u96 96),Z244,Z244⟩,⟨Z1130,(R Z6108 u16 16),Z1130,Z1130⟩,⟨(R u120 Z2081 120),(R Z7143 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3343⟩,⟨⟨Z383,(R Z5120 u78 78),Z383,Z383⟩,⟨Z1321,(R Z6314 u30 30),Z1321,Z1321⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7332 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3618⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5508 u62 62) u126 126) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1550,(R (R Z6582 u30 30) u116 116),Z1550,Z1550⟩,⟨(R u113 Z2514 113),(R (R Z7456 u30 30) u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4592,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z953 23),(R (R Z5810 u112 112) u127 127),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1965,(R (R Z6923 u16 16) u30 30),Z1965,Z1965⟩,(R u113 Z2928 113)⟩,⟨⟨Z283,(R (R Z4920 u78 78) u127 127),Z283,Z283⟩,⟨Z1147,Z6154,Z1147,Z1147⟩,⟨Z2170,Z7200,Z2170,Z2170⟩,Z3417⟩,⟨⟨Z401,(R Z5157 u78 78),Z401,Z401⟩,⟨(R Z1356 u92 92),Z6386,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2316 109),(R Z7351 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3684⟩,⟨⟨Z593,Z5626,Z593,Z593⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6636 u116 116),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7583 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4688 u62 62) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1042,Z5956,Z1042,Z1042⟩,⟨Z1992,Z6990,Z1992,Z1992⟩,(R u43 Z3011 43)⟩,⟨⟨(R u23 Z320 23),Z5006,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z6233 u16 16),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u43 Z2212 43),(R Z7295 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3491⟩,⟨⟨Z463,(R (R Z5256 u62 62) u126 126),Z463,Z463⟩,⟨(R Z1409 u92 92),Z6434,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2334 45),(R (R Z7383 u16 16) u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3764⟩,⟨⟨(R u109 Z660 109),(R (R Z5667 u96 96) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1775,Z6742,Z1775,Z1775⟩,⟨(R (R Z2652 u20 20) u60 60),Z7636,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,(R (R Z4188 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4468 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z775,(R (R Z5736 u62 62) u126 126),Z775,Z775⟩,⟨Z1856,(R Z6809 u30 30),Z1856,Z1856⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7703 u30 30),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4782 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,Z6052,Z1105,Z1105⟩,⟨Z2050,(R Z7073 u30 30),Z2050,Z2050⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z363,(R (R Z5050 u112 112) u127 127),Z363,Z363⟩,⟨Z1301,(R Z6280 u16 16),Z1301,Z1301⟩,⟨(R u107 Z2238 107),(R Z7317 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3578⟩,⟨⟨(R Z507 u78 78),(R (R Z5441 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1499,(R (R Z6534 u30 30) u92 92),Z1499,Z1499⟩,⟨(R u49 Z2496 49),(R Z7429 u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4552 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z904 u20 20),(R (R (R Z5772 u62 62) u96 96) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 Z1925 109),Z6870,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2869 120),(R Z7756 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z258,(R (R Z4874 u62 62) u126 126),Z258,Z258⟩,⟨Z1135,Z6116,Z1135,Z1135⟩,⟨Z2088,(R Z7176 u16 16),Z2088,Z2088⟩,Z3359⟩,⟨⟨Z387,(R Z5132 u78 78),Z387,Z387⟩,⟨Z1338,Z6322,Z1338,Z1338⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7336 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3633⟩,⟨⟨(R u107 Z554 107),Z5592,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z6592 u30 30),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2519 113),Z7476,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4616 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z971 84),(R (R Z5831 u112 112) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1979,(R Z6928 u16 16),Z1979,Z1979⟩,Z2946⟩,⟨⟨Z292,(R Z4936 u127 127),Z292,Z292⟩,⟨(R u23 Z1154 23),(R Z6170 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2177,(R Z7229 u30 30),Z2177,Z2177⟩,Z3434⟩,⟨⟨Z405,(R (R (R Z5170 u62 62) u78 78) u126 126),Z405,Z405⟩,⟨Z1362,Z6406,Z1362,Z1362⟩,⟨(R u109 Z2320 109),(R (R Z7356 u16 16) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3721⟩,⟨⟨(R Z612 u92 92),(R Z5638 u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6660,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7592 u92 92) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4139 u78 78)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4702 u62 62) u112 112) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u23 Z1057 23),Z5980,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1996,(R Z7002 u30 30),Z1996,Z1996⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z333,(R (R Z5016 u96 96) u112 112),Z333,Z333⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z6238 u16 16),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u43 Z2221 43),(R (R Z7299 u16 16) u31 31),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3498⟩,⟨⟨Z472,(R Z5269 u96 96),Z472,Z472⟩,⟨Z1414,Z6442,Z1414,Z1414⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7392 u16 16),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3795⟩,⟨⟨(R Z693 u16 16),(R Z5679 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R Z6765 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2682 49),(R Z7646 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4246 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25347 ok25347)
