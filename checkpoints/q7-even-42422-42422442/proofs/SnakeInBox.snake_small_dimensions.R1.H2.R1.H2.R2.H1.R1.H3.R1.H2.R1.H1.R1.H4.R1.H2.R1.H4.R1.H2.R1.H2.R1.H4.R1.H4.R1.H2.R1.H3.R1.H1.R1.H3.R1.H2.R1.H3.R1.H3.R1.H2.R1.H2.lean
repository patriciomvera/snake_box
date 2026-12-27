import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s29387 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 10994736873683535806474) (lf 116009215361044) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16174932113) (lf 801730904363253796) (lf 16174932113) (lf 16174932113)) (lf 16175194345)) (node (node (lf 2885787659) (lf 1135014319756378152) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357093109794) (lf 129756533588076) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 761931) (lf 8781397866791225835556) (lf 761931) (lf 761931)) (lf 16980599019)) (node (node (lf 10805715081) (lf 131952670539816) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150620029098) (lf 1062952875280138248) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1062947375842525234) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 123156108132496) (lf 138553498501216) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729259970569) (lf 9003074034455920082956) (lf 57729259970569) (lf 57729259970569)) (lf 16846266603) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 918841536031588368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139264859242508) (lf 14966587448) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 696403) (lf 140748629737510) (lf 696403) (lf 696403)) (lf 111830139851395719213236274)) (node (node (lf 9887797105876965343236) (lf 1144026468625399884) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 7231754255613330292744) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056403) (lf 1098968476816965668) (lf 2056403) (lf 2056403)) (lf 141304224768189)) (node (node (lf 117110136283269) (lf 109963242962996) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956063) (lf 666609714423037964) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 1062953972912341048) (lf 7315693605) (lf 7315693605)) (lf 3375385)) (node (node (lf 95119098552453) (lf 837761893963087912) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012041) (lf 103363622928398) (lf 15638012041) (lf 15638012041)) (lf 110016382146554406048989228) (lf 3391835))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 116011094540324) (lf 103915460010125) (lf 103915460010125)) (node (lf 9002984002601856041108) (lf 12617777208) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662549)) (node (node (lf 9961593089371192508422) (lf 138548129792016) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098981675319574692) (lf 1044923083607834632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832804045) (lf 846770199574429734) (lf 14832804045) (lf 14832804045)) (lf 9445872510601273245884)) (node (node (lf 1261056275651919880) (lf 139650460008506) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 21475369016) (lf 6567779557548658819084) (lf 21475369016) (lf 21475369016)) (node (lf 7449944167) (lf 1071964476071067716) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 10847144904496058220550) (lf 9298077849736501100602) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980237) (lf 1062937482922655764) (lf 13758980237) (lf 13758980237)) (lf 9298240007367613317292) (lf 3309929))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (node (lf 16040583311) (lf 1062965521945559082) (lf 16040583311) (lf 16040583311)) (node (lf 1728663) (lf 140750240350270) (lf 1728663) (lf 1728663)) (lf 17248985321)) (node (node (lf 1224988445433233416) (lf 112160789856286) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34638576115755) (lf 8781397851398063046664) (lf 34638576115755) (lf 34638576115755)) (node (lf 17248821469) (lf 9002812842170206535722) (lf 17248821469) (lf 17248821469)) (lf 17249067249)) (node (node (lf 10551960982613777399830) (lf 113263388508236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 9002812825677532119052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282160193960348811304) (lf 3350935)) (node (node (lf 57728185999397) (lf 116009215295500) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339945998) (lf 1153019371074240532) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16040943823) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 122608164175892) (lf 11611234443) (lf 11611234443)) (node (lf 16175079629) (lf 1044925284241702948) (lf 16175079629) (lf 16175079629)) (lf 141303419347177)) (node (node (lf 11476770955) (lf 918841538850160698) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 17181597884) (lf 16308936883) (lf 16308936883)) (node (lf 614427) (lf 9002776810074652622884) (lf 614427) (lf 614427)) (lf 17114816699)) (node (node (lf 3422724115) (lf 102266124582956) (lf 3422724115) (lf 3422724115)) (node (lf 103916399665325) (lf 1153025967338799112) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925315) (lf 882808893003563058) (lf 1925315) (lf 1925315)) (lf 3195149)) (node (node (lf 352291) (lf 139654889193596) (lf 352291) (lf 352291)) (node (lf 12101532535098123534344) (lf 738678309348737038) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16040943819) (lf 3391821))) (node (node (node (lf 2483101701) (lf 1144021517400522768) (lf 2483101701) (lf 2483101701)) (node (lf 15906218155) (lf 116011631378500) (lf 15906218155) (lf 15906218155)) (node (lf 1990867) (lf 882798996190953514) (lf 1990867) (lf 1990867)) (lf 1126034063570387122)) (node (node (lf 112709673787531) (lf 86871082516496) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 846754804398145544) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056347) (lf 1044938478649671716) (lf 2056347) (lf 2056347)) (lf 141304224719037)) (node (node (lf 954862087049461892) (lf 123157382692916) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325179) (lf 1153002877862707212) (lf 17114325179) (lf 17114325179)) (node (lf 15906709733) (lf 1062977062656868408) (lf 15906709733) (lf 15906709733)) (lf 3490073)) (node (node (lf 99517413499013) (lf 1144006672785080360) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 1062952875682791438) (lf 13893214411) (lf 13893214411)) (lf 139104127639725) (lf 3408225))) (node (node (node (lf 13221798021) (lf 13826023502) (lf 13221798021) (lf 13221798021)) (node (lf 1564843) (lf 1098994318561935396) (lf 1564843) (lf 1564843)) (node (lf 729111) (lf 129753110380600) (lf 729111) (lf 729111)) (lf 16980549861)) (node (node (lf 9731956871) (lf 900799095143661584) (lf 9731956871) (lf 9731956871)) (node (lf 12819259559) (lf 6125057697579801018376) (lf 12819259559) (lf 12819259559)) (node (lf 778319) (lf 1062940778772758566) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 1269787) (lf 14227767360) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9002749775282748817420) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1099005865044639848) (lf 15638257863) (lf 15638257863)) (lf 3227943)) (node (node (lf 15503532199) (lf 1135039055815114816) (lf 15503532199) (lf 15503532199)) (node (lf 15906480325) (lf 6567779561946705330196) (lf 15906480325) (lf 15906480325)) (lf 13503584177088541573222) (lf 3244397))) (node (node (node (lf 4899282953) (lf 17047249022) (lf 4899282953) (lf 4899282953)) (node (lf 1974445) (lf 140751649718314) (lf 1974445) (lf 1974445)) (node (lf 6510288981) (lf 1099005863165591656) (lf 6510288981) (lf 6510288981)) (lf 140753864818904)) (node (node (lf 79724190736521) (lf 131951999451166) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648939) (lf 1153014972222357512) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272225) (lf 1062942977796014122) (lf 15101272225) (lf 15101272225)) (lf 17249050849)) (node (node (lf 88521357582479) (lf 138552156323916) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670172895966150788) (lf 1062926485121597452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257833) (lf 3473729)) (node (node (lf 92919941079177) (lf 1004396184787566604) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714383) (lf 1098959680723943444) (lf 16040714383) (lf 16040714383)) (lf 17114718415) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 122606553661476) (lf 15772115115) (lf 15772115115)) (node (lf 15101141137) (lf 140748495519780) (lf 15101141137) (lf 15101141137)) (lf 17248952557)) (node (node (lf 13624500363) (lf 109964249595968) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 1099000917779185732) (lf 16308920467) (lf 16308920467)) (node (lf 1810643) (lf 8560090981101837107236) (lf 1810643) (lf 1810643)) (lf 2072701)) (node (node (lf 12013723795) (lf 113261241024556) (lf 12013723795) (lf 12013723795)) (node (lf 103916332548268) (lf 1153051256106614792) (lf 103916332548268) (lf 103916332548268)) (node (lf 8929278100447367282850) (lf 9003074055346641010738) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211535)) (node (node (lf 1400995) (lf 9371702681051725103134) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 1098966279539032078) (lf 15638012103) (lf 15638012103)) (lf 1941613) (lf 3408207))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 134155385176180) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400632900) (lf 1098971778305130538) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 64329148440629)) (node (node (lf 774698310208405636) (lf 102264245534736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 1153002877594271752) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321741) (lf 140750106165284) (lf 6510321741) (lf 6510321741)) (lf 139104664527069)) (node (node (lf 253975) (lf 12482773050) (lf 253975) (lf 253975)) (node (lf 1564831) (lf 87970325921804) (lf 1564831) (lf 1564831)) (node (lf 16443613413) (lf 140753863868472) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 8412526040113757855906) (lf 954862082686713908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893197963) (lf 738678309751390228) (lf 13893197963) (lf 13893197963)) (lf 139104127590573) (lf 3514795))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 1368207) (lf 122608164323366) (lf 1368207) (lf 1368207)) (node (lf 974919) (lf 107764757299268) (lf 974919) (lf 974919)) (lf 16443547829)) (node (node (lf 10671480971) (lf 9298077826646756917264) (lf 10671480971) (lf 10671480971)) (node (lf 11946737814) (lf 7231862342004387381256) (lf 11946737814) (lf 11946737814)) (node (lf 1827023) (lf 1062952877293404198) (lf 1827023) (lf 1827023)) (lf 1153061709118554334)) (node (node (lf 10671579283) (lf 17046683712) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 6567806579146423091212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071984270166769830) (lf 140753461805166) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3195179)) (node (node (lf 1384489) (lf 9372026976508780085344) (lf 1384489) (lf 1384489)) (node (lf 15906480269) (lf 9002749779680795328532) (lf 15906480269) (lf 15906480269)) (lf 16175194347) (lf 3285391))) (node (node (node (lf 756683911430455428) (lf 918841536971112478) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611218065) (lf 1098994319501459506) (lf 11611218065) (lf 11611218065)) (node (lf 794713) (lf 140753327358060) (lf 794713) (lf 794713)) (lf 17181769944)) (node (node (lf 10805715087) (lf 98967321215016) (lf 10805715087) (lf 10805715087)) (node (lf 138001394393259) (lf 855758700152291336) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 882808892466692138) (lf 876647) (lf 876647)) (lf 3195139)) (node (node (lf 8191210140627843104910) (lf 131955220676686) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503794375) (lf 855787292689154060) (lf 15503794375) (lf 15503794375)) (lf 16175145161) (lf 3178821)) (node (node (lf 11342749833) (lf 950367282910494732) (lf 11342749833) (lf 11342749833)) (node (lf 15101190349) (lf 1044938477575929876) (lf 15101190349) (lf 15101190349)) (lf 1657386792662171752) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 878300893047848976) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 122606956314666) (lf 59926403964965) (lf 59926403964965)) (node (lf 1080977173958426768) (lf 103365234393126) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 1974505)) (node (node (lf 42332338626571) (lf 131954482479168) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638579221) (lf 140753327775852) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827019) (lf 1153019372147982372) (lf 1827019) (lf 1827019)) (lf 1711436586065690716)) (node (node (lf 46732801122323) (lf 138550008840236) (lf 46732801122323) (lf 46732801122323)) (node (lf 138551150149804) (lf 846754804666581004) (lf 138551150149804) (lf 138551150149804)) (node (lf 7047258181) (lf 127555966140472) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 88255274378863047984037892) (lf 7822230222052832739358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495625) (lf 846767998940528654) (lf 13490495625) (lf 13490495625)) (lf 68727060930605) (lf 3391829))) (node (node (node (lf 10000343173) (lf 12483584058) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 950357388916310052) (lf 15906218149) (lf 15906218149)) (node (lf 134704470204565) (lf 1044932980823097394) (lf 134704470204565) (lf 134704470204565)) (lf 13724904574675183108148)) (node (node (lf 918828891447050372) (lf 113259361976336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460773) (lf 801728703729385480) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389369933) (lf 9003074047650059616292) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345131196)) (node (node (lf 1302679) (lf 116560715481146) (lf 1302679) (lf 1302679)) (node (lf 175926223028280) (lf 1062937482385784844) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 1098982775300456510) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 1368103) (lf 9371900851529957670964) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 87970862792724) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 9298240007368016167084) (lf 3228003))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 1958031) (lf 122608164356138) (lf 1958031) (lf 1958031)) (node (lf 1827033) (lf 134153036365940) (lf 1827033) (lf 1827033)) (lf 139104664330421)) (node (node (lf 13892837519) (lf 98966650126366) (lf 13892837519) (lf 13892837519)) (node (lf 4362543157) (lf 747672308692598792) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348696) (lf 8781695105466144456742) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555359906676926)) (node (node (lf 12550627467) (lf 123158724870216) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 1153014972490792972) (lf 112713432342661) (lf 112713432342661)) (lf 13282160193960349040712) (lf 3391789)) (node (node (lf 31338833174537) (lf 122608164077576) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854107422429315212) (lf 801722101290909716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114734831) (lf 3441009))) (node (node (node (lf 900812294115631238) (lf 1135014319085289502) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131952939434128) (lf 129756532932664) (lf 131952939434128) (lf 131952939434128)) (node (lf 1777877) (lf 6567788577942053109796) (lf 1777877) (lf 1777877)) (lf 8523833459)) (node (node (lf 10805715085) (lf 112161460944936) (lf 10805715085) (lf 10805715085)) (node (lf 138001528610987) (lf 140746615619592) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925349) (lf 1098981674580869162) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 10805821584) (lf 131955623329876) (lf 10805821584) (lf 10805821584)) (node (lf 15503777927) (lf 1071960074803331084) (lf 15503777927) (lf 15503777927)) (lf 7449976939) (lf 3293509)) (node (node (lf 1044928033423917192) (lf 122606285078542) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174932169) (lf 9003074038853966594068) (lf 16174932169) (lf 16174932169)) (lf 202317723697256) (lf 3416479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 122606285127700) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101173961) (lf 90170691354660) (lf 15101173961) (lf 15101173961)) (lf 17248952559)) (node (node (lf 2885804043) (lf 1144021519279570988) (lf 2885804043) (lf 2885804043)) (node (lf 11289920812058490978322) (lf 130856045215854) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1007709) (lf 6567806592340562624548) (lf 1007709) (lf 1007709)) (lf 16980598971)) (node (node (lf 1187977) (lf 138549740404776) (lf 1187977) (lf 1187977)) (node (lf 9224227824150620029082) (lf 1071960074534895624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1098976173398360114) (lf 1990887) (lf 1990887)) (lf 3227913)) (node (node (lf 15033704592) (lf 139653010145376) (lf 15033704592) (lf 15033704592)) (node (lf 12101532535098123534404) (lf 1153051256375050252) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906726091) (lf 3457353))) (node (node (node (lf 1089541) (lf 1008913528579162128) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 14161510560) (lf 11611234469) (lf 11611234469)) (node (lf 942163) (lf 801734202898137130) (lf 942163) (lf 942163)) (lf 16846332147)) (node (node (lf 81000834017446539126980612) (lf 1144030866671910996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 8707493781512778776584) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728667) (lf 140748494667812) (lf 1728667) (lf 1728667)) (lf 139105067245805)) (node (node (lf 98966046916740) (lf 112162266251316) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823216705567) (lf 846758103201513484) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564549) (lf 140750239547448) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 125905692598437) (lf 9371783751342576058408) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262138234951729288) (lf 1062927584633225230) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110016824868412175078228012) (lf 3490139))) (node (node (node (lf 13221601413) (lf 13690830883) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 122608164306980) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 104464342564920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662517)) (node (node (lf 9961593097067773902854) (lf 139647641436176) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1098981675319574676) (lf 1062937482117349384) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980353237) (lf 846774597621006374) (lf 16980353237) (lf 16980353237)) (lf 2089087)) (node (node (lf 1261056277933637652) (lf 13422362688) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 565315) (lf 738667308461096972) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 140750643232836) (lf 7047274535) (lf 7047274535)) (lf 3326245)) (node (node (lf 1324114368157466630) (lf 8855446063959214129210) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871749) (lf 1098966279941685268) (lf 130305886871749) (lf 130305886871749)) (lf 1957999) (lf 3342697))) (node (node (node (lf 2751602697) (lf 16912449603) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176328683662) (lf 1062972119015325738) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1826967) (lf 1062957274937262148) (lf 1826967) (lf 1826967)) (lf 17248985305)) (node (node (lf 149534722342924) (lf 113260301500446) (lf 149534722342924) (lf 149534722342924)) (node (lf 11585104751532957909018) (lf 1153012773199069192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304993) (lf 103365501976618) (lf 15101304993) (lf 15101304993)) (lf 17249067233)) (node (node (lf 10551960982613777399822) (lf 116561923440716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 103363488710668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282160193960214593576) (lf 3375425)) (node (node (lf 57727112224777) (lf 122606285062156) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339913230) (lf 103364025581588) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 140203773452495) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 102815948431499) (lf 1062965520469164052) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101173905) (lf 1062939682751217700) (lf 15101173905) (lf 15101173905)) (lf 16175177961)) (node (node (lf 13624254603) (lf 1008913531397734458) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 17181696188) (lf 133603213615283) (lf 133603213615283)) (node (lf 1007643) (lf 801730897383931940) (lf 1007643) (lf 1007643)) (lf 16846315707)) (node (node (lf 10134659219) (lf 11543248940) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021045) (lf 1153029265873731592) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925283) (lf 1044938479589195826) (lf 1925283) (lf 1925283)) (lf 3244301)) (node (node (lf 417827) (lf 6641584558137745408030) (lf 417827) (lf 417827)) (node (lf 12101532535098123517960) (lf 747685508603494414) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16846250155) (lf 3457357))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 127557510103144) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 1044928582776586282) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 112711552835723) (lf 92368640737296) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996995749) (lf 720657313366704136) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956932425629850) (lf 1062952877159186468) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224653533)) (node (node (lf 954862087049461892) (lf 131953475846196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325087) (lf 738678309214519308) (lf 12819325087) (lf 12819325087)) (node (lf 16443580645) (lf 1071986461069115448) (lf 16443580645) (lf 16443580645)) (lf 3522841)) (node (node (lf 125905692565637) (lf 7822320299542938452008) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772262603) (lf 1071960074937548814) (lf 15772262603) (lf 15772262603)) (lf 139104396091597) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 14228414548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400975) (lf 1099000915631702052) (lf 1400975) (lf 1400975)) (node (lf 680007) (lf 134151156957240) (lf 680007) (lf 680007)) (lf 16980549845)) (node (node (lf 10671497359) (lf 1143993478645547024) (lf 10671497359) (lf 10671497359)) (node (lf 12819259543) (lf 6567779555349635563528) (lf 12819259543) (lf 12819259543)) (node (lf 1040479) (lf 855787294433984550) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 2080595987) (lf 15033172032) (lf 2080595987) (lf 2080595987)) (node (lf 1613893) (lf 1153011673955860492) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 140753059151976) (lf 15638257831) (lf 15638257831)) (lf 3309863)) (node (node (lf 1368199) (lf 9371900864724097204300) (lf 1368199) (lf 1368199)) (node (lf 13758931085) (lf 738671706507608084) (lf 13758931085) (lf 13758931085)) (lf 13503521126143666995278) (lf 3309933))) (node (node (node (lf 79791760605864921497911300) (lf 878296495940796446) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384593) (lf 116010422566962) (lf 1384593) (lf 1384593)) (node (lf 5973385289) (lf 140753058922600) (lf 5973385289) (lf 5973385289)) (lf 17181868264)) (node (node (lf 9731956877) (lf 138549069316126) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 846774595607740424) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821409) (lf 1098971775351849002) (lf 17248821409) (lf 17248821409)) (lf 17248952545)) (node (node (lf 105014166282383) (lf 139651667968076) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 1071933684510556172) (lf 1630279) (lf 1630279)) (lf 16175145189) (lf 3506497)) (node (node (lf 11342766217) (lf 950357387305697292) (lf 11342766217) (lf 11342766217)) (node (lf 131405532684431) (lf 140747420925972) (lf 131405532684431) (lf 131405532684431)) (lf 9372026984762366017742) (lf 3309941)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 116009618112550) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16175079569) (lf 765703206855852070) (lf 16175079569) (lf 16175079569)) (lf 1974509)) (node (node (lf 7453250302387237781643) (lf 112163272884288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 140751649931332) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810635) (lf 8707664933691781955620) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548)) (node (node (lf 12013756563) (lf 116559775957036) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198964) (lf 1153052355618258952) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 1153055656971763762) (lf 1876069) (lf 1876069)) (lf 3293455)) (node (node (lf 1466531) (lf 6862963501421172195358) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 6567779558648170446862) (lf 13490512009) (lf 13490512009)) (lf 62129722662989) (lf 3440975))) (node (node (node (lf 4630683653) (lf 13087637548) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 17181696160) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762089264516544363790356) (lf 140748898172970) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329300533)) (node (node (lf 918813498284261508) (lf 9664200720) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 738678308946083848) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 1153029267752779812) (lf 8389402717) (lf 8389402717)) (lf 139104664527037)) (node (node (lf 10671546515) (lf 109963645616186) (lf 10671546515) (lf 10671546515)) (node (lf 2089151) (lf 103364831576076) (lf 2089151) (lf 2089151)) (node (lf 15906676933) (lf 882809993186279486) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 8412490009117514285188) (lf 1008905279020466228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634004080183119200394) (lf 747685509006147604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130307497500845) (lf 3539297))) (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (node (lf 1958055) (lf 950357389318963242) (lf 1958055) (lf 1958055)) (node (lf 581655) (lf 127555966599272) (lf 581655) (lf 581655)) (lf 16443416757)) (node (node (lf 13892706443) (lf 9298113855443775946768) (lf 13892706443) (lf 13892706443)) (node (lf 12752044182) (lf 8560027915313891016712) (lf 12752044182) (lf 12752044182)) (node (lf 2089183) (lf 1071960076548161574) (lf 2089183) (lf 2089183)) (lf 1153061709118423230)) (node (node (lf 10671579275) (lf 112163608428616) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 765688906225369100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 140753864458356) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 31338833174565) (lf 122606285029384) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629957) (lf 1153011674492731412) (lf 130306960629957) (lf 130306960629957)) (lf 140203907735783) (lf 3342703))) (node (node (node (lf 900799099506311300) (lf 954870333990141982) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174653609) (lf 1099000916571226162) (lf 16174653609) (lf 16174653609)) (node (lf 729161) (lf 1099009161700474990) (lf 729161) (lf 729161)) (lf 2056315)) (node (node (lf 1187983) (lf 102265856147496) (lf 1187983) (lf 1187983)) (node (lf 105015911276715) (lf 882780298319167496) (lf 105015911276715) (lf 105015911276715)) (node (lf 942183) (lf 1044938479052324906) (lf 942183) (lf 942183)) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 138552290541646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512007) (lf 882808890453426188) (lf 13490512007) (lf 13490512007)) (lf 16175145129) (lf 3195205)) (node (node (lf 15637749925) (lf 1062972117002059788) (lf 15637749925) (lf 15637749925)) (node (lf 16174932173) (lf 1062952876085444628) (lf 16174932173) (lf 16174932173)) (lf 1657386792662171752) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 878304191582781456) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 116010423418930) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069697327248) (lf 1044926383753330726) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2105585)) (node (node (lf 24740152582149) (lf 138551552344128) (lf 24740152582149) (lf 24740152582149)) (node (lf 64325255864371) (lf 720652915320127496) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056415) (lf 103365099323428) (lf 2056415) (lf 2056415)) (lf 1711436585663037532)) (node (node (lf 5704687637) (lf 139649520484396) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 8707502790911056789516) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 129754989428792) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 88255274414891845003001860) (lf 7822338308443889827870) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 765690005736996878) (lf 128107668906181) (lf 128107668906181)) (lf 62129722466349) (lf 3490133))) (node (node (node (lf 11074084997) (lf 13087752250) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 1004400584444756004) (lf 12684992653) (lf 12684992653)) (node (lf 9003002018649834406084) (lf 1062947379332612146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 112434676543674628493180980)) (node (node (lf 918828891648401540) (lf 116557896908816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460757) (lf 87970057486344) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101305045) (lf 1153051257985663012) (lf 15101305045) (lf 15101305045)) (lf 9445872513900345000124)) (node (node (lf 1237127) (lf 123157785346106) (lf 1237127) (lf 1237127)) (node (lf 175926223028280) (lf 1071944681640542220) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 140750240579646) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 1324080283297005574) (lf 1080966172667019322) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12249124504285601153036) (lf 103364831641620) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 8855504637150434525356) (lf 3309923))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (node (lf 16040419495) (lf 950363986388828202) (lf 16040419495) (lf 16040419495)) (node (lf 1777863) (lf 17181409440) (lf 1777863) (lf 1777863)) (lf 9298262528114529304756)) (node (node (lf 7600770206283894702214) (lf 102265185058846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639465) (lf 846767998537875464) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457348696) (lf 801734195918815274) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249067261)) (node (node (lf 837756402512576650) (lf 131954818023496) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 801717703244398604) (lf 125908377215173) (lf 125908377215173)) (lf 13282160193960349040680) (lf 3162419)) (node (node (lf 57728185999399) (lf 1004407179635572744) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 846774596413046804) (lf 1695823) (lf 1695823)) (lf 16175194319) (lf 3457393))) (node (node (node (lf 900812294115631236) (lf 1144021518340046878) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1466419) (lf 134154579509304) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 747687701855387684) (lf 15101272265) (lf 15101272265)) (lf 8523833403)) (node (node (lf 10805715085) (lf 113260972589096) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 855787292420718600) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 140750106214442) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 123156108132496) (lf 138552693194836) (lf 123156108132496) (lf 123156108132496)) (node (lf 8486430125394151096454) (lf 1098981672567603212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742763) (lf 3342661)) (node (node (lf 1400875) (lf 950352989393338382) (lf 1400875) (lf 1400875)) (node (lf 13893181585) (lf 1153055654958497812) (lf 13893181585) (lf 13893181585)) (lf 132507192107241) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 10994736881380117200906) (lf 950352989795991572) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16174915785) (lf 103365100175396) (lf 16174915785) (lf 16174915785)) (lf 17248952559)) (node (node (lf 9597722763) (lf 1135014320561684532) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 134154580099188) (lf 12550840499) (lf 12550840499)) (node (lf 761883) (lf 765702100364902436) (lf 761883) (lf 761883)) (lf 17114816755)) (node (node (lf 1319057) (lf 139649252048936) (lf 1319057) (lf 1319057)) (node (lf 9224227824150619963546) (lf 1098981672299167752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 140749434191922) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 303139) (lf 138554572243056) (lf 303139) (lf 303139)) (node (lf 12101460469257547055112) (lf 720657313769357326) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 15906726059) (lf 3490121))) (node (node (node (lf 872488965) (lf 1080971122617221136) (lf 872488965) (lf 872488965)) (node (lf 12684992683) (lf 14966816928) (lf 12684992683) (lf 12684992683)) (node (lf 1745107) (lf 93469226237994) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 9887797121270329483274) (lf 1144046259834699888) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64325255864357) (lf 1152998479547695112) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056395) (lf 855787294299766820) (lf 2056395) (lf 2056395)) (lf 139105067245757)) (node (node (lf 116558232961156) (lf 113261777895476) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564859) (lf 7231790286609372577804) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 1062957271447273528) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 99517145063557) (lf 900812289283194920) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663051) (lf 882808890587643918) (lf 1663051) (lf 1663051)) (lf 139104396091627) (lf 3318163))) (node (node (node (lf 11074183301) (lf 13690830915) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1004407181514620964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729159) (lf 107762877497400) (lf 729159) (lf 729159)) (lf 139104664576213)) (node (node (lf 87420906365067) (lf 756683906530738192) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098977826827436180) (lf 1098966279136378888) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353229) (lf 103365233541158) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529118)) (node (node (lf 1261056277933637640) (lf 13690830912) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1614019) (lf 846766899294666764) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1062977068025610344) (lf 7449927719) (lf 7449927719)) (lf 3162407)) (node (node (lf 1384615) (lf 9298239979323086733370) (lf 1384615) (lf 1384615)) (node (lf 112713566560397) (lf 140748226986004) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574827) (lf 3178861))) (node (node (node (lf 4899086345) (lf 16913031292) (lf 4899086345) (lf 4899086345)) (node (lf 1417385) (lf 1071972721200316458) (lf 1417385) (lf 1417385)) (node (lf 1630359) (lf 140750643003460) (lf 1630359) (lf 1630359)) (lf 16443580633)) (node (node (lf 149534722342920) (lf 116558836432926) (lf 149534722342920) (lf 149534722342920)) (node (lf 105016045559987) (lf 765686707202113544) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345474209) (lf 882798990016839722) (lf 141302345474209) (lf 141302345474209)) (lf 141304358904033)) (node (node (lf 10551960982613777367054) (lf 123158993305676) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 882782497342423052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175145191) (lf 3408193)) (node (node (lf 57728185999369) (lf 1004392886252634124) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 855765297222058004) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114718439) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 9663963152) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 140751649538068) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174915729) (lf 1071946882005975076) (lf 16174915729) (lf 16174915729)) (lf 16175177961)) (node (node (lf 10403045515) (lf 1080971125435793466) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 140751649882174) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608356753915930) (lf 846774597486788644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16846250171)) (node (node (lf 10403094675) (lf 109962706092076) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021037) (lf 8781695088973470040072) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 1098981675117740082) (lf 1990851) (lf 1990851)) (lf 3293453)) (node (node (lf 1351843) (lf 6862945487022662680606) (lf 1351843) (lf 1351843)) (node (lf 13490512069) (lf 765699907113009166) (lf 13490512069) (lf 13490512069)) (lf 15772246187) (lf 3490125))) (node (node (node (lf 2483134469) (lf 13087522846) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 129756533358700) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1062942981286101034) (lf 1744981) (lf 1744981)) (lf 68727329415253)) (node (node (lf 112711552868493) (lf 94567664025616) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996995733) (lf 846758102933078024) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810525) (lf 1071960076413943844) (lf 1810525) (lf 1810525)) (lf 141304224653501)) (node (node (lf 116560313360516) (lf 138550545711156) (lf 116560313360516) (lf 116560313360516)) (node (lf 17114325179) (lf 747685508469276684) (lf 17114325179) (lf 17114325179)) (node (lf 15638241477) (lf 1099008059235991608) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 125906229436549) (lf 7822338313941447966760) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980235) (lf 1098981672701820942) (lf 13758980235) (lf 13758980235)) (lf 139104396091565) (lf 3473761))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (node (lf 1958059) (lf 950352991003951142) (lf 1958059) (lf 1958059)) (node (lf 679959) (lf 17181179960) (lf 679959) (lf 679959)) (lf 16980549813)) (node (node (lf 113810124972175) (lf 7822320286348798918672) (lf 113810124972175) (lf 113810124972175)) (node (lf 12752142502) (lf 738665109437841416) (lf 12752142502) (lf 12752142502)) (node (lf 778271) (lf 882808892198256678) (lf 778271) (lf 778271)) (lf 115457101795695841518534718)) (node (node (lf 2080595979) (lf 16107044928) (lf 2080595979) (lf 2080595979)) (node (lf 46734412161093) (lf 747674507715854348) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 1071986466303623276) (lf 16040911047) (lf 16040911047)) (lf 3326247)) (node (node (lf 1892519) (lf 8855446073854818779212) (lf 1892519) (lf 1892519)) (node (lf 15906611405) (lf 846766899831537684) (lf 15906611405) (lf 15906611405)) (lf 13503584176538450182222) (lf 3342701))) (node (node (node (lf 110512261111941) (lf 878304192522305566) (lf 110512261111941) (lf 110512261111941)) (node (lf 1974441) (lf 122607492333618) (lf 1974441) (lf 1974441)) (node (lf 729173) (lf 1071986464424575084) (lf 729173) (lf 729173)) (lf 17181868248)) (node (node (lf 9731956877) (lf 139648580960286) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 1153019370268934152) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445746397716005191840) (lf 140748897321002) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1157564759124345056)) (node (node (lf 8191075032088930599054) (lf 116562057658446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 1098955282677432332) (lf 5302198343) (lf 5302198343)) (lf 15638241481) (lf 3522881)) (node (node (lf 15637749927) (lf 116011094343692) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092016033906830) (lf 855787293226024980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 878288798419763216) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 122606687879206) (lf 1417261) (lf 1417261)) (node (lf 1080987069697327304) (lf 801732003874881574) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 17248952553)) (node (node (lf 1155085) (lf 131952334995520) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1099008065611399276) (lf 1482805) (lf 1482805)) (node (lf 2056413) (lf 8781451909986754379812) (lf 2056413) (lf 2056413)) (lf 1711436586065756268)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 138551150198956) (lf 1153055654153191432) (lf 138551150198956) (lf 138551150198956)) (node (lf 7315726437) (lf 104466221613112) (lf 7315726437) (lf 7315726437)) (lf 3375377)) (node (node (lf 1351717) (lf 9371720695450234617886) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 846766899428884494) (lf 128106595147913) (lf 128106595147913)) (lf 62129722662957) (lf 3457359))) (node (node (node (lf 4630814725) (lf 12080930868) (lf 4630814725) (lf 4630814725)) (node (lf 12684992677) (lf 950352990869733412) (lf 12684992677) (lf 12684992677)) (node (lf 102762974726248130400632852) (lf 97867272749106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329169461)) (node (node (lf 7527046280383705464964) (lf 109960827043856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 747685508200841224) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241820749) (lf 8781695104366632828964) (lf 6241820749) (lf 6241820749)) (lf 139104664395965)) (node (node (lf 1237139) (lf 112162668904506) (lf 1237139) (lf 1237139)) (node (lf 17114325151) (lf 882793497290637324) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 1044939579771912254) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 8412526037914533249156) (lf 1144013269854847028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 765699907515662356) (lf 1679437) (lf 1679437)) (lf 139104127393965) (lf 3162467))) (node (node (node (lf 9597689991) (lf 15033983072) (lf 9597689991) (lf 9597689991)) (node (lf 1564815) (lf 116009885696042) (lf 1564815) (lf 1564815)) (node (lf 974871) (lf 129754989854828) (lf 974871) (lf 974871)) (lf 139104664461525)) (node (node (lf 10671480967) (lf 92369580261406) (lf 10671480967) (lf 10671480967)) (node (lf 104465551376534) (lf 8781388844198808289288) (lf 104465551376534) (lf 104465551376534)) (node (lf 1826975) (lf 1098981674312433702) (lf 1826975) (lf 1826975)) (lf 9445881521099197104318)) (node (node (lf 12550660251) (lf 113263120072776) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 846770197829599244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129454227497) (lf 1153051260133146692) (lf 62129454227497) (lf 62129454227497)) (lf 3309867)) (node (node (lf 22542605918217) (lf 950352988990685192) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 846767999343181844) (lf 130305886822541) (lf 130305886822541)) (lf 16175194343) (lf 3375473))) (node (node (node (lf 7379454313395251101828) (lf 1080971123556745246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174653585) (lf 14161510456) (lf 16174653585) (lf 16174653585)) (node (lf 15101272277) (lf 140753461575790) (lf 15101272277) (lf 15101272277)) (lf 8523849851)) (node (node (lf 9731940489) (lf 11274813480) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 1044909887320424456) (lf 105015911276699) (lf 105015911276699)) (node (lf 106994141370981130044981282) (lf 1062952877561839658) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 139651802185806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 1044938477039058956) (lf 15503843527) (lf 15503843527)) (lf 15638012073) (lf 3227973)) (node (node (lf 128104447385737) (lf 1098994316951322636) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214353) (lf 1098981673104474132) (lf 13893214353) (lf 13893214353)) (lf 202317723713644) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 107212047908880) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 122607493185586) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069697294480) (lf 1062940782262845478) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 1990771)) (node (node (lf 42334217707533) (lf 1135017070347386952) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 630578718380752904) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826971) (lf 1044925280483213348) (lf 1826971) (lf 1826971)) (lf 141304224768245)) (node (node (lf 10182981059645083369476) (lf 102266661453876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738356244511) (lf 720657313635139596) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852630117) (lf 134153036005432) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 88255274414894044026257412) (lf 8855446048566051340318) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 846770197963816974) (lf 128106595131529) (lf 128106595131529)) (lf 68726792233005) (lf 3539285))) (node (node (node (lf 13221568645) (lf 1335360) (lf 13221568645) (lf 13221568645)) (node (lf 15906349229) (lf 116009483042852) (lf 15906349229) (lf 15906349229)) (node (lf 8117540287063797563540) (lf 1098976176351641650) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724936101521842143284)) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 103364831543304) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305037) (lf 1153055656032239652) (lf 15101305037) (lf 15101305037)) (lf 9445872513899808129212)) (node (node (lf 3825377289) (lf 131953878499386) (lf 3825377289) (lf 3825377289)) (node (lf 21475369022) (lf 1098966279404814348) (lf 21475369022) (lf 21475369022)) (node (lf 9003074085041038983332) (lf 1044942878306795588) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227941)) (node (node (lf 1324114368224616482) (lf 7822338323837052616762) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13758980293) (lf 882793497827508244) (lf 13758980293) (lf 13758980293)) (lf 9298240007368015970476) (lf 3178857))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (node (lf 16040419471) (lf 950367284923760682) (lf 16040419471) (lf 16040419471)) (node (lf 1777815) (lf 1062953976402378814) (lf 1777815) (lf 1777815)) (lf 8523800691)) (node (node (lf 1187857) (lf 10603724830) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 8560036922513145774088) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457348696) (lf 846774597889441834) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304359002353)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 846774595876175884) (lf 125908377247941) (lf 125908377247941)) (lf 108807456308923179341512744) (lf 3195187)) (node (node (lf 57727112241161) (lf 140751649439752) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339946054) (lf 8707664924895688933396) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 140203773485263) (lf 3482023))) (node (node (node (lf 1138699) (lf 900827139132686376) (lf 1138699) (lf 1138699)) (node (lf 63225878437907) (lf 134155384815672) (lf 63225878437907) (lf 63225878437907)) (node (lf 1843417) (lf 846768000416923684) (lf 1843417) (lf 1843417)) (lf 17114833147)) (node (node (lf 1187981) (lf 116559507521576) (lf 1187981) (lf 1187981)) (node (lf 138001260109995) (lf 882808890184990728) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 9003074050948594499626) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 15033704606) (lf 139652204838996) (lf 15033704606) (lf 15033704606)) (node (lf 1646665) (lf 140750105968652) (lf 1646665) (lf 1646665)) (lf 7449960491) (lf 3375433)) (node (node (lf 10994520700901422022666) (lf 116011094360078) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16175079631) (lf 747687708834709540) (lf 16175079631) (lf 16175079631)) (lf 16175194349) (lf 3506557))))) (node (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 116011094409236) (lf 12550774955) (lf 12550774955)) (node (lf 13758963857) (lf 882795697656070180) (lf 13758963857) (lf 13758963857)) (lf 1974511)) (node (node (lf 10403029131) (lf 900827140340645946) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 17181409363) (lf 12148170899) (lf 12148170899)) (node (lf 1007691) (lf 846770199440212004) (lf 1007691) (lf 1007691)) (lf 17114816747)) (node (node (lf 1204243) (lf 98967589650476) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 140750105935880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 855787295239290930) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 319523) (lf 139654083887216) (lf 319523) (lf 319523)) (node (lf 12101532526851584983048) (lf 846758103335731214) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 16846282987) (lf 3375437))) (node (node (node (lf 1409359877) (lf 1135014318145765392) (lf 1409359877) (lf 1409359877)) (node (lf 11611234445) (lf 122608298491966) (lf 11611234445) (lf 11611234445)) (node (lf 1728707) (lf 103365502828586) (lf 1728707) (lf 1728707)) (lf 16846315699)) (node (node (lf 9887797121270128132100) (lf 1144052856904466556) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864341) (lf 720654014831771656) (lf 64325255864341) (lf 64325255864341)) (node (lf 1663131) (lf 882808892064038948) (lf 1663131) (lf 1663131)) (lf 141304224719085)) (node (node (lf 116560313360530) (lf 116560312827956) (lf 116560313360530) (lf 116560313360530)) (node (lf 12819325087) (lf 8707529812508821061644) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 140750642249784) (lf 6778560549) (lf 6778560549)) (lf 3473689)) (node (node (lf 125906229469349) (lf 1080956277062369320) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302231115) (lf 1044938477173276686) (lf 5302231115) (lf 5302231115)) (lf 139104127639757) (lf 3375457))) (node (node (node (lf 13221666949) (lf 13691805772) (lf 13221666949) (lf 13221666949)) (node (lf 1400999) (lf 1062972118612672548) (lf 1400999) (lf 1400999)) (node (lf 974937) (lf 127554087092280) (lf 974937) (lf 974937)) (lf 139104664576181)) (node (node (lf 9731956875) (lf 7822176171160722800656) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319459988) (lf 140748226887688) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794719) (lf 1044926379994841126) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 1261056277933621256) (lf 13825065024) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1630403) (lf 7231862344203410636812) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1071984267280367720) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 11342766215) (lf 1080977167783411776) (lf 11342766215) (lf 11342766215)) (node (lf 130305886871693) (lf 6272631656766815633428) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574799) (lf 3195245))) (node (node (node (lf 40134926016521) (lf 17046986878) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417361) (lf 1098994318964588586) (lf 1417361) (lf 1417361)) (node (lf 999917878626533526) (lf 1062977066146562152) (lf 999917878626533526) (lf 999917878626533526)) (lf 17248887001)) (node (node (lf 149534722326536) (lf 123155906297886) (lf 149534722326536) (lf 149534722326536)) (node (lf 105016045559979) (lf 846770197561163784) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248821465) (lf 1044928579018096682) (lf 17248821465) (lf 17248821465)) (lf 17249050865)) (node (node (lf 88521357615247) (lf 131955086458956) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670170696942895236) (lf 1044912086343680012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257865) (lf 3440961)) (node (node (lf 11342766245) (lf 950352989259120652) (lf 11342766245) (lf 11342766245)) (node (lf 16040714439) (lf 1062930883168108564) (lf 16040714439) (lf 16040714439)) (lf 16040911055) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 116009483894820) (lf 12550758539) (lf 12550758539)) (node (lf 16175079625) (lf 1098968479770247204) (lf 16175079625) (lf 16175079625)) (lf 17248952557)) (node (node (lf 11476885643) (lf 1144021520219095098) (lf 11476885643) (lf 11476885643)) (node (lf 16308986035) (lf 1062965523690389572) (lf 16308986035) (lf 16308986035)) (node (lf 1827037) (lf 7231925407792333471780) (lf 1827037) (lf 1827037)) (lf 9372081034555501134010)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 139100905971885) (lf 1153049057083326472) (lf 139100905971885) (lf 139100905971885)) (node (lf 1597603) (lf 140750106279986) (lf 1597603) (lf 1597603)) (lf 3326221)) (node (node (lf 1368227) (lf 756691603112132638) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 103364831592462) (lf 128106595147973) (lf 128106595147973)) (lf 9224444023324234301610) (lf 3359055))) (node (node (node (lf 4630618117) (lf 11275624488) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 129757338665068) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 1071950180540858410) (lf 64327135043605) (lf 64327135043605)) (lf 68727329415221)) (node (node (lf 112711552835717) (lf 98965710602256) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460787) (lf 8559955857719852957704) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510321749) (lf 1098981674178215972) (lf 6510321749) (lf 6510321749)) (lf 141304224522429)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 765699906978791436) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241445) (lf 140753326932024) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 6641602578041397330052) (lf 9371783753541599313964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772278987) (lf 140750105985038) (lf 15772278987) (lf 15772278987)) (lf 139104127590605) (lf 3490145))) (node (node (node (lf 1006706695) (lf 15033172003) (lf 1006706695) (lf 1006706695)) (node (lf 1564839) (lf 116011094556710) (lf 1564839) (lf 1564839)) (node (lf 778263) (lf 104466222415934) (lf 778263) (lf 778263)) (lf 16443547861)) (node (node (lf 13892722831) (lf 9298059812248247402512) (lf 13892722831) (lf 13892722831)) (node (lf 12752142486) (lf 846766899026231304) (lf 12752142486) (lf 12752142486)) (node (lf 1843423) (lf 1044938478783889446) (lf 1843423) (lf 1843423)) (lf 141304358985919)) (node (node (lf 3959676955) (lf 16912449600) (lf 3959676955) (lf 3959676955)) (node (lf 55530505183301) (lf 846767998806310924) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 140753327587436) (lf 15503777959) (lf 15503777959)) (lf 3162411)) (node (node (lf 15503515783) (lf 9298240000213807661152) (lf 15503515783) (lf 15503515783)) (node (lf 14832738445) (lf 8707601874500905631764) (lf 14832738445) (lf 14832738445)) (lf 140203907735787) (lf 3162479))) (node (node (node (lf 110512261177481) (lf 900827138461597726) (lf 110512261177481) (lf 110512261177481)) (node (lf 1974417) (lf 1062965522482430002) (lf 1974417) (lf 1974417)) (node (lf 6510288969) (lf 1099008062188847212) (lf 6510288969) (lf 6510288969)) (lf 16376463576)) (node (node (lf 10805715087) (lf 94569274638376) (lf 10805715087) (lf 10805715087)) (node (lf 103916399583387) (lf 103363220275208) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 855787294702420010) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 123159127523406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 140746884055052) (lf 13893181639) (lf 13893181639)) (lf 15638241449) (lf 3547567)) (node (node (lf 128104447402121) (lf 122608164110348) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214409) (lf 882808890990297108) (lf 13893214409) (lf 13893214409)) (lf 62129856946281) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 878294295977984016) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 116009886548010) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008919579920498832) (lf 91270202982438) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 17248952553)) (node (node (lf 24740152582155) (lf 131948912074816) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579237) (lf 1099008066416705644) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810587) (lf 9002812838871671652388) (lf 1810587) (lf 1810587)) (lf 1711436586065756252)) (node (node (lf 5704425491) (lf 131952938975276) (lf 5704425491) (lf 5704425491)) (node (lf 1135011022429913260) (lf 639588116658765836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7852597349) (lf 107764756545592) (lf 7852597349) (lf 7852597349)) (lf 3440913)) (node (node (lf 29140078370853) (lf 810734798640676894) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 1153011674090078222) (lf 15638012101) (lf 15638012101)) (lf 68727060930637) (lf 3539279))) (node (node (node (lf 9463472261) (lf 13087703092) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 1004396186398179364) (lf 11611185293) (lf 11611185293)) (node (lf 121510330671253) (lf 103366039699506) (lf 121510330671253) (lf 121510330671253)) (lf 13724936101522781798452)) (node (node (lf 918828891648401546) (lf 112159850332176) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915996881045) (lf 765699906710355976) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369941) (lf 8781713118765142343716) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345131228)) (node (node (lf 10671546503) (lf 113262180548666) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 1044923083876270092) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 1062953978281427006) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 8412526040113556504708) (lf 8265096207105371308084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 801728704534691860) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167116) (lf 3195235))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (node (lf 1958079) (lf 116011094589482) (lf 1958079) (lf 1958079)) (node (lf 1777875) (lf 130854501482606) (lf 1777875) (lf 1777875)) (lf 139104664461493)) (node (node (lf 13892706439) (lf 94568603549726) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542185) (lf 1153011673687425032) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 140750106181670) (lf 1843297) (lf 1843297)) (lf 1153061708313116862)) (node (node (lf 12550627475) (lf 116561655005256) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 9002776796880513089548) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 1153052359644790852) (lf 62129453998121) (lf 62129453998121)) (lf 3326251)) (node (node (lf 57727112241189) (lf 116011094310920) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 846770198366470164) (lf 130306960629901) (lf 130306960629901)) (lf 140203907735759) (lf 3408241))) (node (node (node (lf 900812293645844612) (lf 1134996726899245086) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16174620817) (lf 14966816824) (lf 16174620817) (lf 16174620817)) (node (lf 14564368585) (lf 140753864228980) (lf 14564368585) (lf 14564368585)) (lf 8389615675)) (node (node (lf 9731940489) (lf 109962437656616) (lf 9731940489) (lf 9731940489)) (node (lf 105015911211163) (lf 1062924286098341896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892581) (lf 1071960076816597034) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 123705863954577) (lf 123159530176596) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893165191) (lf 1062952875548573708) (lf 13893165191) (lf 13893165191)) (lf 8855486620552901755048) (lf 3260741)) (node (node (lf 15637749897) (lf 140751649472524) (lf 15637749897) (lf 15637749897)) (node (lf 15101190345) (lf 140750106034196) (lf 15101190345) (lf 15101190345)) (lf 202317723713640) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 900827137522073616) (lf 1597587) (lf 1597587)) (node (lf 1351139264859291684) (lf 14161281080) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1080987069563076752) (lf 1098969579281874982) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 7852679219)) (node (node (lf 9887652990688889487364) (lf 1144024269602144328) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987412517) (lf 846753704886501384) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728715) (lf 1062939679261130788) (lf 1728715) (lf 1728715)) (lf 141304224768237)) (node (node (lf 117110136283283) (lf 12080119860) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 6051198665889813790732) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315693637) (lf 17181409336) (lf 7315693637) (lf 7315693637)) (lf 3293461)) (node (node (lf 99517413531813) (lf 6862999535715749363752) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143177) (lf 846774596010393614) (lf 15638143177) (lf 15638143177)) (lf 110016824881924623630630956) (lf 3359067))) (node (node (node (lf 10000375941) (lf 1597504) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 122606552809508) (lf 15906218125) (lf 15906218125)) (node (lf 9003002018649834406036) (lf 140749435043890) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980549875)) (node (node (lf 43432789811215) (lf 131951059927056) (lf 43432789811215) (lf 43432789811215)) (node (lf 846776247694688404) (lf 882793497022201864) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980386013) (lf 765703199876530214) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 1261038683465875464) (lf 138550948364346) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 175926223028280) (lf 140748226920460) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892455) (lf 1062957276816310340) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 10847144904496058220550) (lf 8855355991966666555450) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906480331) (lf 1044923084413141012) (lf 15906480331) (lf 15906480331)) (lf 9298226494919463764140) (lf 3211625))) (node (node (node (lf 13355835527) (lf 16912449571) (lf 13355835527) (lf 13355835527)) (node (lf 16040386703) (lf 1044951123436044330) (lf 16040386703) (lf 16040386703)) (node (lf 1728711) (lf 1071961175657136190) (lf 1728711) (lf 1728711)) (lf 8523800679)) (node (node (lf 9346855575561) (lf 109961766567966) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 8707610875103090622472) (lf 1531963) (lf 1531963)) (node (lf 193520556818520) (lf 8707664936990316838954) (lf 193520556818520) (lf 193520556818520)) (lf 141304359002337)) (node (node (lf 10551960965571011592206) (lf 139651399532616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 8707664920497642422284) (lf 117111747289221) (lf 117111747289221)) (lf 13282128667113555558440) (lf 3359035)) (node (node (lf 31338833158153) (lf 950340894631034892) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322848423038629232654) (lf 9002812830075578630164) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 17114718443) (lf 3506545))) (node (node (node (lf 1006739467) (lf 1080971124227833896) (lf 1006739467) (lf 1006739467)) (node (lf 11289668610479358230546) (lf 116011631607876) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1777865) (lf 8560036937906308562980) (lf 1777865) (lf 1777865)) (lf 16980599027)) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (node (lf 7010609527555859234970) (lf 1044938476770623496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 103366038847538) (lf 1876131) (lf 1876131)) (lf 3178761)) (node (node (lf 123156108132496) (lf 131956428636256) (lf 123156108132496) (lf 123156108132496)) (node (lf 57730333745221) (lf 1153029266142167052) (lf 57730333745221) (lf 57730333745221)) (lf 16040960235) (lf 3408201)) (node (node (lf 10994736881380184383522) (lf 122608164126734) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15101190289) (lf 765702107344224292) (lf 15101190289) (lf 15101190289)) (lf 16175194345) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p29387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fe325843e9abf055426a8d5f1c7605d270ec6e71c39380e26286bc8f5f1ebc3d8876b068137a62668de89bd70c74098833b1bd6380a74ece050ec93a6e19481551ace3a5274cc3231ac7132c6b14e0f8996383a74bc121023e008274ac4d5027205540ba4e9389861afa748c3a909553a3e25383d89d1b0e4c2334e7b898e12cc33a8e7a9d17091c1664d639ac60582744c3a9083d377e1948dde9d0f200419e4e8588420d34218476d8ede1db2741c8070f2b1f743ca4e8180ca2aea73fc065028939f632c84c30d7539ee3638e2109b9384e3468e129cf30a9c0a04e13864a0c0c182828f1c2539de2a585768b4b15ac2d285109ceb114c0a04e7380ca05022d2c5a50d021ada738c52f0361136e23784da887f130c21f4e3b8196060a396c7630ed6200c3d8872d0f5e38ec0b04e6f88fa37262128dc889b3136409887b302c21cde3b787369cdb0a14735c325059d39a66208c59054a3012733c47d0cd9399625486ba9cc71eac392c7ef0e491fde3fc87f70d3139863b1876b10061ec439687af02c2121426e4de99bda0582400cde9100138ae715872c9cbf1a1c34285109cbb00fc09180170171396e29485769cb31094260843e9caf109421f435786ae10ea72ac5290b71394e1d283d89ca3109421d4e4f8f621eba726c1311c05392e18d833c80f7134c19b85d90dad01e603c800500f5392626983370da5391e25f86ba9c8b0c747018e438e5a200c720c763067917ee2a385290bf538fe36d866c9c7b0ccc69d4e3b8892137271cc5530ce138de320864f0bcb177c2f285109c6b0ccc36946518c8619442884e33850a0bfa718c6770d2d38be34b8e2d8fee1fe43b2833c9bef132c6fb4e2b90061e9a6fbc4dd0f4e200c39688011bed37ee2658dfa9bf311b42108df89c533574713c33b1c4b1ebc3d8876a9c2b12bc70a4e2388fe15c43384e218f4e387e40188009c3b13142d586bc9c370c9c70cc1391c2f0a141674e158236158a708c32709aa3842709c2110a21384609c8d5e9c1f1b1c706c8011006382e3b1833a9bf712cc6f38dfb0fee111c3fc87a909b938262678dee9c0f0cc41674e058ff21fda701c4cd063a053c0b04e018f361ec43fe86968f330e2c3cc87f90efd37fe34b8d6f1ab937f615782ce8ac7108423484350ac635726fdc4cb0cea379c36387f70ff220126fcc43502861c8e3cc87f90e4537de0b084550d8d37be23e8dee9beb1a5c26e8d6f9ade1fda6f9c0bf01c937c631f86490a211cd63d887349bdf12fc37484ec9bdb0cec6f5c72d1bd3200c3b14de78cea1a5a6f2c6531bc711e43364199806a06626f0c4c106ae10f23a2c06b0e8a1fc437f454f8a9e119a6efc6890da5377601f80b88e531ec43944ddb8e561ce26ecc5290b75375e07580b0846716140448233042506f62a281bc9bab023c25540bb8a621aea05bc0b7000e02ea6e9c47f08cd374608781229b9b064c6e64dcf8afa372a6e6c10f056a360a6e5c0830401372625d843e9b8f11fc2ba866e837b06140e981bc9b8b0d0c1db8354878b12ac04583c50171370e3a787388ef31e943bc4dc19b3a1ce26dfc3c707ae12aa6dec10f1b7700fc0914db98a86157a6dbc57b0b4536d61b980209b6702040534db1868610bc1a94daf88ee119a6d6c52b0aed36ae0238439025536a61c785768bf717ec2bb4da78afe16e20abc15902ae0082384c7f30e1136963a986f3037d368e0c382808de31bc400147e78fce1fcc3df4369868a0f541b4475b8686148c217835487a7063402282b7036d0f0e1e983c309551cae3f8875a8dfb0514360c6fd0e551ae635c84950d81368602f84669b3f0d141b44d7d8a8e15da3f4c7770fa31f443f446ef8212187c0c587710dde1d6c1414241831a010412081ae8f9b06346be46fb8df61f326cec7f10e89170604083b70b82080a6cdc18d009214ec0da4d998a3a0d0c01783b706aa18d42d14d978f8a16823a4c7450dde1ef42ad46f38de61d221f5c34700be0fac2a6837a83ff15ec0ff4d958b6e364e2c085830955073e2888021039e008409d82d29b23005c10582929b1f1d1c3a8c7f30ea109fe084827e9b1b1d3c3834d8b868a012429d83649b130d14024853b06cd1c7e0c381bc8def1bdc38f474f8fe21d3a3aec7f30eb9361e22e82d28e1b1e943864d858e161dd63f687749b07189414941c3830e070a6c0c18d009214ec0d9473d8fda1cf26bfc58d0122084a6bec5390c4a0a4c00481b68f731bcc3dc84f48b8316843a787f10f8916f62de84f90b8106fe0c48053037d35ee401872c9af332a41548bf08b1301442c447838fba1e0a6bbc4cf084a11d42334d75899e11f437584ec8737022411380b0871f0e6c1c784668b0f161c2f5468d8d1a1a2c2884d739ac205d46b8c153004116262a181c08b0f16242c384aa8ac71ea42b0c7f90f3113be2b184ef0ac135be3fc87a89adb0ec41f6444f88aa113c3634d6b8d06081c18683049ad31a0c35f4d6789a61a2436c825d0609359634486270525358e36383018e6a1ec440442ff860212a417f459f8af6167a6b0c13302a205d22d3c5a70b5e14422d4c5a90b6214426afc15502dd35762638469095e13726adc4c708e2137a6acc4b1168f131c26cc47109b1022e043808b09552b460c2819895432b44016802915412b465a3802515a132de28f8527196d) (ReplayFast.packedGroup 6 0x1afa7c6c5730ce1365e27a8d969e271b6c7894f8b851e18a27c4c0dd02fd3e1e2b785109f0b0ea41f64f838a76367a7c0c6e71c453dfe3ca87ac9efb12240af4f7b86de106a7bcce1f0f1e19d42e386c508a20f8a7bbc57f0b751e661a684b50f3210ca7bac5c30d893dce1918ee29dd73bac34947318e4a1cc2360c6c10ffd3dc63d587ef07153db609c8f6c9edf0db405f87310fde0e2273ac38b071210bc73a4f6d866205ba7b5c4b7023618d421a4f698c9639427b3c139066a0b3a7b2c4a507b107260e485509ec70cd436c4f618aea15bc1b24f5f80e600440914f5d8f2a1cca7adcedf09551e6e315879a9eb315d43354f578aa60e8a7aac03f01611c8e391813e9e3b0cc478e4289851218a27a9c4870d893d4624586c69e9f022c05a46df8dbe38d27a6c2fd09553d2e18d8f4982aa05d23c9c01702451cc639887930fa53d1e23c843f0c960454728814106963d1622983849e8700dc05a8f41801e01ca79fcead1dbe1aea79ec36d07bd3cee2ad8f398f421efa79bc03d06c51fb609d87ec9e6b02f41f04f33886615843d484dc9e6304cc0104f2f8cea1b1a796c5970be93cae19b8ea29e530d345de4f278a6e0d92792c36d07c53c8e24483de8f471bd43d14f218a5a0d9278fc2df06293c760e282d29e37165c2f84f19809214ec0db4f178cfa1b4a78acd7b0f4e137a789c67d0da13c461d383dc9e1f0a141664f0d8772121c34c4f0b808e0d92784c4790cdd3c1e325866e9e0b032c74a4efd8e4610ca730c1c5059937fe3718dde9b970efc2554dc58b8e0f726c8c31b1d4535ce31586929acf00e401e843c900704ec02d84668ff30d7472847f3825e119a3f8c11508811fb609a80208fc7165c3eec3b907ba1e3c3c345a58aca16923e9c4c91df90d6e212835a8b83147c2e047cf896637fa263c4c71cc11cb6263872c8ddf0a6c37747c789aa35ca2b1c4af0ac51f0e1928d668333149c0cc47bb830e372a3d8c51f1b8909fe00c8d908317062c13f458983ba16220ffc18903fd058e26681628377061c0dd44df898e137a141c18b05050a060c582808403062410041fd831207f2101c189040508160c4820486a30d0c1a8435386860d4a1aac34306a906760c2819c87bf13241ef4435884210d2218c42108611b1e26586c682bf13340af4165899a0592364c4cb0d911b1626586c48d9b132c36643e589920f921f1c4c907c50f7626483dc87c313241f0419b830a066a246c7b109191c6e3d8871a8f0b1ec43c247038fda1c0a3d0c7f30f411bc63f986f08ee71fcc3b9473b8fe61cea3dbc7f30f8d1e2e3ee878a8e331f7438c46f98ff21be23c4c7f90f111d663fc87588c43200c310479f90061e7a3afc8030ebd1d863b087d28f4b1d843e1477b8ec21dea389c7a50e251c163d2870489eb1fc427a47b58fe21f3a310c7e30c4113d63da84f48f471eec27a47a18f6e13d2246c7a309191e7e3cf848c8df31e8424640038df2000a74cc67b029e3a62781c5430383061c0e044db898e136a0b0c4cd02c10d5e23b84c106ad1b2e26586ca8cab130c32a475b80661d6a6e7c1891b9d360e0c98d828f9b0acc3e64d6d89a235b26b2c1931ac906de0c681b6836b06340da4361868a0d821b3c34506cd18a62148628836306340d841b3831a06ca0d7c18d035d13b626784ec88871094221443d884a10f2220c42508810ece1a483b286c70d141b14365868a0d921bdc34706f5084e0c8821287db13441f646d989a61b62368c4d30da10a4e0c9829282e713540b9416d89aa05b20b7c4d502dd05c626a81708da7134c36946d789a61b5a74ac3271d293a8e33e8ea2846706441194d7f832235fa6b0c4d51ac13c0609c8eff866205d626a81749dfb057c24483de9df716f42cb8c709df31bf43d94ef788fe1b9c2b886689deb00dc0384ea5820201e232ac4250caa3a92779c4d106de119a778c2a70552326a1cac39508cd3bbe1938139059d3bb63758e228fb317dc3c0c7d90f011e363d8878c9dd71dbc3fe4ee98a5e15da773c6e11bbd37d62638df49dcb18ac33644dd898e13722f9c6690d6e154c2c885f29dc7133409881609ce306347384ee18e4a051276fc6810cfe144276ec49709521afa3f7c7ef0f013b6e23981449db319f41998ea29bef37dc76bc449088e358a71ac67d09a638d276ac4d30bae1b42769c4d5066e05ba768c78f0ef910ce21084329bdf133c6f7843b820a05e21adc43b06ae0d6c2dd4ecf9d660d02766c4cf09da3b2e20981789d9318643384ec788ce15242bb4ec58ec60d02761c36d07111f663f787d89d83045421fc479087d3afe0c682c09d7b15242334383869a0e0a3c1c2c10f060b0a37ac0030f4a1bd2196c6830659136626684d89d7704c40a146d586420cea196c32d0da93ae603181449bbf134c6ef479b8842045421a4783808a06ca393c7830e4d1dbe3d8879a8e3b1dbc38e4eb7827e1c9438b4ae18e321f743b4834095ab2c3456a81d715c11e3e401878e828f00dc058413f828e112409f46d589a61b5275ac32702723a5412882d29d67050c758c7250ecd10fe212843e86af10941ab4de1884a378236ac6dd0bb21b523edc7dd0fb53abe22e866c9d5b15943344eab88ce19a42b8837a9d53131435b4ea78d060ca47514ea586b610ea751c4d30db61b4a750c3270272357a74fc64d0cd9)) (q (ReplayFast.packedGroup 6 0x37040cd499381ea3bd24c6c0f70161123e801855a85930b24512899301f2418a22cc04120590da607c817e859326344c98295091e11644ed89e505560abc1568e57210e289c1648a0314222854018836903361ce46ce81bb00a2014c4e9905d13f10da628985270a4a14845488a9700860da24f2c98d099e13540be907f144d276e4c684cf09aa279415b82ad02fa288483f89da93cb07444c99079099e135418a817d13ca41e422c864d0cde0b144f9c52f13d301040d949e5931a0aac4f249db948a077c83d89da93cb289c5088a2103a60b2450a498d899e118c26a831b05a607144c682dd02fa28824f1c9e313d208644f949e3842e087453149af93ca28dc10d8a469327421c84b89e31326421c4fc8255144d265684187529327421c83c89931466289418590989327134c26a8993132a0c744d7499386420c7c4c94ddb9bb6066a4f1d08713c5427e0a78ee2a13b15cc376509b8a5e07d401d81b2a0ff118c83f509580d61c143a0508b8a0216ea517c2ad059d278e4f18a33212a28bc8458a24945f28bc5125095a12a41e4510826b05ba23ba84ac9e320f211645129097212a037c4e9909b14664264354866ea13707dc30c8278a133134c267861b0dd9425e4f18a25212e422e231908b048e286410b8a1105560b3a84bca33145f41e484b86ad145e086c1248a18a12f134c26783150dda0b9c3088a19043628ba84ad0791159424e3068278a0f341e41339063144941061d38675208142461d08074a11f0ac41685079861e134c26784d504ce09a40bf9078a11b15ec100507ba0f6289a845c46305a542262bc85a0a10f133c26a817ca10b37048364991895e37da4c6c4d309aa263426984d51322263c4d4c3231351264626984d5063a0c7c4c850838de61c7a840c05120cd41fe12782d0a0fb0b84140507b899e135407f817ea0f31bb451950778106080283ac0510381417626884d5010a4172839c57d04014176074905ca0e315042ae506f81ba02ca836c05320cd41ae02981ba931b26844c689a38642268a834c0530381419e2a281c0a0cb014c7815063899e13540bf50618aba417e3d2874ca0bb015406d4dc39b86080282dc2a3195d416623f8076a0af00bc1a88d85014141560148ad0a00b150428d900520a700b456850518732362a827c0d91d2941365e28c1105463132819c05720653da623c84c31ed13d6e2628f5aa0970e74296803d06cd412623f866ea08f04340468020a08b11bc807504388de137a820c5c7207a1b14223845109ba40fe7bf83dca07b201c40487951c9e0f7422284dc9b47389c26e4cc78ade19ba63fc61f1b452b7601e852d073a0d92117c5850a6a08bc2dd4ad395ba327463f81d915a52b7666381d303be2b72663caf503aa331a81dc7db0f5940e626184c51b3d40de29985370d7140d65608c1b03aa3022819c03900ed40966468cdd042e2d7280fd025196133d667a901f16aa08645a2501f8436407a67acb771956085c67a5031800e005c092502f87a2106a816c53503652c960188035005a2c92815c2e119f540a669a82e119e5409e38e87b2825b11a4096502596fa085c67d50238a7206c2810c8b1013a24d280fc21d190d407602081ae9a07022c7aa4cdf98e2086c6194bdf852e30425ecc21917812d7e0f881ae96a32d445ec8219042e2d7a5eccc9304362d025a8ccdf190608745a84bc997b22f7c64b82a717912f7e15282a317bd2f666818bd90552322a80dc5350361406601f812aa02f12ec23a84eca02b120426e501389621372808c045009210f2807c4b309b9121e24383dca01b11d425d90079ca2401c72b500b8b521af2804ce571ca2043c803c0470245378624a8497060935c623b8de0826f00fc021843c81933ffc0b98171026e35c2063c0c7019200827edc0411fb540162ae90038f4a1d0a001c0030ab940060aa81709c5738ac5a34fff82a204cc0b745e38bc60d427fec4c50b6a1af27fdc55d00d63fe638287c09fef0fa420d4ff5874e0f826fcc11b1bf13fce10382fe9e6304dc7984dc5874e0db46e24ff18b2e19dc34c448d891a1ff26fcc4b71bf1380670084349fdf1cf43854fed8b3a1a627f5c0451fd314e40db4fe7808e367a7f2c48309b93f8e25a84349fc30e7c1c884669fbf12bc21a4fc98a563f227eecd531a1e0a7c6584fdb8a6a090c0db4433869a10ca6b1c4850906358a7ecc20706093f5e10685109fab11ec2764fd3870231927dec4c7067504b67158fbc824f04b400481269fa338143974fcf851e0a1432d4fcd800e01ca7e5c04101613f2629486b89f8f03641f64f399e72157a77ac0591de93f16306866a9f87176436b40038f4a000a7e0c06701c93efe3d9871d01c93ef625784dc9f77151c72f4fb98ce21a1c34285470a5614426fbc14f064619ec6fb4fb7808206da7bec0bf1efa0f827dac0bf02bd3dce0a78f729f67165c4874fb18b8e3c422f1c77b0e8517762f185dd0a213ebe29983649f5b171c33a8e1f1ef21b2405e831b02e53eae1bd84669f5302fc79e4fa7811602c27d2c53706c13e8e371866c9f430eb41ec4f9f9c9e13727cec04f00053e6e04280b09f331a2436c4f97838a07e27cac5750ce10d8e02183629457010c29b83669427283c50981d714553cce2578469069a3cca7c9c5730cd53e460ba80d581a203540104f8f9eca) (ReplayFast.packedGroup 6 0x14e432d51b186421d8c3b584c71c3e393c7f2cfe5089d26ae0338557161d231e4638065135546be17282d2a35b14c432d51ab942a19ba0e7c28f039d46a633a86989cf339e40a251a78d96114424350638702418a8d2c3a9219d1cd67278735168e121477151a388f23962791c78f1af602fc0b2816308a63c8a8d0c13102c9467e238900ea33b02f47fa519b875a024a8ccc3d9075210728cbc5b50d7d46566b78698a32712bc21851918cee166434c4e9189a23a42866c0d32199463e3b987bea31b02fc7becf7d08a60f8a8c5c0670711462603280e4a02b1ccc6bd87950f4e40541ef518786664284169518586ea119a8c1c197194546062e38946a2ff0d14728517d801600740914ed5811602e2221ce57088611dc6c54d9f8a66367a36ec6dd0cfa3b528bdc4fb052545e610c8c26a2ef00a4290819aa2eb36740e05173861a3fca513c047144d45c63b68340a2df1d843a649a3863a268a8b6c36d208645ae3d3878f1e2145a67cf876aa2cf0c741908940a2cb0a242d386bea2c71d941a051619c4a35728afc193031e0b528aec2591f8540ee81d85f69c4f389c26f515b8cb239ba89cc285227145661928c4ea1e704ec8795157925e046c4be51558326064417f4e938cb23a4a8a9c11b1241454624a86d2a29f0db41c2514d8a6614c4728514b807e04928a4c2671215451e3cb873702bd451610e821916ad450e48f911f11e9320625b8c8089b312cc26c51418c2216f2469c029033523464bd895d069a25a2467c8d3119e0d3446847e589ea1f9289fc27b05c5067628d819ca27b1db419e5139864a44e277dc3091df544ee2cc86948fef1fdc3b2513986123fca89bc13701650ee61dc91190d2544d67218160a267071419982d2a2631cac0c5512f896e38c2717c6771c5d41e605f9078a25b3894807503f86da40fa895c5d91f8544a62f48fc2a24f04c40af4f0d89723c32876c59712fd42e619490ec899b02fc1d384cc9e9f08547a74fed86523e6237cc4b91fd91b9625c8e308b1b1bcc38544cda1720592226c3330dc90ece2c683b2889702fc1d384b9099a053c18e867702c6112c397844d0df144963eb85f89f530e9c7d44db5868e36d2891ce050d29448638a80e4a23f0714855511d88ea04dc6e4511b8e121c0285dc4a51f870ccc36c46e58dca3f0a1ddc09d0b360eea225c4cd074e02fc85d815f08961be43975119869618ac5864c818236320288bc3330dad44561d38420a22716240288744a22312e42ce910f867637a4886c76509161fda3cfc3a70f1e1e7c2258f10a21701048685109993633fc14e8be2a20f127c1f646038c060fb2882c1f121c53e0e0248f82a2070194563510180f22b1a87fd03706c143f602281b4a1f714c454850f98b3617e286ac04521a943de0cf82c69e4f043c149450b89fe142c2dd4dc988ea37247938a36a1eb161410941cf83260a340e7505da0ba1fea790c3971e4143ce0e582d4a1e314ec1e950ef821e0b3a876c5e91f3143ae0348b06a1d3117416750e7817e0f7a872c05500e143868708c48a1c714e411b89e8a1c32f0409e8ac2a1bf08e42de50dd838a04d616682d3026a0a4a86dc1cb05a5434e11390d2a1b304c47da50d78596119a86ac535036d434e04480b4a1a314e40da50cf86ee0fb26d7c4d106de36ba866c0d70041432e6b78e308aa30dc42a850c98b3a02741dd4f7b9ef60e8a863c15f017a0fb27f3c5331fcd43161f6836f083d430e35f835b88ee0d6a860c45d146542fe0988e98a17b13ac62750bb874e02fc0af90b99eba0f7a854d0a9188142de74e8340a16b0c846f4848b1c1d42ce0a7831d1bd142b68568c48a15f42bc62a50b18b2e1a52857c4eb1a9d42b62758d2ea1570c9478749c58b3616744e250a989d6347a3c6c78d0fbd429e10984f9036d42961a3842708cd428e2cd85f4a143094c12786d8a12f406c0d885390d6d421e0c9818f05a1420e214829305a1212e02a803700e9108621084b50df1164e425884d00410d3e2c9834f077121de43b8879004140061959000a0ff04e41988172a0b7171c2fa4433896a10ca810d021121137e631a8df89fe312e47f8479988d61e623e7c6350f9d2a462c28a9098ff0a6c63f4621854e416a211c4230c41289e29b8a26932707ac4c94b5f80762d7a7d1c47d1f453b4e09c8ed29ed711b47b54199830a06623d8c02f0f6128de23a8a369fd70af47f5465588ee195283dc683061639f2243c5c7090e1b2283cce4302c5418e26d87ad20bb1f6c2fc4daf884a36ba817c36d07b91f761d387dc8fc70e9c25c87e29e7b0e9c79e4e018c9a1ae2640c6351c012fa67cf87fc961b11d425d8e5095ab2c3456a81dd03c632025e8cbc917d20a5c5e84cd983e206ca65ac4a90d792c365868cd903aa32d2816c32320071b1c7dcc45502c10bde17b84aa9f0f07cc3c14ef583e627ca775c479087939b608d884c825b04b40b04a9782720b4a548c2290b75228e450889f069a228a531c309033e0b023c0cec30f0217e2523c6e10da1291625b8eeb086928de25d843c9467071419282d2944f10e41b34a158ad23e1a34dc47d0dc63e8c36b8fb90da51a5634a84830d35280e2cc85f48bab120c24584d88ba317542e8851093f3071416849e5a10e28924edc4d1099e40ba231c58f0a210b2616484631cd916260c3858893a7))) (q (q (ReplayFast.packedGroup 6 0x194c32581b106324a3c13685bc99bf085466f928f08f2392c21f84410b7a36040248f610c2219aa725c4790a6a01140d981f30cdd337e0308e4b19be22da7e2cc670702318a66fc21508f243c426188c10b3a337c18c82b72282438266fc21519be3f142de4e4b842a02749488e4aa1e3110c8788e50a523130c22183d30a763da2725ce4b08860adc18c4e4b892a125c25684bb12ca251418a8319168e0aac3d983070eda392a947cc550436309a946c215016d4a2e1be8072a513189c149528785723fa27d5c1cb1f554a160bb9272a17b42f469d528388a639fa940c0d50f8d49fe6c08440a4fb05dc70846cb86421b2a1f0c73710161ccc3ca80bf0b8e0f827cac47f1f2949ee19086cb1c1549e622a9277888e051293aced309523d8a939c0cb20fd49c679884669c830c848168e40a1930e9c864512da25a0cf2937c67f051149b626285b5243d0f0e2618425087e192c7b486b7008e0f0c7d74f4d85f63d32935c3411d633ac409f52698ca6468a8b0ce971cad3a2674483eca22f458488b526785ba0d02932c14f063a136238dc71b0ed5498e0a784d8a4c314b43344ef388fe3bca92fc09d16713e3e26285b51f1d43f629c90fd05fe378415986251b36429a92ec53921f945468a891cca39f064c0c782cc8f7714648e740018a8a15f400044f19b3a1d3c0df84f10f751d263a481c0a4b70c8409884cc954300ac5505259866e036436c84a509520fb42328174a13b378c84e866e9bab35fc2c28dd50425495e3268f92a4ab106c1ab841ca4a7021c0595251852e3442927c57b246202046e1524d805a492e2bd8081014e49266c68200a48f10a41494d859b0a029a922c38120ad234e29288d285c719ec17152439d7a0e3c920c47906cd374e6e98576a47f347c65881d319ad48f660c81d915793bc60ef81d918f9347668e8be299ff33fc14d82a5191933fe64d829f19fd34767788d1ca47707cc738428b8a221a34321828b0c5148e60138517070210bc1a99237a31e157a91ac23516bd48ce1748292a463148410e90529e5b171c33a8f2d0faa48be3c78e1f1e221144362522d8cb619ba6b7cd6f202548960aa9224a2d345a419e4f9f888e3e7a3f2c2d90fca18e288bc31f067517662ec9116a4570b746f552298ad219c2913c5c7243948961958d6aa22f1b8488b51b184be3a52396c76323621cb470f8f51888e3d42911cd4f1962086467d4ed79dae40b43d3522185b2389e2388e26a43f1a0c18686bca43b0c843658e40a4370a141834dc98976359c6e45219815602bc0104e3b827205be0b78e3b02e936966d287ba88c7109c214849f0942118a466cbbb18b20a9c620463d8a4618f2463c8c700d2018c46650778af641da90bc39706c11fa610a85ba8c7b10bc6d887e90c7948562178db10fd218e2909c0fd016d484662782e1184d483e2808576840715ec1015085a10a066a849c23d21254836007800700e9482e007800700e1482607a80370735481e30f8282a40b149415480310335480e28d819aa403074c0cd40018382000410051ff82721b648fec4a902e939fe2398e7ea20303740329100a3f719ec18f86c88e4703640c1907e88671c8c21951f982361c8c7b551f7843236da5f0cbe105460a746824be197d60a5c5f051f5a3da3dec20f51f399622fdc14e8d0ea3e32c1c1c08d42a3df006c00680b4a3db11fc23e841ea3d700d439d87730332166c1a851e9875e0fb28f3c5c723a5038e04e8d59204e038a8f2cd9d0e5641d42798282932b26540fe51e3988630941708c34a3c310ac212812aa1fb0af487e51df809e009406f806aa3bb14642c4835123b71dcc3a351d99d2e39ba229c44908a60e228ebc58b042534366868caf052e34728e9c78f1c3e0f828dcc3210cea1b241808ee2a14f3bac32d422b855608ac17491d30526005c85341e980b207a403b4bcb97960a846505147981e2ec42178c069f57153c7d54f538faa1f7c3c78e4f168e137c240844507b92fee5fd8d31054632f2741c4250852196a1f0c3e307c211447a946cd863e0cf21f2d18d0f4e46e48a3416382ca058c22984550912122c1f28e830d9947561a187470e961dcc378870506a2026403551d38012001c174822b0426141c14951d1804a14541db91cf87020d428e6c47d0dc613b28e5c7af168d472619082d9067546de19091b68da319f436d85e90da1431e0978465218d469606b91a4a38f15b42b38e5e9daf053c33d8ed709bd46de70f8d7b236d46363c78d7b2319451e5a384df0902451a8e2c3211ebb3c8c3d38f5ca32312cc8c847f98c9e11e43fc4f159e2a427a8c9c2d91bd53f7e2348fde909711a48c9443388d610ca074c0e910953aae7568eaa9e8f130c7a34e7588e639d22d2c6e70b4917060c485c0a387159c33451c18756163a865c4b32196403a8dfc64b06ad46f6312865a9eeb0dac2288f7507d946ee25991949d730b6c75c502d829e387c6bd867b2059405619085c70d953d7605f901509be1214240844502c63d7487351478892451a8dcc485168d451e05f914707c13df605f9015168e0c6c3d386d91af61e3c2e18f7ca27b44f43d94d6389be2d1c22484471ac546de0b181650916113a8dac2d7068140565a38f230f4d3ee62f383ec8fa702fc23784db06da1e9c80a878f0fa51b2e6bd8e1f0d921b2c2458fb8a367) (ReplayFast.packedGroup 6 0x1ad655387d103a2147c176821b042a2adc0f38b2d1716157c020808501d61efc05a87730d692ade0268aa70fa22e241288bfc954f07443f3851f05da086c0268215037e2a9c3df87c10ee61c141a883b513e6013c03580dd156e079c05b8b2a956f02dc5964aa783a2147c2af4a2d97fa094c60649f393e62ad40f38ab293e707ac0f88bfc8fcf147c3a3928f0e991f460e884f505da086c02682150eee07c45958b890f6300dc07a8f9a8eef08545598a9b154e01046eb44ef809a301427781d103e207cc0f38abd18a6306427ac543070200ac28f91dd0b12166c83044ef8b220134602917900820bb410a81af13e6438c62984ef1776316414a821509ea1a96019851f143218f490a87790b3213cc31dc7c10ab113be8718c59042a01044f98c53035e0a541588c41186e13bc27ac37d07020a0455e44ef8c3e147c10a8637157a03d427a84ef0bda09e2277c4ef0ab2076c2a08c1904a6315a27ac61f0a3e0d0c2bd81890f7a1cac27a907d0a82313c12b8c568c6f147c01581e50c760d442ce859b0c6e1f9c277463b8eee1de43e887c10c6e166427742ed984a1ec4614851f05da0df40268bff042a18ec61386a5035e011401d8bb5027a2ada31dcc2703a21ec4614851f05da0df40268bff0b22085435286f7247648d40f38c3118562adc60985431c96157c91c8b2f0f7e2ed4020863a943300cc6d846a58d4a0adc0198bb48f6301345ff82150a761ec466c8ab68f63309491b804d17fe085429d8a2c85db01345ff821505da2adc61287b1185214ec50c8a2d87a6309a50cc0490a7628641b391a31b15286651392368f6301345ff8a1903e630ac0f38c130a860bb428a81d1184e2adc1c0802b0696085435287b1008a30742af8b2f0f7e18ee3b9863a8d4b0adc15c8bb518621a946d84a19809a2ffc10a8a19008a06bc15b8c2694330bb43d8cbb5252a2ada352c2b918620aac61186ef184918ee015838106a61eec21683b50256005c6ee42ed809a2ffc10a803b0b222d7c66c81f10a7214ec6188c29050245e459782ab056e1ec2140c0f5241a02c2026c219043a2cbc1408ab701ea00dc2c887eb042a0bb40268031176a0aec05b80b1002e3d041ab8124809b0bb414a8195252208641408ab7043a2cbc2908591042a1a9439c87410e8636743bc87a5143230cc0f0804d06fa18ec1be821905022adc29085910b360d441cc8c62809b01340f58c130a8603d401b80b1010a41a45c6404d81ea00dc03a804d00b23c0c6094a198a42086410e8b2f05022adc0ca929105da0a5435287410ef203d42c881f7006e085403c920b06fa0e7405a92970d6b0ed41a846a5a402264c60943178d4a1ad47d342ed832a4a442c88521043208745978281156e4a645ec80f5006e286451687eb032a085418b9141016e02c41da83cb079e005c04592970eb61bbc61182ed25110c5e07a803717b20a8c0188a19145a1fac10a80b701620f2c1e7808b0c461a9418b90a705be0bb42958c23186607846ed818aa533086410e8b2f05022adc07a8037042a30ba140c219043a2cbc10a828125322ed401f920781fa30be3c980b08503065494881df0b220a0494b80290432087459785210fd6085414a91770e721d046ce877901fa30bc1a887bb06fa30ac30c9207176a00fc7cd8b8d009e09e40f681bb1825481e14a875b186214ac1578c23021247946098e7783da39da617c2150e7f0ed405b463b8aba150c2a08c1304a630ba140c59104320a0494a8bd8850308542c887eb04320874597929b008600a4290929f03361ce439f87d1050230c415d929c85031cac95082ad18460a042168125020e481a140c61f0c761a4478f8280a543048c083810f240e308a94fc295253a45041528c24a53b10e4093529b83be30926ebc0851bad4a660ca813d25214a5e6318c06a523300c10c8c248def08547f585391fd23edc01d92930dee438410d9290a52b04f46125293963a2a6c09e8b30a51f1dcc3d283510b3615728bcd28f16654506618821918dd28b650b82191459318e631821918512f665ec8bb4a1e310bc6314dd98a4a0e040f188d30e7e1d0c3e887a50c6e13cc2af4c339856086463347eba2f2315232dc60d1bb118e62a18748823b085408e8cdf21e2085c619411d8cb6085431c928f0dee00ec0f88b5f19b24a1c6c08295056e0aac289811d043630c461487b1976a308c612842f0dde1ec208ecc6318de2f0461d802f02391bde561821b156d18e632d82150a6a336455e9141158d0476217861f021218e43f586f70239336601d8cd8a1e3337c5ff821504364a4a32dc2150cb6337c878821b042e4a4e6059141182143c632d8cdf042a2ffc619c21d185a45046194cdf984e085c602465b842a337c7c1865b251e314429a9293008a3fac0d98c5903a2079c0f98523183243c462952938cb62eec09e8c408cb74a4c66f8f83042a307494a865b228219ac0f99092a2831ab48a0465b8a6a1acc15c85bf0a0e196a94ac21b00c2438260ec21518394a4e66f8f83042a309c9488c1d87a60adc289853518394a466129237827a2ed2878c543070241d482fd05f0abd3f166ce8588983b085491d8025008a06bc0e881e71c96086c6338c631f8a30742a180510abe1efc3e087730e0a0d4404e806a9c9730b46158c29182647441c08543246d337e66f8539042a)) (q (ReplayFast.packedGroup 6 0x200c6b38070878b1ba423e8e9f13e60f140938bea9713171c5c44c13966a05e25c4cb890681303603284328c8f191c9374c078cf62cda12ece9502aa3fb43448e9b04ba486c18c4bffa0120b525ecc0471e412efe23e86eb1f192cf659e9080977b036483f4bb59c3e1e3c2e391a697673fb45c8c25321552e3605e8e94891b48bc3fa43e1891a3fc20b1c5c707c202fc0b14b8b9da641fc254915c9713474c3b144e189c224325c2c131017e0c841f08164966f3a1c36444e1966e100c2708fd507ee3824487891112323cb4371891a967b370482a44e189c22cda59dcf5904f113862f68403097e16f448c890f0b2e13846384b37881e245a59ac1391e392ae63358f93157110ce16c843296630b6408d8eba965f11cc7394b2d86da496a595c3350dad1cc605f836d02621cc473f4b1d88e601947b74ab99cde2c3429680471e420e5c2048576956f306c0f08bfc954f15943384a9b8572408a507c211060d27ce3258de2936f3e1c16047e780723d7a3ddc06915dd1dde01587ba8e9311fc8e386708e7f0b648fc46f79de22b6a369c6d71f761b4a37ac0691db51bbe1f581748d6b3c843344433823610ca352c06322410f161e289068c6f3da432584c3206e3cfa279c0bf231a4482277cecb202d0f1608d891285db15fc2fe85ba809b010c1e24003809a0bb410d84ef1656000c60382ab842a0aaa277c00305da086c10a84ef09e62cd462280fd0c6e2ef4632861b04f207c409e8abe8c6f010415b8c2e89e713bc17682150a760f4c10d8cd905564a4a277c0030b2208548bc82ab18a10dfe8ba87bc855703f41e580b6838715042ae8fc50f79000e0e1804d05564a44001813d176103ae30c80fd04f1000e001804d0556302494882ed04362cac0e184ef042a03ac15682bb181e085410d8b2b007e375c5c4804f1422283c60080fd016e02c430c83cf011609e40e881ed17fa06ec3a3875d18fe0b7c18a86a1182103ae28f803f00560d0c0c481271cba048c21683b5002e041c1aa80b10ef603ac5c480831f390aae0e1802b000613bc28f82ed043608541558b37188e01049438c6906fe0adc12081d103ce306c6e88c390536049c72e8123085a0ed4083835523ca1dc21bfcc47027a2efa155c1c309de0bb410d82150a5e0f4c1558b31027a2c72155c2151de9070e00184ef05da086c10a837f03862a6c77a8ac08387085484d803b166e311c943923501ea31a415b82ab177e070c61c437f809a2acc026800318120854176821b165607dc07a827900060134604861718210a063da85ca800713bc176821b009a0854001837d07020a041bf8b2b156603f401f8f4101610dfe15b8045246a481c54d428180060e041be82ed043601341408bb115562c7418bc1f101ea01e2140c00307020df4277834305da086c026803305022cac55980fd062e0dfc60082af181e01e410d8b2b156600dc10a81d113e61ddc2a1851f00a606fc3a487470b361dcc3ad437f842a04245598037031202c47cd807d241a2e240e889f300a6150c37a874b037d0c5e02682ed04360a04001838125220dfc277834b09e608545078a1104362cac1c080fd156600dc18b831889e72cac07e8553181e451c15386370cdd0a06001837f070213bc176821b0b22085414086f709e610bc279923515362aec12080fd1f6e0a9c663863788f211f445d89b701ce409c26f44f3a46a2b12140c00307020df427782ed0436085415c84f3158a0a0459e44f380060e041be82ed043608542798abb16620a060f8803b050113ce27782ab00060e041be82ed043613cc54d81f1020601e2279c0fd03862ae40f88078838710bc019851f042a1bbc39f8354800713cc27782ed0af6062410a86b5165a09048718295056e0aac00187b1154e264c55b854300a618dc5e18c4b0066076c3f381c28c6f147c1a186a5176e2ee430f854303b63ce2001c6b509de13cc596824105560adc14a90e300062aec31b8ac480071ad427784f3165a090415b829521c6000c27a8ab6800713cc35a8b2d21c613bc1208295056e0aac0018bc30c6e2ee2001c4f30d6a2cb487184ef04820a5415b8251154e013c176808304a6093c01582ab0a3e0d0c0c48b2f187a312c639810903ca17bc2a08002965f1ad427784f3165a090415582b7052a147c31b8a1923c630d48988770965b0bb427784f30d6a147c10d8591042a2cbc37b81af246a2cf40228a9b163a28643b887791b3a1f042c48b2d04a62cec2f785410ab12cbe14a82b705722c743528b3c8c6f1a945558bb70c3e18da55bcbb30d4a307a553cb910d4a2e1235ac2ed0436013410a8b2b0d6a484a516c0f5016d1ad602682ed04362cac35a8bfd0a3e0ed41298c0d145a0d440158993156528b62a085ef0c771de431d46b5809a1ad455984f583ba13d235ac6b50a860134176821b1656147c10a80f50f622e2405b83b500a60d443b88d9d03851dde7cd8b888d6b150c02682ed04362cac28f8215004600ac55980f51f362e2494881db0d6913ce28f82ed0436013410a81d109e6008c01589f30a861ddc5958ab301ea3e6c35a8b888eef27cc2a181d10a3e086c0f886b50eed1f463d2855e8d6b417c0df44f38d6a150c27984ef05da086c026821513e61f440f38c17165a01049438c1f0c6e0a54153829b1766374460a47d1809a1ad42a185411459) (ReplayFast.packedGroup 6 0x498250cc0651615280e0328b10931b0fbc0b248d387020d4a396c6071fed18f6190872c806700cc31e48a580564772450c52723d5226e18e8ed68bc700d42f144d983a2136231bc6e70c6d226623a8dc8912714848fb4881885622022e0c21b0b8121ee293887a9123077c469488f80c22a82446c523143107a601d81e888b30ffc0b243b3846e3bd2121c24308b1024604883b28ff313043fc488b87e60592444c1651d55221e2629164910b11cc7a348838986430a3cfc4c90f3d220623090828b8315ec2e0487f88e23aea43ec4bb22390ade15b8045024521ee01a83548b1f17842c74879839a0b4a345c68b1f1521de01b80891319178e29385e3033121d62908ad090db0abc17581131b0521ae0cb8acd109332740ee8c7a906731d463885ef18d520962909054902f0a7479f478b8bd2496221ec3b71a8510367a98a02857b394415e843c82cb10340b2882c89b321f4034881e880b21f440b4165907e136441d81650f1621a20b2c833080a13644248165111a10242078889110e2cb4209881a82cb20cc2028165082621720b2c833064210146e0812f1092209405f8e4302c92096190800d002a2094375840f177e01cc40f881700d20c945844833a44e21223c5cdff080917ae8508f0e880b101442a440d880a103473984d90fa6222a2b8c6e3066e4542206c4d91e0a20ea202c4050ae210342f5878b1e0a1364424888f10663a1c443483388e212c426e87a70f1e3d7c8b6478b909210142b8840d0bd613643c588330b8e09bc44648339b6211fc8b688868f1715c4782840c8bd713647828888881b101442384d9107610142b8878b10ba10344248ea71fda170c2f58597106517ae7f685c30962226c5a38f530f66428c3b68919227209ac44291b51101103620685eb114a226425883210e5a1be4135887e8bd7142428285eb10921034436887509622d1c7a987a710d640548518267110521ae8b68345068e224423f886b0b36452243ac591106521b642485c710d121ae7a98c6d0be204047ab440d8a12141443a884910e21364436840d0b8617ac7538fa710673d4c2fa440d9fda21ec20685c710ee35743d687db2146099c435478b84de15c237cc2dd067d16fe82186cb0f4d15c620284d91092006c00a88131066036c7b5857110ca16fc3c584b3233e1ea43c486f88f17222477388a08df3432437c85d9111d1be67738269110516fe25986f90b7e3d748cf83210f521e243c582692192242a3c5cf5d0642224a2dfc50909fa21c413491ef10d616fc2ce809d16351be605f887110da21e477384b110f619d4134886b21921e2c3fd86f88d8b12c41d3903d245e1b143d3844709b915c67b5881309ae21241a28347082e11fc2b883a300c23eec05f882c9f771a4476d8fbf1ab93e9e438859710f13e760c19000906710144194f6b89ae106a419c4d71b6211fc20b440d89624102202c405081a204a202c40d10661014791c4d70fa7060c70844059066135c4248af50fa61014416847109ae2bd426e87a707ca3c8c2e1831b10ba171c7cc88688fa720b409887d310813a1e23f8db0881b1034419c4d91075103641984d71d0e2bd4424840d168e1e9c434885d202a20fa743cf051059377e2ab8ec29067377c37086db10923fb42e18832909b0d14006801f08f213047288e871dd520ce26b8af5068a003400f886510ba2d1c7a98a030f5220cc2b09139106e048c7b5884d1dd713047754f93a4ea097c0b94f878cf60c7c2e38b3682870c7c0a143e18cee13241d383e09ebf170c7af8f3c9edf28dc7f58b0c9ebf02f47acc33523fd3d0619a8e49027247f243ec06500c621f25e8c65306ad2f2e0a790d897932f445e4829b053e2f2a686ccff1a193cfe1518c3490ef0d14006801f003600544398f6910ed2bd642a84b315e9136626c883e9e73171c3f14f1d8c5638c26c6cd8d21193c0e25b91a89d970c7c6e94af5895e3b6a26ccaf509b2212275fcfd318d5374e33d85c70d9113666e98e4d0e6e202c18e88690cf61b242e3885d1d7e37ac26c82dd177e20c275fd193106e219476d864d0dce399c75f4dd39ba620b426a81391bb621326e9c82d10d239cc18f88551c520b7459a883095eb2bd441691931ba63b2c75f8edb868a003400f801b002a164c7b488649d7f39346bd87a71d7d3b2e23e86e310ca3a7c41b4dd39c9a1cbc70284d91d223e8c315912f109913660a7831d09b2215257acdb108fe210409c84d3001a109c1a3850509fa005474d8b3510ba20c482c8dd305ba155c0348af49d7f357442a4e9b8dc201ea748c345001a007c51b8b0d1d0f194c0914e7388fa36c272ec46d1901392e3298b0c9bb711e48524ca185b2445a5e8cbc917a20a6414e8ca09b83133c23e90a48fd71fac6024db189aa04e48524cb58942126c2334c73838a09e25a1cb4316a608645b44c69892e32d2631c235153530f62618e50963b04c458e4c3981f602da619c045056e06ba469c2a511a530c628b838114311f8e1b6834d0fc530be31281349857088c66c45cd8afa1732614c02f014d0f7e1b6834d074e453c76883de8c6f18dc1a28f68984b403c2238f2e8c6f11e431b47839d7e1e0a611c4c51d21307e2e3922e828711c419d87630ece1dac70f87251c9e3f940a14c1d8c961aea1e2c91912160f1416c890718371ba423e8e9e982b)))) (q (q (q (ReplayFast.packedGroup 6 0x2ad2755cc41157a07946294e879f7e356a742cc41180a0a8c5dd4e838d06390e26291969c7b011479384fb036936ae14290f29b2f130423c8e509adf14746cb47118de21c426b2c1771c1134e633e86db0d79341e344830699ff0cf43b1876b1c3e393c6124cbd852e0a6c65e4c81824e2c241604c7b9686086c10e8c8498db16bc1ec4c3782720cc47c84bed961a3c2c7374be38bde422259cc51f005e0d42547c3e9083129a628d81e315a1299e10b8a4094cb13dc8454a5f83ba297a17cc08103aa085c17c4a618c7e18a252fc0252225295e0018b39185a085c6054a4d88f2119a51ac52f03e615da50bd007024d281657d8ae705c22baa4cfc6211e4e34323ddd211186d1e4e69d902b1a1d1d26651829919311b4e6b78ff08d0b001c3c9454f88f20f9c3278668826b04d4369867d0d120c4c2a789310e92252c238883f107a1a143438673092a432c640862b129211e43378e51201228546cd8cfe8e9320fc41e86850d0e125437191cd08fa1d243388943142a23d475282db0f75262e92185768da704d448f46cf823625222a7c67d026a253a1f3c52d0a56394209ac6890cfa0c4c09a8a0507ce10ee0be8c5a87cf281424a843b239904d62a786e306360f9c33e868906261a1409a86cf02fa31040e286d3063a0b744c546d385ba267a367c31b0dc6295a2a7c6890cfa0c4c71e867d0d120c4c3678c4f0dc61b3c2548e3b02f90f9e33e868906260f9c52686850d0e128426986d303263594793801f0222153c69d833502fa28d4530847d1d7a14422a7c6850d0e1a2425084d30d9e285c09a8bed054e0a8c69c8ca50cc614e42a746d38cfa1a2418983e70da61b3c50b8d0705320a5c5f68ca5008a048c08582ce8da729343698f6714c11b4e532867d0d120c4c1f38a5f024e45f423c867106661b4a532c67d0d120c4c1f3801f001a048c52f4a6182fa28d42958fa294bf343c50b8a5b85322fda2a7c54f0a21295628881cd02690f9e1f38a4d8cfa1a2418989e785b231021f3c3e706361a1434490dc87cf0c6c33e86890626296c216812707ce279c0be811b14990f9e18d8d650022044452a817d02f211f43718cb50dae10441f3854d06f529566b2831b0952358452a8e3a94b70c6c34486850952296c0c98d651e4e007c0888a5f1c76296c18d8d65003e064c34d4a5f86361a14343868902fa297c7378a371aee14dc28886e30a9a1b5a52dc31b0cfa1a2418989e702fa296c52f8a371b361b8c8f94a5f92720c7447249e7895204e40ba89e71c75297616c8be294b705f418d812722fa1b8c7d18e911c6e1b5a52bc4a91c75295637182590dad294e8148d0a949b1b8c5fb4a358ce211f40be4a179a2a1b3c68f4a05866a12a409c81750d121a14128813493cf0cd409c82d504be1b8c36b49d58272032c0ba49cb8856491a4dec31f1c5d26e62cb905d1fe126c67d582d2935b0cac7c8499b8cf60c7c19d8e0f1f3e1daa452c52d242d145e5058a95085e2a3a1e9c425072e36221bfc46105a100c60188a35114a266c4ea8031146a0dfc7f58a05027a29521bfc99b006228d453389ad136207440f381f3149a297c28b837f0a760f4c52b437f94be150c4ea805114ba0e041bf855e936300c451a804508ae06cc297866e935b29544cd8a5313a9266e0188a35114a00c451a845719b2426c4ccc5390cdd229611a8a568a4b0df403c44638a82157a018c03114a90ad61c088a483730cac183409381f2060a018ca57142e00c40dc8a4d0946118407c8251049e05d40bc40318126275401881b9149a118409e8a05055a093c1674093806206e4526818f0946128424f8427084a10ac2308059056a078452f82512096024c52e9187049e008452d8175059e00e41578285140a299c21784630c1a14a41d08e7688c729744f3849f084a124453083d9076e26f44e5832313350ad60dc8a4d03d6094c4f3818f093e10942488a1701fe390c50282b514be152c825909308c629741ec8a610a560edc29289ac856b06e4526825314ca07ac15a8a61047a09e43088a68856b00b415a92030e861e942a0851b136114962178a668063285c63689d50a4a281401882b50372293412980ff14ca266452f851b03c2480c2a087430f4a27ec1308a61136317bc2ad499983d6094c0c784a309421094230854b20960944849918714ba118c127852b14b605d4533842f1362266419089b898db1494529c13d140927ee22b866e8a4b109409342b5852a0a8c152829714ae28145338a531d06297c0f0888113ce10ac6d582b514ba14944ea4881807e4782292c26114c23a0c52f8381043a31b2130c6b318f506e60dc8e8504c20a5414b888114ae0b9452942618a4a1ce46ce8e8503a61c7c0dd854500a6299413089fa856b10942158039056a04aa721c425085600e409245258a4a390a742c1b908c20b4a292c5250a36299c52f8e838cc229a2721d201004600c45028dc9884a10ac0924dc1884a10ac8a54d8f940e04f44eb4d278a8a41b48b785ca9a3b362c92e8e5099db0a949284a4588da291264ec61b083d31ee2988e828e431c8409f4bf588d63a125b7d1b70f4d17066768d271a5e17045b74801867e200436446219a3a18845e682a517e931d68cc841e98db0edc2f142f98afa42046c7820085ef0be417b4b1b8dda198435f4b09821e0492550c3611f4a) (ReplayFast.packedGroup 6 0x1bbc4c089651276239c90889828ddf27444e689c3133a273c25c902d0ddd486e8768d4ea42f094c91f50ed930243b44b252158a2a18e2909c3c91619141e27d85070b71162e2c5868e900b000c5e044c98cf613244028dd2a4233fc481687f49cb3019423987ef0e4a3962906c00318a9481e5b18c9b042e338a756cc551d5a30128f7cb631936087468d51d5842a389280cd14d08d5024682780909feb043c80c4f45995a2de410b8cf6970716745c149a58b8e3fd2464c6e917ed23164d288c500d223224d2c06500c6269272ccf45165d0afe14282be9c7b05544d64ddd9cb2362a44ccedf23dd21f61d491851eb51f9e3f38898826f11d425d813701661a1443e4be38a2a2f8a636c4c518d92ce610c924e91a71464469472d81e61cb22e8c3470ba10cbe344832e846308c46ee4a69856238f24eac02914d1175e1db8b388ba70cc44ea45cf8ba6173c2eb81650a21440601291d49ae30df488041c383ba070a1abcd7105760d5a901c4eb1a95480678c8f6ea3ff0ac422151cd8d164732180c3011ba547f616c813ea3f30cc469d518589a246128fbc0ef1d29174627e850d0ba147ce1a38349205547be18785a91d2516ae325843f09861b9c34185ab0d6d446688c90b09b5719bc1f38daaa3d70c948e78daaa02340443ff4dab8d160c948558dab039a055c34651e5825e050243fc2d910fd478e2418eb2a3c3018c55d468d850a42ac192818f0d19376e0b284d11bb5477609882d91bd1474e1998fc3239e17928e6c5e51fd946ee374917a982b109460a515f82720cc48af865322ea048473751b784d202da4d8c139064e26c27e0c3fd081e15941bd8d7695c32b847e051a78eda499a8ccc6e724ad458623c865322c1465e03182dd028946363b191b4948f175c523454d8b0e1534233509d88f242728c3c2d91d67383c19d8455088e3aca6cac425229a36528bdc43f0c96130c21284d502aa1a0c1e186bb0d6e0c346c985ab06b51fc61a587f0878713540aa8683078538fe23c864b1c7d45d609c9130a2df1d9c3f78dde88d7364c2dc43df88d60f7a8b2c6751cb9031e0b280c6a2bb0c6c70b42bf86120afa7e3c219170517462e883491f8e0592756c21d166515ae0b28ead0cd215ac30586b709423b7c0098888a2a31174334514984d20c528a3c3c1016d45062e391d30e2944c619882cf05a60a1c0e59280a1f3155c87c4e25966a09e2531ce2523691e6e1748e8a857f067c531879b057d3ade75b91889fb305541958fd8a257092c67d5121855a381a88ec30918e642aa3ccc5530f31445e29685769c770cc471d4dad8cda36b433851158a5239da889c309123143ce0aa832b02dd43be09a912a9c9304d472450e38cae16bc754425d866a097286ec335152d43665dd8c51085e3162197c32f02aa0c1a864c037241a02ca861cef711dd429e1e083cf095517962f481650bc942960c18b8a8ae305dc2b84ee18b6a3aa2683c26706291a6e371869a865305241948fed050a3c3c12d8d069da7099c18c469b86661b5c2f48165239e1a6a507c31d06791e363b384551dc10eee851878d07751bbe3fa91a884bb44e412e44e7866a04e426984030dde3b4c93a8173094612a41f58e4909ce119a377c3350272100c27584e91c922cac25486ef19691a363468a0f0a21424e7278d58a11719d48dd5089a18a106a181c4a5094e0c0a841c3ed20fb124c25286baa0d33e0c6a15061966a01e282ec079160d296e68f8bf714b60a9c6c18d529d33131c19e4449a05a1e9c26f8449088e3a6282cc31f0fc9412e25490a0a0830c7c67f4ffb80c63fec83f503d898a222c3738e9f0c8e193422e90870b493a0e1868e82933314bc4cc503782fe316a815c3ed02c940a6238900f204f1ecc808c76d2001169637385a50cd5400616c83409ff702f47434ff788fa19c273cc0dd02f118ce09883210cea4724317863305b21d8c3b287671c1e37a46bd86cb1c0a1c94223865f029605348d091a91cf23aec2bc804f004e1e8a3f2c675096611c46fd900f1cf61e9c3d487b30cba197c70f8e050eda1b248d4833b0a3a15e43f24fe585ba3f560318d1d867a383c3b38455088e3b8215ec2bd1a392b666a28ca9043a2dd23c3c1d715b10af66c582bc8773171c33a84b90b2e0e9c91787870fea0ee26e9c3231ba5377e23980691bbd3f4e04884aa9a3b404468e90d108853f161e58a369f7f2c8c5f9821b17ad3bde5838cb103c6352a698cb7d1a9e086c67d4d139be21ae2687c1d719ad341610d8af683731a0c0dc4c7b85ae266a5a1cc7b19d22d0c10b8c9e817302e480c4cbd997a341464c82a51a25296e52d8d0e997b32f4651829f1a6116ae2d58f69008e3bdc7d74fbb80a2150c7fd4fa78702297a200c40102c93e8e22d866897eb12d45fa4645806a149c84245db898619fc32286ba8ba3176c0b285d08993132488a40b9802e002405c4f9f854e303a7c5c0031891032606a80c89ed700fc0208bc8985b000c6164be184f60b325e9cfb71ebe45ea3a4cbe10e922f4a7b3c10b21dd3d7e00b8009016137760448ddc94730a6c51c4f578072048a5fdcbfb1ea73d4c15282a717a53d4e5f582a919453d1e29c8fb69e7f00ec0d74f0b9cc2241277aceaf05a530264738b3511fd2ade6048ab7182d302677a8c4703a6302277ac1d703b6300a76bcab303ae)) (q (ReplayFast.packedGroup 6 0x76468f40e9806e2df46a7804301d209dc0f5d25912c903a601b8b7d1a9e0df477485e31a8502d62ff81f4806f03f46a7804309ae02dc11b8cb101d202d401b40e9816e08dc658822719f6085426b8b071ede209439c874f1ff202dc10a82371962209439c874f1b3a089c67d872d1aa2000421e40b5a0e241ec6a54037806e03d48698cfb043214842bd90711a9602d41be83991a8630a40cc8d510e861e9480240b5a0e2352c01b80f521a633ec14086071aa2150405a80e900ea2ebc02c8da519ad02d601b80f521a633ec0f5827319ae02d46d28e8ca0e318641d0828081ef00dc07b9090a0d3075483448a191421d1a834c24719ad3dbe6588f6f160d40162f790709ff341dc5d74fd199622df458380250a660df42ae809f072e146c6a5455d99622c1c10a821705da33ec6a8858504962a4432d8baf0bda352c77b851b0a82477c7fc855c9dd332c410e8b07004a0df402184d7072e352c77b89d50e821c348c08baf0e5a35442f790049b8714d411c8cd89b0b175c3bc87cb0a3e010c26b877b17c601fc6a8872d175d343e68781d70879343e2be8dc3033130a63968253175e335c0eb84f10e7206623bdc02f1b0a0d4204fca8f0086135c04f8d4b13aa1ce43a0874f0e1a46045d7872d049635448398cfa813f184c547804309ae14a45488cfb0ef6027c385873d1ede41523bdc0dd01be106c5d783e91851178e6588b07005e0edc2eb821d0bc61dec0ea870f19ae460443ac251175d07d62a381f51dd1105e12c8bae8503040c20f42778bda2c1c02184d70c32181c6a58d5105020f6c20b80dd04ea09dc0798baf00fe18ec6a18d8b10e918ee28a83b724890a062bc8d4b0a822c1c31d8d431b1632c477b821d104a0a0439c463b8a8214541c0863b23a12a3e040807f151d259626b841e8087496402141fd813a259a021c04303fa48e42078964951f44ac5d7496592ca010c136807892cb07f491c8043081e010c4b286131a9d259658381fd016e2df4021861904da486c1db8d431b0221d6658821d218507f6134804281670edc1cc8d42808702cc45e9239083e07f447f804307320e846a18d4b10ea08e483d8cb090eb25fc47f89651a9e43b41db85ef0d7219345be8d512216094c6878cb0808723fc5838043047e08e45be8cb101be07545d7843d84a2335a021cb0711fe25940218d4f21da487c261843d10ea2df411b8f6f196121d66a78095076e41a4122443d8446089c77b8b7d072e10f20fec0b304ca48e2059c04301663f4405b8691097e1a0c35d8b7d078a1af42988a9119f6085c6588feb19b2347c5fb813d160d02ce5478b0710ea02cc11f8b7d047232c41148cfb0102085402182df07320e840fe8d431a961d4c293873d20a641ee0f08d1e951f21d4059823f16fa08e4658802d045233ec040821500860b7c0fe87530eaa1cf438689d52302352c5d7839704a2350c66b81d5033121d6059823f16fa08e4658822919f6099403c8b0710ea22ac06f8baf151e30a61288d5105f2335a43acb0719623bdc0ea85291cee335a0ffc8ab00ca23da059c04304ca494c43a837d01662c1c6148237196233ec6a7821505be07fa810c7530e7a4082614ccfb1a9e085416f8b7d048a020401282030ea61d543ba870d0bae46046a18baf1f06366c25d907b04aa0bfc87e91fe81670df402182df185200dc90580b2985333ec6a7821516fa091404082030ea61dd42eb90511a8521d69298cfb1a9e099410a804305be30a45be8237219232c458381ff805207fc3a9873d1ede21d2614ccfb1a9e085404a8081048a080c6c587551a861c341db8c28a4a7081c021521b916e23e40338952a3f322fc032895aa30301fc06f809ea04320947b7c1df1a3d3a360428bae887711b4598407b8c66379c74e91c8808710ec021807b1d1a316c134826d016e2df48109181175e05ac12c824b04a21e4c6a88cfb19ae103c03c8b0705f232c46c087cd14d2350c7b78d5317ee10bc4635181881e01e458380df226f22d403488aa80f724ec021843b129601ec8fc40438876495c0218e8d82ee316a021c043127a25341988d3b063e261c7a082591655010e62d804302d605a406c82591a7610646a8847b16561bbc746896b1186494c13280b72436246a746c31f0b8e24da377d18112a1010e62d8baf02720cc47a081751a76054c37791370086230c18f88b080872a24545804308f6494c18f8e8d11e5494e5448a8b1d1a241289bc4a9092e09940e28fd118d21aec87a853105da098a021c49704f201e458380df16fa13a49298043047e44dc6a18d4f18d2231c46892470b2e0c7c49a46ef95122a2c4a288b309d2498413288f50dde3a360318e8d160d498605b921b1215496e10a8278a4af495c92cc10518b5495e49d843b0836252c3c591f993060c7c8fc52519c8225d221dc43b18b609bc0bc4def8d8239fa377c079118a2c1a21dc6ef1bde10ea927c8e111be0d344724fe3823611b47f1524792d60d344af5243842e2df2191d16712620c8c4a85239922a259445e80b7243702745be4fd18b7a27346a746ef98b61bbc34d817c9f673fc47e88e4c8ddf1bbc90d8fb2a46f0c7c46d521ba436353c13385bca437099c4e64fb382f2316a4e8c4b92351273e0f68cd6939b270c48b89670b3a26124e1c99d078a166c4b4499d8b323eca377d21b0b22) (ReplayFast.packedGroup 6 0x47c202cc0431962000401b80a5006e00046588059008603ac66b860d1aa20ed42c2824b1caa2ebc0ce8b7d151e00b40fa80a10e161bcc91f906c83eb037c5838c5b03ee07be1d08ea4833b00dc262800115122a2c1e3823305ee1a0c6df82fb059903ae12380a599f6085c1e88b7c808732c40528cfb000235442be8037076a0f4402140a5996202946a5851b0002354401b824b175e091c66b81d720da1d1c39d819920a6350c1ea8b7c814b32c402c8001006e029467d80eb033a48fa021cb7d151e010a0cec0010a5218346a88037076a094473b8baf06fa373c3a987550eea1c3407b8b7d07aa350c01a852706a103ae67d8d5111de07dc0f68b0719ae0be48408b7d0e8e0f5439d81991a8502966588059014a091c0fb923f11dd0296658805904962ebc6a88b07005202945be91810e161bcc83488ef20da273a052c00107a200da02cc0011aa200dc1da8215047e08a45be8cfb151e15f4021d24901ed00066a88d4f00020854021805919f6086c10c8b7d19620ecc66c8d4b0a2602944c98276814b353c6a88d4b1326335c05280530f622eba02cc2151a9e016484d8cd9048e352c2898cd704962ebc0298273014b17bc31c40599a9e32c410e920916f9010e0008d511a9e00dc1da8b0700b2029467d821b16fa0ecc6a585150796172c02140a5960e353c01b83b5048e335c0528d4b0a2a077402183cb16fa00941258baf01be01fc07440a5848e335c01b83b507662df4012824b175e037c03f80a10e161bcc0fa906c80b32c1c0008d511a9e00dc1da8cb10a4208745be805919ae07540528d4b0796010a052cd5103aa353c000821919f608745be80290a4208541258baf210a02946a7821d16fa029e10a80ea814b022468f82a317ee09ac7aa40599a9e00046588219048e33ea021cb070086350a000cd511a9e00dc1da80591a962f8c3e2874f0002029458380a719ae067467d8dcf20e62ebc0408b7d046e1ec20cec1f1044609cc47740a7848e33ec6e78874814b00046a88037076a2f8c3e5870d0f921dd43e28d9d0eee350c052858919ad029601b83b503ce091c6c08cfb046e2df40408025014d00066a88037076a2f8c3e2874f1b3a32c40528cfb1b9e2ebc1288cd703ae000207bc02d1b65029601b83b517c61f2439e8cb113aa2c1c3e28d9d048e335c0eb923120da2df45d782270f6101666a78d51006e0ed402c83b30a5e07cc5be80f7160e30ac67d808120e61d5438680a7014a00bc06e8d43073a01e207bc3b316fa00dc1da802503de07cc123822319ae07d447740599a9e354401b83b519620674583805916fa00b407b81efa49633ea0f5cd8d014d03de65880371aa2353c0ce8b0700b22df401683b5048e092c5d7807f014e1c2c39e923f246101660fb857903d633ec02c8cd70a8a03dc5d7923f1b4903de02a80f683d707dc11388ef048e48fa0ceccb10a4235440f58cfb033a09445d790211b9d07ae2908247033b335c0ea8b3c81d341b42c680a0817719046f140b5874202d202cc05903de03da04fc02500fe477c88d80a0808747c43bb918f200900de01b809f1b8632c401b809f01d22df402184d70c26040c140841b072606742de80bb117e22dc456821719f6092c54885310caa22ec6ae87ad0fb6428c2e19082817700dc3098cb1033a16f404f804309ae0a041cc8d4301d22df405d8217013a33ec54885310caa354c4b1842f17ee00e464040bb833a027c02184d7006e184c14083991a860e4c8388d4b0206106c0748b7d151e164448b890f0176170c2fa90930fbd02ee2de8d5103d60fb48f48493094a02ec2dd41eb8496343c67d419d813e010c26b80370c260a041cc8d43068641c46a5851b0206106c1ed837d01d22df40168185151e08541148cfb185235442a0857d1a1e2ebc6e787530eae1cf43ba87b90ec206741a985cd0c62357433c865d0ac61e9c14e842281d308fc516409f806e027c29a82390c26437c2dd858103d6496407441eb9f0639f478c40e9806e184c04f85350472010c26b90df14ca47d4019c69103e628d491d81b31b020df414a864d008a350c6a9803317ed027e5838cb1005200dc0598b7d01d20df47e88d430a4e027c10b855d19f614c4294824b1aa63bdc5d791df0e021cec4488d1e81d300dc30981eb008502ce07e823f016d00de01b8b7d1a9e010c26b80e9020641c46a58515016632c40f8803b20a2350c1db88f9087a0df42eb8d850ef2085410d87c119b233ec29c82470d72335c4b48543133a156221ec07500b209de66b827383b6347a059c04309ae03a48388d4b006e2df46a7821d04e60df405983991b0a350a139c4d720e2352c14085ed0c0e354483d85410a2a123c91840e9a4b203a401b8b7d160e353c13b837d04e62ebc06f88b7076e350c1cb8d4b087a172e0f28d1e887b145406f802523be22ac38081e70e12335c8c0859b1f7509ce58382731a96172c0ee843c8b97010c26b872d1aa209cc6a585411a9e145413b837d01d22c1c01b8b7d200a1ef43df8d9d0ee6175c6a1853b0092172c10a81b303ce41d466b45cb84ee0df46a782731a96145402184d70e5a354480287bd0f6a15042f785790bc6106c1ed85ca8bc709a413688ee84ef00dc5be8d4f0086135c13b841e84e703a4583803716fa353c02181f30c3209444b28cd7072e350c1db88f903eb))) (q (q (ReplayFast.packedGroup 6 0x19bc19e9267055e0c6c7854c2b8dca28b424486911c360c5461488b1116e3fc43ff876d166a499c4554c299c362f6c49a831f06622cd447c8be385ba2bc60318af097b7234c3ff876d067a499c18f8b7184ca23ca568ce4112791b9624486e30dd6261c4b3885d145a11f45688e1b127a0c7c8af897908da0cf418f88bf0ec61d943b38e1f1c0a1fbc3928f2f0dca1154228862b0cde154c5b882dd1202371c4ad91f907112dc673f814512b6018c6e38900967b2cd44804ae585ba4782568c8e9223a2a763e4893c945b12243718691062628b4526807a951f40044974a8592d6248c16c83410ec63a5482780bd23ce2582534c8d3216224bc31a897c8f13165c70291190f11267646983211c5901ee5338597151e04c453482d90fee01ec6fc897c80f7165c53482d9097201ec1a087630f1e1fdc0988a8507ee25d44ce83a7088a439a547c8ed11b240444694a858b2e04c453482d90fee2674239895e80f7230c408880d00f529a63fb892e933b3b3c1a081150eca267451b4a6792d6211442188e10d96248a516c4890d220c4c375892b12ce28b44748a4d89d63842516c4b90dc6261c42b885b00f527561568e60939f171c8dc478180ca11cc2cc878104f2154c33782b91f2d1fde33a8321026244d419e84850fed26761a587898f12381478642f185e23f4a365c3210d95259605e91e691a7165c4e848cf867a165c3b28e0513a11b2e03d848523b9122637486eb130a1b8c4c4848911d61b2c46782d91c3624b2467c6e313120d043b18e95017a479c06c89728d9726144c4848911d624fc36587a385ba2cd448146cb8cf60c7c2e288c107fe102c4b989690b8e48bc70545c58cf60c7c19e8e0f166e1d9c22a85c70e4a39fc4b983f712b91226467834f05b20b744968447a23e240a1a7c3210262218c42f90b51bd20cec223865d0cbe1214244848b029605343b187650ece3acc6bd90150d961e2439291a112e617140a2804f004e0fdc1f887a312ba0d3c4b448cf862a24fc6f5887585ba0994481482592823ec449b47cb864a31723e4c1311c891ee613283148f6312e44b14793a23e24123b0ca9d1a0a2b9239ec13106420cf43b387250e791d5616e81310642444239ed277216902ce1e880b28e1b2e7410b8b948def1bdc54f47098056234a380cedf0c5216a237bcae7042e2b3a007c00f1f9919e60188a6713d919566548b75042e33ca320cca519de085c5b8463b99be2cca31cc21d16f9178e2f18abc845b02241168fca8c63019455e460d846e3f2a2ffc37d083d17f60828c548bc72ccc06f8b8e8baf016c0ce40e980a203a22e6c255175d172e2c086bc8b1b11e423f8d888b0312547b2455d81de45e20b8c18302e115660bf920c89e305fc3f5448f8a5e35f221ecae71602086c54f44239b1e29d2019c50d06921794019441799c6346c10c8c9a87bf0f7c37b8cc487bf0f7c0ea8ef119350f7e56781d315dd0f1e07c87ea873b32b410c8cf686cb018c467429d853a35121a9cacf1602086457342f985f2323414c8bcc85f30a5c1518bda85ef0bdc6548acf03ca326a17bc2f703be078457f42f79a32078c57742bd97522c6410e8b948487090c668429d995208646794277972a08645ce4273884a2932121cc7d0432330211fc475057908ce03f80df0c7507d6032895e83d715d420e419d89aa49c20c2cf3102e905ae8ed835482531fb416840f7808201241ec405d81b601746d040e9804a01aa05fc0bf07bd02d666a8ccd085e2f5202ec05d01b5027e0b5818080b32a1453f842f140d010e1be8418806f15042a28cce80670d1c815402d86fa0d92000c043006e0f2401b83b50002010c01682391b862c1c2fe85350afe16e40198d4b04a6027c66b40338a8e00ca016c001242e32c40218001006e0ed402c8b07016a33ec1e88b7d005a085c07b870b0e7a2b440cc851b1a86352c0fb839d0bf501666588043006e0ed41e483d11a862df429380b519f6085c07b8fef20a9010e00080431a9603a401b80011a9e010c6a5805916fa094c66b854304a6335c12c8baf049a33ec075c57b0436369202cc05901d3094c13b405980b232c41268cfb0af60ed40748b0704a6335c2a1823703e236046a191051aa6094c66b824d19f61ec412b8baf010606fc3a387510ee608143ad82df0f2629a45fb40e984a6335c1da83cb013f0ad46a1405984a6335c0eb825319ae150c1268cfb043215ec6d284168087353c000804319ae01645be80e9013e00041268cfb0436020401b83b5004a07aa074c0370002010c66b805916fa353c1da8cb1043a02d49268cfa816b0934000409f816a2c1a02ccd4f0766485c1d98cb1049a33ec10c85470c0209645d784f10e7220940cc8b071a8607dc1ce91168087094c000c037076a00040218dc3160e01646a5809f19ae0ad41e48d42814b009406f80e8813f01646a580010086370c5838239006e0ed40f382431b022df46a191f1151e146482b80df10e901660218001047214d40f981b3008a2fdc6e18b07027a347a021c001006e32c40218059175e092c0524059996201646a580eb19ae075c28d81850002354401b83b500a641b43a3877307a22df4547802d013e421414a83c91a860d0c43d86f1085a041c08c8bf7007204a2075ccb1008600040758036813f352c01b83b5160e3bdc06f809f0792) (ReplayFast.packedGroup 6 0x1b94830471b97b613cc49a46e588fa2f6c37284f312c51b9625b831f1c5e18ac1d0866e8d3323ac47688db063e1a641f886e48baf2bdc1c2804b107a20fc46e86e312a2123438d891f22ca252400789450fce0ee44a381391b5d003e25d847d1ace1094201800f0bae01ca38dc3850f72237402584f3966a100c03c43858dc613cc1c287cb09e61c6c1c2815d0816299c3fd841104d626823fdc4b90b2e04c4190910f05ba0b6413588f08e370e14279871b0f971ba41a7c92d13120b641a7471b89e60574025869100f60c64223c40304ca01e21c2c4f30bda012c1c284470d22102c38d83090b7a27343e5911f120a0b7407f8c488f970c8407f87ca8e371c6c39bc9411f6625aa38dc3ff0e35111e2798737061626241a782dd088d1cde27986e913120c5443a834e8e3739049138936870b13cc02580610dd20e1439b89891c8223044b48321127e1c6c889473789e617b488e832386460cf43b287c91c0a25044698934870b13cc02580610dd212f420183f110160c8c6a9838513121cc6720893e870b1cc41c2814f12650e162398731090a122c0a7838511611cc683c89cf118513ce374804b099e13cc4a78319123e1b8c23e895122ca252421284bb1ace1cc43fd89450772251c40183fb0e6d1fee23e84030976359c21284cf10061cde13580768e631b8c4a89165129226a439844f38e6e17b402580610612242c57b85990dc62544279899d0ff625124cec0611216166420584f3921605742f688b302f213cc4ce894489e70fc437784f3128d36166b386531b55202e88f80788e6f361457b893111661b8c4a887371015361657b86e302c51c6e04e833d0e36039a6a9d251126d26864b5890512be165c2ab8a692249238e4708f2d11c51a6647688db1f0e238a1c2c36d067a1d8c3b287670ed21e3c70287ef0e321a641c28ec301ce16441a585ef012a394c1ee46e59c820cf474e86e4901748444a244c9829e1322025c6e300961bac4a6880b0dd2253c246c40b09191fee46987fb0fb625444a6905b07fe251a405c80b00961bac4d0815d129a354c374894f0f72247c16d8d209aa7012c37486e313421bac2758139129e25444a6840307e2250c4a38fad0efa377c690cb3511e9343e1578e069343012c57b804b1342247c4058691063226a616d826511e9268602586eb129a22cc46e86e30dd2253c88e816392a224c4191902d02c61fd44a388d307e225123ecc5570fb2377a4c7c98f1352268267bc4252031202e37184eb00962544405891f0dd625343748313129e19d472e894919ee102c1ff8d05928a0ee44a34cf7923e1ba44a786751cba25244a68cf70e6322cc0988731128e0fc41fb8945128637bc46947318e620ee44a18403128933de70888dc99ab0fbc4a3435786ae250a4eac31b13a92b060338ac081933ffc064480b8096202c57bc6e9129d0c061808f7293a3099488f8314901727442058af68e6f25444988f730e6e202c6e98ca587ea251a57bc04b1166012c27584031d02250a4e8c9d1194a012c37586e3128a165c348829512a2234c3fa87fb1af61f6c66a83150b7a450c57b806920b633be4a183f7128d33561848323213e24c2654c6eb129927466548ca4891b25144a883ff0b2e274433a89470dde1232654c04b0f7311f437188dd128a1ee44a84ca58dd6012c4a64be39fda3a542e18f34966f0b3c0a4913e8dcb23847f888da80971b94205804a8f03166419e878122692bc693388f095cb216c42b81a912552b4646b88e50b323c0a244c315127a37ac16e8be280971b8c3728489009624bc57288ed11860b6420183f112be1cc44ba4a9d9d2a02f416c83410ed21c64201918912bd12265728a9d09121a44025831906261b945688811101a22a436588ae95a305e42018ad10642236446f82d91d012b4619283f104ca2b42572c489009629363488a4d06252b4633a8b370b8e249447d82d915e12a76244869100960c4c375885b10ae24ac52681a98d9623a2025c6e50dc6122437581a900951e06242910c80972a7402583091236230c23e840307e2257c3c089748097250402587c911d9012e348831510d2219c23e8139009506a6375911d09121a4418a86eb0dc61b940d48675153a09940bc83f115a2171c59b921d246d2b4645c8ae511f506a670d8691062a11f46d88139210e012e1988b3522620b4c16780af0352073415682af009619bc1ac9116953b261c45f8a9d11d22b4488f817915ca24025f1c26512012a7645f8e1b127a0c7c1988b3517c62402372c6e309121a4437586e513863b4a534ce050f1229a24e1c9c3250a2a74476896b0b2e1a447d98941061216f44a0911f120a0b748564a9d953a2384190869119520c24192911f139a16f46528d2099531a4418a893504ca37ac652c2dd11f12a7646987ff0eda2a74615d11f14592a76348831504ca499c46a8fb311e528b619e9267064223524e1c98712ce4a14474813106422a74184891722220b7488f89008f73165c46987fb0fb617e42a98331027237f433746e58dca28b437184890d221bac61581790f7223b44b588c30b2e3ecc4a08309123626762de80b724bd1ee63dc88a9133a22da3dcc1790d222b943dc87f71c82270c2cb830912691ee646a911d0f7130ae3728a2d08fa1b8c2448c2b12d6317670d89411fe226e43ff85530eda)) (q (ReplayFast.packedGroup 6 0x3bec39b407ba02e25f420783fd03ea257c05f897480bf0c8c23e800f0096133c02f88b3129e01ec189891f22ca252480b84bb02f2055404c894d1b2a165c1dc894707ee250c3f38a028133012c4a7891f22ca252480b8179081e0ff4212831308fa133c4d8407b80be253c4598323001e012c3d1817911ba153418481630f2a253202fc00f0096062c02f8179013201ec4c2834f11d501ee03d8ae48133405c23e840f177e01e45508099158e31941b288c700c64594457405f83160c8c02f83131d2a02f459a8137115e230445f88ab11a63a748da4137826e23c4480890301320b641c2413785ba018c2e2409991e2240c8b288fc80bf062c025805f115e0b645df840f115601e445a806915f1017e0c5831906260c8c0aa821505be11f4007804b099e04e474a8bbf081e01e40ff89dd08ce017c0cc84bb026e08fc1fe82f1154a2b5c7d5837b15d202647e08ae30a7e2c3c0eb8994833327741938e95027211f426783fd033107fe03181fe8333119c7d5805f05aa22241bd84f71f9d062e191847d001e012c14a87a302f2405c3c48315042a19b43388c4d05760abc15c82dd114a2f1461f8c1118ca04f40848199158e1ce41d0872b249e0a0c0c5865d217d1e56025847d1d911e260bc800f00960c2405b8b3f0f2a1e241fe911c8f2b012c00780b7167e22b4454811d06420b9c6304789813a138446b8b2d12211c6e33a867b127d1b9633d8eb286470c8c25f847d001e012c4a288b712d61b944a980651836248c38d8f690c961f9c8048d8b162a2bb414f8ad68e370b644b181270e33046c5f546e5801e2514025840f07ee259c4b08f87126a3e5418682788647012c007832312c6405c6f2894506260c640bc8a8504d2259a191c00f064625a44b5916512450c8e216800f0e320c8c3728789128a22dc4b58967062a24d472088e10e3630a23c4c7890e311b960078945116e25ac4a986750dca24d418f80651a3a0b745df88f88dcb003c4a9804b116e2efc70d81791ae10c8e025800f0e32388c3c48315128a22dc4b58967126a0c8c47086e518511e260078309128a25ac4e687f71c4a238239fc36d0fb91c9e25a811b069a3bf45984719801e25a2266c36d1f5213343ca8455100e3cba38bc40f07ee1a62273c8e311d10d8e1a6806501ba242c04e84e71e860d8c585454d81ba242c05b809d167d139e032834d154a3cdc5bf43c3929a13944a3406f961a39bc1a5811500de453a1c2c78922c5003e205800e867338e458e40e580ca111a007c04b097a11f4276817909ce003a037c727027d003e02584bd08fa13b40bc800f0806250c1f88947081225343778b350fb223d2007c04b0f62003c07284bd08fa13b40bc83f10806133c09c806f06220e14497895f118607d416c83c30ece1c5c19c9189063602f40ba84a309523eac770886d05a90f0e3f78725110a455c09f4385870a22e445788b105b23b2c18f8e0c870b0e144928955126e0b64032831f0cf634721c2c5c7070a247449982d9166a0d048b788f2870b0c7c603406f87e2100c1e18e95017a01bc497895f118607d48ab82d91d6d01be0378719117101be1c2892512aa25b416c834100ca01ba1c2d1e70ec61c541a0918905b22482072c409130e102449582d9080647e423e83f1117e12f42768179099e04e4072893d063e0cc4495838512f210943258fab17fd0e16216811b024e2f92072c2d9080610244ad83c31d2a25e405e811b1d6d003e02584bd08fa13b40bc87b1062605541f881650812100c267838501ca2544377894f128620f4459891f00ca45944a48425001e04e42a68b1281cb0c4c1f88e95017a039445c88c30e3322bc8f382d91d8903961898e95017a0fc420180e5153a24ba072c73f166a1ee403280e50e2a1c647bc876924ce23ea3dcc955124223dc8f3918c8e7f25744b9914123110e1625e847d09da05e41f881650812100c4a6898523f224ac16c873f12f20e1457c47b1809611f425e84ed02f21e8e23e804b0272343c336478d8aae2aba34cc6ef12990e160aa8475097a359c1c244f3896e1ec2272c3a70b8e0eea244c4751ace016c039444785b234720e4c5e7039101be08d8eb080b7015c02d8d7680971bac037804b0dc6261c244844724fa1ba44c2847d099e386c708892b09ca45944bc8b351829111e03784470dc6261c49e831f0dd20c4c24489850cea2174025806122be25e423684f305ba2cf2244c06f088e1b8c4c386e9130a012c03088e915ca122488f890105ba1cf22ebc93d11d239044c3444780de32a21c2c0730022004c02b89ac80df1ba437184470bae0e14025806f0d320c4c93e88ed08160ffc471406f931223ac1ff840b12e625a4037927d127d01be2e3831f0cf63b2c91788070ec61e546e2895d00de1be44814699a50a11642eb8385009623b46838309105611f488f8a2d0eca381456884bb1b0913ce19d878d1c1d111e27986e30dd20c4c2eb83850096018422388eb118224b474a82d9017a17161a087690e320392223c04b0bae0c64526844700f513ce37486e3070a012c23e84f309763a446b385c51c36194c4158daa8b8b3a442eb838522be1a62279c5d7070a13cc1848e1b11d623b456887ff0eda30aa279c5d7070a1a642798989118224fc3d185c489e70e142eb847d0d320c54025871b18ba13cc4b5471b8e36) (q (ReplayFast.packedGroup 6 0x215c42d897912b60c7c4cd862d1cf61b24228865f0af235bc799834d027a0e1a0e2c323086219d40fa800f0dda37941a78447061224e423884191aba0d0418d87b30c563bd43b681c524ce23ca223c00f03ea1bb418a82851dde0c94855911f039a0bc487482791b5a0c841fd840709cd0d3e1f0834f12910c8e2189041086212cc6fb88dd03ea003c3768de5129211c46ae90cb0f5618ac3f787250cda11fc4a18b35064623d2218c43103ea261a218c4b303ea003c21886ed088e2504184891b0b3237944be84691aba45a43d4831b1c0a385c34a862b1d5d111e6f2843392fa35743d387b31af61db4726926711da2cd4482443183ea254220cc4b308e245a21a7c34f12150f86184893085e305f463041f583ea0bc40078bb312750e16007893b06122452178c38503ea0bc400783c38f92239a1c2c00f02dd0d96082818283eb07d45d9831483eb0bc40fa830906ca23ac3e4893e86cb12cc184836523960b745b8436588e2403c3d387b31af61db4726926704ca23521b1d265127907d60fa800f04ce42921a7c4af0b3246546ae42f1801e0bc44a5416f8272437419a904b02dd0d062598df4851311fc3378333239e0a22178c2f1176624c2178c5d905e2253a144c56d238e0a22178c9d105e20b7c18a8341069e099c23884b309ba1e9c4a688dd116635ec3698bcb19aa25121a7c4710966137447a87a90f5625244a689431c0a1fbc39283231c610d0619991cf08e212cc3298479057613743d5872504ce0d042b68289092a45fc8e3434188e2003c462841f24d204548f28a2e864701a42ab8e7485e3003c09c833521ba3e4c0c182df1a0d0aee3298f088513474c3218288855f0e2c3f8814084bb003c47341f584ba0c52072c4b317d2464205bc4b907c101be2bf86d880bf0d3425a873e801f1a6c007404b88fa3b945fa400f801e3824082805e801f017c0378989016e261c0078951250a23b439b8ed31312003c4b589870b2e012c184911f0b7a241416e8d2e816f104c02f406f80de017c4a78413091a2532037c47d0096017c0fa83130cda18ac6f280e5001e01bc05b89c3130a24fc475897b1c9a132425a846d0e5e25cc2b083f711a210c2072c47d009607d4007806f016e11f476684ad09de2efc711866d0c5603946f387f50ffa1ffc3b7876d055e0c84816833b05ba23ca157c8df17ea2392072c0e512f507d602f8ed308fa012c02f800f061201bc05b81f5139a16f46f284111542270c4688d5483eb11f4336862b1bca3b345df8e23095a07d44bd88e511fa1d5448941f581ca379c3fe876f17ea23dc46f875512190396236895d11d6240c5fa813105ba01a437e879c816f25a4470832114ce3794279866d0c5638b46f3406fa50a017e03789510096017c461847d1d3e24bc16c809924d607d40318f951209026608a843f22ad01be03780991166017c704832308fa012c0bc80e5126219ec05b891f055e0aec4a1806513e619c43cc894885770fdc38b8f95128e23d4917806305b61c82157c115087e1b3a072c69100960c34157917b078a0fdc4a484b507850266037805f0132039445f418b9c8222c2072ce0908fa012c267817901ca22c418f867b1d3e04e459a8331115e22ac54684471f0e119c03488b906de22d2072c04b061645ec45788bb024e0b6438c40bf95262a641db89f68133026402f8e0902f201bc191847d001e012c05b80bf031603947b4864b087e011c35a40e592da249c49c83f7063e19ec07289568317062c1fb82bb05b2303408d8933063e1b9215dc921123a019418f867b1a3a0ae616e8283966a23c20c5c937124a058e18f867b05b2046c75940bf9c1205e41868e24816f306c02f409980be012c4f9805f00de003c1ed8419013238240bc8127016e25e44938f8705b20d0449c876312ca3a5205bc32300be01bc00783db0832026470481790d2211f402584cf016e0c3405f82d9023628340b1833b1d661d8c33d8bb51279058e18f893d02720d04233876306d61e3c41240bf92563e1c48e40b7896a02dc1e2809d09ca2ca408d892a8133012c326830f167501be02f83fd013225d4207895f12a2230c191800f009601bc4978163031501be032847305b230344be864b00dd026602f8e0902f2103c19180991166250c1418065017e0abe4a1800f00960c348dd83631291026602f8e0902f2103c191847d0096026445a82af11620c7c33d8e9f177e22bc4558069088d0abe18591bb115e22ec219806904da22aa04cc05f1c12103c191817901320a0c1578065017f0c442d683fd081e12fc23e800f0096133c09c8bbf0ad601e43258fa5047602fa157c93312420c7c33d8447177e07fa141c40f0d22003c025830f233202dc1e2807903fe08fe04e8aa481330ff420785ed097e1a44007804b099e0b7c185830d2376055409380b7078a02744fb8b2905e2184c04c8b5f1b162a9409e85c0833311cc393418b9c4607d44be924708fa2efc550890500f20b74579416388fa012c3298aa7157104de18f88ce817f2c2c55283b71621026604e8b4b16b2184c7e3407b813a2e0a02fc3230096017c46189511312026449782d9026e261c05f817900f623b209bca6922c502fe02f8951013224bc16c831311863a5459a80bd081e2414570895e8133017c4a888c313120c8c007804b0f4605e4476807b130e) (ReplayFast.packedGroup 6 0x3c4c484926512311b362708723067113861e2869106720ff41f885bd139a106219cc6fd115a1b9446b89110d9a11f40bc833909c11bf636688ad1222242c37288d70dc61bac48d8b85122d1b9636686e50dd63892372c6cd001e242c59a88ef05ba347a366c90b122a1c5c3d9876d0dfa246c37286cd12111b9648888ad122a1b9475088d68e3319d43e747179aba467c8218d591226246448691bf121d1bf648888ad122a1b9485288d68dcb0f948e28f5d0b86246c18e8fed12111b4e0c181728d8b447c48346b583223f5a34ac26706211a3608284eb1939197e4f189ae89df13bc5dc465d853e300a323c5530cea35cc33746438cea1b12037c4d319ee4534254806f0b711536159854c8c7b093412591f28c73353c31c8cb0871301a41c44129983e171c3ea85f0819f002400f810f0251031e06780c68c6b199c76340338a1e00ca316c4a109363af476f45f39dbe402a2f2d1cf14a9176631a811b1489111e5fa84471e651746163810f058117162e2846506ee1f1a2e2cd6d07da129c0c240d381a6035c74b45ad8b5a43722e0c06315dd16b68d88fec872b0e5476345a5a38616a22c5c47100c63be46ad456b92d6261c2cb8988886b11b421a453f858e14fc161454d85623774220403382ca033c019453f856249fa28acc010532300a019c4fd006513de32684e689df0a945d8438f884a192c7b4838f0cdd139e0c9818d0581139626d85572075131e5ef8c3e895b018c743448d892e3992223c62b022a0b1a0ffc0dd03fd10ce00792028833003c85743e1801e42a21e1c1210f050d5e28a90048683048487b432382423a4a18cc1211c650c5609092328587048416142c782420b1a160c12105810c4e090831886230484188430f82420c4a185c50f0ba10c2633f8a6084c3048413042e382422202162c121246909060908240855b04844f2427b852a296a0fac121136d06b6090888682f707747dd412d801e42f206ac0d902ca0352090c00f02f604844a5830b12760f0c0bd8f2b024205ec00781f511ce04b4185893b129648ac0d641f5801e04b471d849702f6191c007812110a2215432685a4835b466447f412d824205ec0078983061624ec4bf812d001e252c72088e71f0e1c8c4b7412d801e05ec090894b061624ec3e488e7020a49ca090c1211db205ea090c12102f60c2c0968941035a24e421f81f5069e236a0d6c471095e35748b487b306421db446d9267166a23ca096c17b0242003c0d6843f025a09763b58e4f1ab504b6090833d13aa04b20fac139224106b60d681f5067a1d8c3b58d7b1c9e357472688e483eb0c7c21941ad82720cc471d8b35059e052413d812d0ec61dac3af8e4f1aba25f418f82e2825b0cf418f926712090486090817b04ba40f44a24121929a06b44a8812111ba04c40bd830b1262053c33e864d0db63a8c789831b0b86427c096873312921f6c26184790be504860d68951024205ec1878c7321b906b60bd8121061624c422481ad11b904860fa8121128a09760bd919911ea1b9c32684711c4637944a1866b129201a42a98d5d069a3dc20fac17b024225142588471061624c4187894d09ba1e9c6bd825d12a207d446e8d91213d0976258847109ba1eb43ed87a71af624c4485867b183e3dcc4a388dd07f6250c59a90f911e904860bd825d11ba048433e830b126220f436d8ea31e26438c18d909f1af61e9c2f28a61055a357421f894884bb04840facf2b02f504864a8812103ea2532090c17b061624c409088dd1bee40b425787a71292410c1ab412182f620f441f825d129210fc090917484bb35743d587ef166a23d420389431bbe32920fad03d02f506b60bd830f1c4905ee007817b130205ec0fa81ad131107161908418835b06b40bd81c508e2111c47583210262131c19d82dd120615cc15d897b095e37dc88f893e835b253c0bdc1f5001e05ec0d68982841f162c25541ad891a19d40bd800f129622f40d6893b1c36447c47388ff06423f920d6c00f12960b7c18f83151fca099447f417b82f612cc0fa81ad041e2d1c3d9876d24ce1e4a107c1f502f625420d6c17b03ea0c8c4a0417b888e05ec0d6820f064233fa107c471201e1ecc88f876d24ce23520d6c323088e05ec46d8321096618f419d82dd13a223ca0bdc675088e12cc0078295091a0974184817b121620f441f88dd116604c45a384710f521eac1a082851c0a1c9431591a90d16450c192800300c60bbc1078141022a385c78782c50fda07340d6868c84bb0c8c12e83e11215123613781c4888f386c8a481c4870b04e41988b371c750c8e78f82690389097610a8314838b003c0e2898103ea003c0e28983038a09740078385042a111c4a5425d838a0c8c12e800f1c82252a241c4971d1d0c8e0e2800f06463a8449d4323801e07140fa86ed001e252c18f815d18120cc416e8d22838b07d40e28323131110c619e84198ec618f46bd8e1f090a120c801432386460714475894f069f0c8439a876b06790c8e0fa81c513120c8c00781c51d4224fa191c1c5001e07d4376894f063e0cc459a8d2305ba240a0e2c1c506460d3c184893c869f10c400781f50dda0c5414284710cea0d043158eaf1cd50c8e0e28431001e07d437682df062a08542598471201e1ea470291a90f561fbc3d38e1f0cea0d043158de50cda19ac23f8553129a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c5ad4345852e0a945b04339867233ac14b8ce086730a9414f8cda8617184465142bf846e079c4f44267a48632c2132c26504ce34041508d2c84cf099415382991a2109965fc8bdd05362f9a0fec2a505522f9a0e2c1c5178d06e60dc8c88838b2f3c10d8b1e837332e410d8b4882cb27144df8599138105060fe88be827f003c723400b801620f2070c47105b2368a04fcd5d1cc610ea005c835001640a404f400b8016218200ccc11187e0a7c63b40138d5a32f2005c00b1db220d404f8867105607148e4400b8322064c005883902aa06e2005c8351db2219c04f801d001600640098123087e32842c940c784ca096a04fc18d03262144007809f106a45f4884409f906a2144007917d031a064c17c40739d06096a019c7670e4a1d8c70f8d7b1dc63d4475d401f9b9a3c9c31386be80370f4431d401584ce096a006c01502ca0fd40b2807310aa00cc41f88470da2006c42e86911db635743d687db0f4e387c00a886902ca00341a4801f0a1e0d1c1fd80c710820fb42e185bf214620b412d922523f620ea019c07310aa2bd400d801502ca0d1428484fd0b6e00cc376885d108e21942cb8d5507f6040c4209063162100ce019801480e7116400a401b8802005600a885500360ff40b240158036027c00a881d027e0c2c40a4015907e027c26b800d002a006c15f8073027e03841858181220621ba070c4710282027c807813f0f661c7400d82bf061605941a483470c0602f426b800d002a01cc1a2818110de019444580e1157e21c430783b71585027e0a0809f00360afc0b28349068e227c41490450f661c7419c8603017a462219cc09f1052006c15f889f09ae003400a8073084e440a04fc14109ae003400a801b057e01cc0b2850d0a1e13f43708a470b9e1a248f986d70636027c19c910310810ce640d9263165620520a0c01b02ca050419c88290dba209a19cc14109ae006c445800d002a0afc0398165068a0ce47b486dd0dce228c50c889e8673003400a801b057e01cc286850f09fa229c44e86e10b9e440c8f9809f0dad050600d816507e605042168eda8283135c006801500360afc03983450282207c413882111761b141a686e702362c2c40c84d9233210120a0c8470282006c19c830b10e50ce626b800d002a006c15f8073068a0ce4032834d157e109e18581808673006c42082bf87f205920a0c83f027f11c419087350baa202436485c323e602f45b784de8163046c8fe401b868a003400f801b002a204c09f811510ba05042c980b108fa11fc0c18073108201948818abf0cc610bc56240b1902604fc08a885d028239b441b801f002a003400d859308da20fc05882bf084e0ce43d587251b6220b40989197068220c2213c2bf102604fc08a885d0282007c00a800d0036164c36a84271b6205e2213c84710ba0d1428484fd1c1221942db859721e231ba15fc813027e045442e81411cda20dc28484fd0c9a219415f86d5108e16dc2cb8418857f204c09f885d022a050473688370c9a219400f8015001a006c2c984b70c5611b4058816506721ea43d987ad0ac2381438e87db225e20ec21384410b8617dc1f788410aae0afc418444182ca47cc1f780bd23122102213c18310ba21940b2850909fa211c2db859718e242e43764141868a10b423c8e91109a110476d8339108e18ac3d48597224504fe0b2800d003e141427e8015028201c441f885d10620b74031813f0e4a1eac19c8e9107ee049442085770f190ce642a8af5168d05060b284d1001a109c1a3801506720184039847f07ee215457a847109ba1eac39287f302810ce619c81831ce605e219cc165068a003400f801b002a0ce474883f107ee04942c988471e52210219cc165068a215457a8b470f561c9419c800d003e01945978aab025e376c09240b1801a142400f801b09fa005412d86fd024a204c2c980b110aa060c13c85bb0ac62f14315863d100a371c2dc86ad00e618c442045bb803e0054006801b0dfa164c08d88370242204c09280b115ea21545a387b30e3a060c12d85bb01ce0274423898d00e62af22ddc01f001a1bf44098125016205941a2806100ca0ce6420847f07de0ce2058c85d1026003400d80b104b6142427e800f0daa16ec42386e50b36027466c8b2716d204f455146fd8a1213f41a28f690b72096c006801b01623a4418981830c7a45e2372c63d04891b561f881648d9b193474146c5904222ec4118f33103d09161228cf504b50c6619283188d17071436a44e18d06192c7b486bf1b8e3eba218c28505820c948f590e91331104e34590c123550f1619288791c250ce62ba8f7a84b70f14485833911ae0c8448d831d12123fb418d8ea30d360c4c0be825b13ce241a19cc339082605dc48a8471121609ac26f88ef234e1eca209d27306710f162708911086224541e28691001e0ce420884130816243448b85bd139a243c362891b0dc6353a362c3c50772171c3f1891289c310c448a83ff067110c6485847109be1e9c6bd84e1123610c43628bb31211096e18c825b1e1d1b162388e4d11ae3cac896891889c3242c27088d708e2137c3d9876d166a1be447744e189c20a5426b890b02ba226c484817d0d8a0c9447782dd188513864858431a442241a19cc90b0672246c36688d706421384218891486731b3446b84e1122a0ce42f490b91216) (ReplayFast.packedGroup 6 0x171c26d8481205d0c260d282f19ab625bc4ac88ff0fb203ee4c185c712dd02a613780c5080e02a2076c5350365031620586ec8153031426280a90b4a02b41ec84a70ba502a6062840b098a063418480fb0f2603b41d680a907b103b607685b705e103b626280ec81f71314090864d01db1afc76e858101da03ec05485b702d90c2629a815184d606ca062c26f1b12102c3768151015203140a9919b061208220a8c26f1b12102c376818d0b6e0544325858d098214ec0c683c906120d6c6cd83230c5a19ba1adc011033e401a184c18d09aa17043e34151831a3624137840b0dda192c8d1858d0982109429d84d50c0600840da8151021e0c2437e85010756158a178d0f3062105ee28c838102f50b2623c8d9484f31b0c070422988f2194c29f82c3058e15d42a640c982720cc406485cf09d6123210ac2630ff608a2070c94d130e216410a88bf033209e407082f1127a11c41ad82c909ba1ecc3b682790df22cf2164c2c9095e12cc2588979130a259c2e0c7f90ca611e42128139057618b475e81ac86b7226c47442f1930e085445f827901c2066426b8e1b06b61bb419282f086b7261c10a88bf04f2038419ec64d001b0a1416182c1008a003213cc31f064224f478288e881c308540cc892b10b6215c4c380e1130a1c643f240e1930e08540cc835b125638a44bc843f022a478c07042158b820d6c4c385d7130e085413c833c8baf0c6c18f8321127a386447445c1842a261c26b80dd0b820c7c190893d0fa623a22e0c33b04f31d8c3b58e1f1c9e1c046128984842b08544bf84cf001e11d425d827901ba31040bc8b3501ba240460a85c084f309e41adc2d9125509e613c897f042a175c16c863d125504fe374813e842b25fc2ed898518360d6c4bc4147842a051a25bc215096d1b3610a8da684b71b3412d46b58d6a096a037c21500dd20967f9825a8da31b4412d453f842a14fa411c21519ed1b26364825a904308548a34507842a141a40fc2151ea9207610a89cc9037085490043418682096a362c6c504b511ae10a846a90333f6412d48179ffa096a40ac2151da9204e10a8f3e8173085405c480b842a2992404c2151a05201e10a8f46900b08547e547ff842a2f4a3fec2151ebd1fee10a8dd48fef085472a47f5842a43d23f9c21510ed1fc610a8c728fdb085461947e7842a39c23f1c21518711f7610a92868f9f085454d465b842a196a3e6c2151eed1f2e10a8dd685db0854176404d842a01323e3c2151e3107d610a81f48f733e3c12d47b1a4da096a3d1c21524751e7610a90228f3308547db4795842a475a3c9c2151fd11e3610a88828f1345cc12d4783842a4352285c2150a151dbe10a909a8eab08547cd473f842a2d7a39cc21520351cde10a8fea878708541e14735842a360213fc27f04b51cce10a8d7e8e5f08543e645f39ad6096a277c4ef04b508e611c825a8343068412d41b7842a06da11ec23d04b508d611a825a861b0c3412d4237846e096a11dc23b04b502be057825a8447088c12d42298452096a113c22704b50836106825a844b089412d42098412096a055c0ab04b5067e0cf825a836308540d841b3842a06ca0d7c215035d09d613a825a84d309a412d45bd842a16f2109c215042516ce2d9825a8b6316c412d41a38346096a0d5c1ab04b516e610a85b8862708541894311842a0c42138c27104b5082e105825a8bb725e44c386751cba24ac2ed893d04f3037488f913904f1176e33a831f1fca24043e48b3511d116d6721825a8b4b16d412d435b801e24ac093811b119104fe25d8475001e10fc3258f690bb604fc35c80470d020f247d785a506b507362f9825a83530734286419992fe22fc4a6885710b6261c0cc89850e5e24ac94281a88e5f261c45f872f08161ccc93e88e88e67259c88f8131064206644c2890105ba4444393472f927a1f243974199801e12fc3748d650822102c474895b12ce066460d892a8333464c0cc893d12f21a0c60e40ad815a096a397d28511d11cae912825a8e4f44e412d4721864a436a38bc32502591c066ae8d59208625e44b391bf12b51bf62c9866e828f03d40a346e599962bec6998d3509ea34da370c11b125112de6c0901b203a12da19cc3391906322414d8c848dbb076484046d7a12a066a218c5a705a5003600684308827003420943c5801a0f12316c00d0c5917ce00685f28d6b003435a45e5801a17922d2c00d0b491b5600690cc81a7003406945c5801a1712368c00d24310a2600682888193003406446c9801a1c020cec00d0339061600681848d8b003444c4651801a21f231ec00d22bd180e00691608bbb003468945d5801a30da2e7c00d1f2116fe0068e3c8b77003471b45b7801a3cc2145c00d051516a600691d8835b00340d641cf801a073a2d3c00d0fd9164e0068a148ac700347ad4515801a411a0abc00d02ad144600685dc8a1f003476f450d801a1942284c00d1be114160068e5e89fb00342d344ef801a16a226cc00d0a2100860068020896f160484b41238246049c0238c3c88b3003c35686ec840f081c12d444186fa15da213c42708820a8c7cf444198960aa4601443b8876205c28a443b976e2ee414b8bb0884f13bc5e144058a6246f2200c6ed19790fce1a48a3d14f60a7c5354349869228e45244349852e0a945384347847a0c4a1a2c34516da)) (q (ReplayFast.packedGroup 6 0x3004051c00f030500960098acb01722e4c14a8bc9004a03ac1a280df0402028c1a38c93014a050630c861b0cd502960a0859b116d028e10082951792009407580b90026028c1da8acb17260d1403f834724b62d44123824d03a231e40528c948403004c0828c0081d703f4342881e8173009412580f301723dac3aa40b9868e2d42012cd0d004a08ec1a240258026325c686823d1926089419c80b91922009464a85ef0a82028c16d823d192615ec0c4851d0ab61efc3db859f0c5e3cec16c88968147186c65e4025804a181465e4025802602e4648822506720204686823d1926003c64c8025076a0edc3968c8f172642343a9870301461a3460040a386fa0e6456581e523bd0096686800f002608f41128339017232446498025010215ec64b851d0406028a012cc93004a00bc5658c8f0206094c1cc8c79083a076c2a183e901d62e4a051c081014502e6686823d044a0ce40098c93192e003c5e48349017208042f6833b192a08c4177433b8bda02042bd907319321d4c3ab86f30eea1bec6cc8c8f0a5a0e5c3338e7718f21b7456581f720660e52177c08105de323c01780a38146037419d42ef8a5a0e5c6be827103ee107456583e9004a2e4c06f80a28463004c686823d192602e41128339010215ec64b851d04071c1c387874f0df6080c17785a28403004c686823d1926089419c80810af608c410040b997920ed41db80b88463325c28e8bc90ea61d5c3ba86fb0b4236641184225844a343219dc183180108c61da80b997b2323a009c0b9068a3434009822504620ce2177c2df067508c611e8ced05b62ce205ccd0d0476004e15282971a1a2f240098349052a0c4c1888683068e33b410c80b919c21abc1778231078212aa05cc6b71d52130c05c4013852e0a946868345043a004c688454d8a9a0a9414b8a728a9b292c14d8a3a868b0d142a643479a1a004e00983471a1916de53e829f147d131e2638c4c8b57287c50d8299140101de1be80768a9b2d0414d8b488a7f25444a789451296190c4a344dd91aa026447a43f393960fca26dcc4b0cba30d2260c3cd1b951236135823b000608b411d80fb000610ec245c2e9062112166738d2904362d9a04cc099232603ea22cc60908b1120616b918288db46bc1684469862609a219dc691061d02662408099067603ec04f8469067603ec16c868b1d4e25f2234c33b01f611a4814897a88d30cec04f80fa8677003c4bb80fb02620b6408d846d1d9d0266240833b064211a404c800f1dce260a19dc48108d2026400785ab1dce260407d82d906761d9470291dd091612140078697109e214c319898288d3003c04c815d0242002c0be84691fda123493388ff0b76177c209448d8ed21f6c2348fed0b86003c4bf812100163a9c24387f921da17d2234c0fb05b2003c4c18321067600cc192811518c210fc376409981f640a404c8469063603ec16c868b131211c47cc80fb0242002c24385df0b761fe420989692026298c481409988d20c6c75180fb05b21a2c09884710242026476744879fda16ec8e64481861e120418d8ea322cd1206007893b08d303ec238813105b23ef2196c32d06210f762ab85f881f703ec0078121125103ee09080fb123d0eb62388f148647048463187a30cd503ee19180fb030a0c3a1d2d13d20850c8e07d815d074a0c8c261843f0c96048407d815d064611e40078a17026643ca1d2c0fb02ba048448e83a5125e19ec18f8323087e045415c8eb2874b3cac07dc12101f60e9448e830f11363b6449743a582420e94497834f01f50e9609080fb1d4e0c4c7f690b90b8624941f28015115d0db6753892c864703ec1918121123a249c23484af061e247c795892f063e04848b4891e86b73c140c1432781ba060a191c0fb030b05540078e3a81f7048446c40c58a6a16e2058c21302aa0612054c015015202c41898000816302a406280b1046a03ea184c51f1b6d031605484c5018a02a409080008163048405840fb8b4a02b407d881685e3055435981a5864e0c1207dc58104e2366a058c5a5015a205c05886b8818b09ac25b40b1894a1314351865907b2101c6c440a98816101c13780c5015201247b4804107ea131405881210d5a0f641d280e1034a0bc44b7895901f624a41b682d907ba45c43cb42f19ab61ecc3b6848105e2400449042f18f4e1ecc3c7876d205e171c54741a59292252c4a389430d3240fc6ae40b184de0384203835b0162250c2ab8d2081630d6c13780c5015201241fa8f69080e038419183ad0162069418487a70f661e3c70f876d02720bc447b895f12aa0b74765833f22ba24ca178c55711f624141b685c71e4a3b2c24380bd1e9623ca0d2c2f107ea0692178c9210aae23c20d2d02705e102c6024804107ea09bc07081a50162249c12ec25d200102c66ae87b30eda02c454785c70903400449240b19aba1eac39287a90ac21e9c3c784c50bea16441ec8581074a1afc3158fdf1096454c8178381016224921d6c26f018a02a40248f69008a03841ad840712ee25642ab88ff034a1b8452e892886b709bc06280a9009201041fa8f69080e038419180c5098a03847b483f50bf217dc2c880fb0b021afc315864d06b6171c4928e1512d90d6e4978e1512f90c8e3ea8e1f0646252c4c1896f1d96479c5c6893a86471f7c72787d50f1e35744be896d12ae) (ReplayFast.packedGroup 6 0x4665a18ce916d2062468d80fb058a0f4c3b08d250702146417c8d2d18c61cdc0e881e717ce332402885890e8e44043b981190e110be668d83d31a4a146407d81210c560be43f681b1035e2f9c13284fb001230c4149877105be36743a78589199209441298ba3040234aa17cc38103a2079c66480e98a86157c1c087bf0f821dcc3828777013a03a2168c17924190afe07e928c85730be4884428180c623ca130c2610f9222a2130c00f166a1a6c45588c305ba0c7c68a41e98966135c07581e902fe22a41908df722b222c20f4c6c303d2098470d82b884c3410445841e99e461c6445d84b30d22135c36188b1063e266c6fd82d70c56427445540eb81d6003c0c18e111152026445940eb916222cc187867b063e03ac45d843f022a02fa075c099115203ec07584af166a31ec45540eb801e22f205fd18701f5024e09c86d280630b5401883170062024c07c80a30062370421140938062109421580fd229600c411b804101260e6c2e74031812600c421282d51b12127c24883d912c603ac0f4826112f2180c05f84eb21c2165c374897a817f109424f849107b202fc4b14261808a37220f4c42505aa3624018809301d6127c24883d908be107c20a80f307da07a42a38a3483d3115c22f82d5084a36240498031093e12441ec896301d6107c0798105050210541f6818d085207a44cc866f0a221bb4326812721c228a41db89e083d30b542128d89017d03ae212849f09220f644b1861b017d024e2308239012603ac6e18422812714743c181e7211d00c6049803101d7048411c84570f4609843374093944600c411c84570c2604140c1925b09d6176a02cc7a30ce100c6212842b01d607a4075842505aa3624018809305660162049c0eb139600c421282d51b120634251846100b214e41e24031857e03ac21282d51b1210a42158461024208d404983150c1200c4169821b03ce27c44ef879d085e27d215fc0eb084a0b546c4842b08c20afc28b82b31b062a0423681e718c50afe212842b03d30114158812a81d707a453c8a6f057e03ec11a80eb05361cdc54a42bf950207a615f837f03ce091c01882d103d2079c92e82d5151227ec2a58617146907a6123803103ce0b4421182d503d10b4607d82350fda318c10d8604857f08dc1d98457057e1cdc33742bf846e010421282d51b120b4428b87dd057d0b4615f8093801e0904049848c857f109416a8d8908c2016429c82bf05a10f4e09087c704690b5616a8049084a3e0c214842b0bbe003c09080fb0f8e101c1e9830d052604ac0c185aa87a70b5421285df02420f4c29d842908ae48b22efc2d5084a3e0c20184070bbd190e0e586d08c67031c6cd41f58a5e07d216ac2d50242288c082818309d62a22317c4a309420692316ce3b02f9182617289ca8c0b277c4fa82a113d50b5622f84570c060e8c3d182351446041425184a102f22064780842908560a4c230825104aa0b52301c03b03e20b1408190e51446128c2308eff02f1177e0c18a228bb707cc338451597ae085c5e64203991628ec012408d82ae023428a820302b5175e08e8b3e87af1aac1eb85bc8ba7346c10d8b628b9f000c87045c18f3245e22ddc2b11e4d16c691e8c408b471e5425545a197fa0764559427784ee2ea22cfc00318cd156e3868b188a3b14d402281b289cf16f42c1907d0a621fa2227c00f1d590db605b891e85070b7437a40b7850623641b6891d029e0c7405b88af057204d47e185e920f224921b6c36d125237fc15c436d816e22bc15c828311b20db409a8fc32172170c1f2892486db02dc45782b9026a0a0c46c891d063a3d748948924816f0ae405b90ef125502de15c836d125202dc36f892c816f139c15c85e9124a0db4494828311b203ec3718dff08162474491814f150e02da1b6c2b9089e1ecc3b6851d123a0db415c84e70b8617a400a840d124914761418a0f11b1113e8218d59089d139e15c81351f850ae615c8929125e0a0c46c8e41123a0c8438b448982621e0400a42b9925e0a0c1a788d885070a0c4958489125e0ae427388af1d2a02f48278b35124a23c48f386a485730ae4244ce490dc6122215cc91d125e19ec18f82831256139c4578331027214740ba84a30572200419f85c70ec61d9c4928e1f0e4a2cd477986c703fe49e228ec91d125e0a0c49580d91f0e2492273d285091324a423884df0f661db459a8af085070a0c877892e85070a0c11f8928889f248c203892085070a0c13788ae850711c426b80dd0306137c70887a70f56247470f8725063e19ec227919705050fa64bb843f13010f0625d8488844b1744112438388de0e0a1cad1cf0861033e3748e66802f005c0674349852a267a0bdc02b02f50d1e09d8720868b139c005433b8326189426c42af88a60aba19cc4d10ca10bbe2d886c883eb139c0fa423f9dda0a64375840905de2efc06e81ff00f209a4946823e85df0a6423e8eed0dd61024007895300ca03747c6905c853309bc20788b508fa1bac0078f8d00f243ac455429185621e0a045c08b100908ee00786211a1a049c087900c8463003c3f54225933e0a44686420382260b0a100c57d01060812075ca6f0532282a05cc1550621029632682c68027343418880250536004c686800f014a3844686800f06c902960be8c0e804b004c01280a501fe3002052c0131a1a))) (q (q (ReplayFast.packedGroup 6 0x3ec090800f02663044626904d09ba0a340ef8f57158d0b3e1d580f6854f0fac233429f8e66168a12ec3030e65090630a841c84073bac6cb86531b750786254849d0946125c17d87fa817f1a243ca409984062842009d03515aa17bc1208c0a8007078406381e1046a02640018013001e08cc00a86ed030202fc7f68253156e1372074c51901d10786001831283b72b4c0f081da817f000c18740998272000c1878e9504a211b2001c003013202fc007894b018e23d400a88b303063fea05fc00304ba0c3434886db017d097612e80fa813303ec007829f0132097447340bf81f6003c49d89830cf60c7c0b180bf022a0fa214fc003061a24c4007894b0d52004c36d8f0908c107f659a84228007000c18881fd23ee028c001408b8062022a0fec003001e05f2001c003062107160e286ce8007000c173879a8007000c0fe420394620a7c50e41fd83fa1ab435480fb18de302c154829f178230ec2458a57024236f20fec6ad0d523124637812101f60a9c14d8bc1187601146e841c58132046c472413382fa131a091c0410a5e06da026c52d1b51009616d80fa8027185c3338661089a00940268013022204840918132802706e4009404d802601340dcc313018d013601280130cce198422680c7001e0c441728d5f0242115c0878122804b004c4fc866101f611345e480130ad2199c1678121001e009402684950d5e18a4187831308021ad419740258cc21134007817d004a03ea009c6670cc20484009830f0d5e06e40e2810b142d07162268661002606e41878667059e03ec09081c5040607f20e2c2e9089a198400982e303720c441678121038a005407d800f02fe28c450882a514410716793850303890ba6330801303720b3c333830f024213540fe42e381f604841f941fd8246049c004842b1ed20e3c4c541b9859e11343308667002603ec0908bc9139604cc0dc84d51d7a07167f08576837311343308456826704e422b40139d6a004a026c133142d004e00784810dda0c3435086af08b2199c330844d01f607f41838013061a0c1c07d82e905d60d1c02681b9054a4512026c45702420b8c02641b9824203ec0dc82a7085207121a3c12101f60d1c65c82a7179e10a60878a16809b3fd40268f68868f03ec1528cfd0846085c21480f9068d0c1e07d854d05d2197c07e842283fb113433086670902116400786ed03fa1a84357830d060e0ba45a1842301f23e2a183c0fb179204847458307021a285a0fec30d05ca0b9c2428b4303fa108c07c8002890b03ec101801289030b3c330812100164732234c41d1846107a230c8dd12a226444a4444d846a04843d142038a9a1132012c4db0406303c14b854d0049115e07d800f02fa109a226c5b714d90fae1f586d2859f0b3c198844c859f048422684fb152e04e412882cf1ac23d24149444d8242003c07d852b0a5e05f421381270a5a11347b48312889b048400780fb0a5614bc0be856d084e049c30b852d0a5600546cb841e868f31bc1528c0a825319d42cb81288043002c1a3802084070a9414d820281d30e04074442996ae08645c041fd81f6048464f86a91a5a07f414f8d0105d2043c6dd8b42884708cc92d43d3902e16942c0439d897e11f40079229019e18fc0e6430b99f2085c5bd42f99ad2007a137c3d10b7909a636a90cf004108ce30980b984d2092c13680b904de08cc17c830b1d2a05e455e840f07890c2e136826f017209a4124824b048e08cc17c844d06162a5c0bc430ba0fe16c4627898f13462352119c269017209bc11981810c36316a119c139046509a61ce861b061609a21e2c1ff226d0e76068818d017209bc1348041251a1ff44028409010e17542ac437f8d7a0cee3418794865b31946358ac7056a3082068c0b90c36034413790370c36034405c826f02720cc4369832d02ce316a196c0d11c750c5e31789ca83631a7434740d181a202e413782690362184407186eb03610c560bf863a8363184c0d8430b817234c217cc40f00f10b1605c861b0c710a865d38b99155213d45d242658ba6338a120c1e303ae2b7a068c40901a108ce124824b0da508ae0ee8bfc841f186c65841e9918207a446141e5873a35320d8c0b90c7209a208cc733041d03ae0bf8eac81c7060c75640d184de46da05cc0fb01720b6c13681e511e902e60f280fb001e09bc134826d023202e4071831306221a0c1958f9d0496094412c80d1060e23d40cb830b1686051c946886b2382131430b86b70a56159419d40e384d20464136826f03ca04840d880bd054203ac00783130466252c0718944836302e47804119823209bc07d800f04d209b430d817f1822065c26e40eb81d6232a08cc12104d209b40d884fb04821ce43e787ed10261cd43d180fb001e09bc08c8247045609940c08c47188a305c27a8aba854309a419684688467131430d84b683cb03ec0f2826904da0c4c3738323090107960f2825104aa2a5c136809911a90796137826904da003c1888f9d09b9076e0ed81e5159104665a18485023208cc3b082c516c6086c671423382320be45a183150542086c65f825104662e6a150cb4d16a6079c5b1812101f61f3c3f681b1035e2db459084fb00120a84618825116b61dc41298b1705261d3c5b582df04010c5608c84f505f32d0c17c821b19ca0f4c67142f996862d945a983d30ba5) (ReplayFast.packedGroup 6 0x6c32685d100060c2417582d3002d0bae00b83090dd207f60fe82ea8613006c13d83d51ed21934183d14b058d0c0e0be812485e3000c2ad42eb80060c52143d01f002d0076001801c84f7005c143827b0dd2005c0fe800309e20a1e001828684f7000c91180168037000c00d801704f60b4e082863a84f703f400dc00305a6006c18184c50d76380c1b6801704f60bc481b427b8006407c1758a89101236fc3a4811304f50c0e001801700360db4341867f2446407c3518fdd0ffa0a4a169c231002d006e001801705a613ac3f58003002e0b4c275801a85a7000c00b82d307a20c0c3f542d3802e0b4c181c1fd02fd0bf6001867883930dd40e442eb80062a2a172c003203d0b4e0928016850f0f1c1224125800618ea00bc017024a096e00182c705c904963268124846b0b4c1438642824b000c2d282eb0d3a096c09280170c9218fc11a8c2f0bca094c8e042eb8006169412d8245015e02ac1da8cfb00061a441098cb111261f143a79077175e09441ca4273800634ea12dc0030b4a096c13982450d72100c00b8fc514560ed400182570d220b6c17482eb0426224c3e2874f1b9e1732175c691196632ec18487c50e9e373c12a8b9685d3000c6a842db800633ea139c0030b4a096c12280ad0662000c81b425b802e02940018125002e169412280ad0662000c2d284c50dd234e40bf8203016e24744cb89b5089226ca101c0031d09049612d8124834b000c620413b8006288a092c003002e169412280ad024a05e4742836c825713ac1b4412580061a0c00ec1550349005e00180170b4a0914057801d0da204ac2da8199093636ec092820306ba1b141bc813b04e504ae00185a5048a005c057864d0c9604aa101c0af0406049200ec4f70015005e00e8f67049e005a0ebc51b03ae36e2121c00304850b0e0018b4f043633020f4c1e911790ade0ae817e845307c42114213842610641148182801f003c11b429b8fc61ff485382fd1b050a263e0855e8453000c2fe4213800631520edc003031a064431d41c5916622f47f6847109be1ecc3b6824d063206be800836c830f373417d82fd098105ae0018a4114fe27f45418645149d048e0018a88820f03e408381e70845041e00180f90056333c02881071a92148c09e8bf1103e4a3481883b5085a05ac0dd410780061cdc09e8bf0806f000c0208fdb100e06bc09181b70f8e07446a484fb0a261cfc0f38aff038a00dc3aa8ba6806f000c69e81c5199e014401583430736000c66781871a8a33cc2bd808303b6095c6a3803720da1d1c3a886f10f420804083861f05be0a4c68541db800633cc0418d450af6061c83587470ea21bc4102810705be0a4c52941c5800603e462941b98006314a0c2c003241904860018eac81f7000c62d40f5800618e2067c003244502e600187ea8003000c00040a98172000c29781f30366001c0548a350a02084c3f382c30a92123c73b80cf0cce0002067c00308461f9c156803121ae157413140a9800607cc3f382290e6a1dbc21180a9020a4362054c0030846101c4b180a91dba033c4bc859b0c5a4382054c47f051219b420886ec8033076c56980190f0e2b3200cc1e31091000e0018018804b3dfc821400f81ea108a001c00302423924001800f004a27cc1874025830a0062007c00f004a0484093800301f60b645f5400f804a0484093800301f6252400788f505b62faa007c019001e03ec4a58e1500062f140c18f951ea6250c0548f331289009607d86cf02420064001800f05b2046c8ab813921e60cc449c831f1a45006600180fb0242003c0be8019024e07145e24019804a006414d82e880330ba4001800f02fa11e407d812100323da40dc429b801e05f40018121056e01140878c3f05361e4c063429b800603ec63b829b18990ba621f81b885cf05f474241998a0613ec28785b4832f1ba40078ff71f920e72074cbef17aa2fc427a8bf280b3016434d823104660db407483ff0816135c06e8199001e2074655819704d605b647c88fb12063cb448240e9846208cc02c800f0f8e102c3d182470e7e20746688b0116ee34fc6a281dd01d1016611e847d00b213ac0b6423d801e18e4275844e846b0ae41b642319c120414609842282db3824007816d047a08c411a84bb1aea09bc31d4235846208f409382351c12003c28391ad05cb18841b64231847a05b4118423d88fa003c0b6823d1332170211ec81b1c12003c3c182350a0e46cc466836c846b1bac3058ff682db3824007823302da08d41b6823b0846091c1b6823d04663ab4171c531014508f60448147103e07e43308620846b382434d824b001e206c39f836d045a178c45d88c122ca230a0b6ce0908fa003c27684bd0b7a4a3402c86388267003c25f837e81df48a428440a38b0a16e204cc1f30cd5009604c800f004a03bc0be8e950d290096012800305ce03ec090843b024e27cc099830e804b000c173809901f6048401281391c220c3c4f9812717f621b4079816c804b000c626802509b9026600180fb01460b8c188830f047a08d482681210016000c07d81270d0a109423c8f690c96130c02386692012026435b83e70b4e3af42874019887210dc804801885c7028c00180fb02420b8c23c812705ca109c173c32304690b9609081270146000c07d8c6320990b8e05180030cda318c099ce110006)) (q (ReplayFast.packedGroup 6 0x122a354c9430d52237c1808955183625747d983f112a51aa64a1831f0cf605dc45a861f9fca0fe22cece4111bd138611f895a87fb1a0c00ec1551e02092c00e40e592aa256c27087a707fa257c0728f2b12b913866ad895887fb387c8f38ecb017a3a5449940e592b2256c1fe80b71c3624cc20e8471233e03943d9876d04e2130e933813687fb138403c84c312b101e659a83c500f20ff2270c4c3250a2562261d19f0f661db48da83f9966a04da1c2c59d042509b616e8136835b0c84361816f035a410c3d3902d04da4274190862b1bf509b60ae817f0d8624fc192826d0dda31820d6c16f06421b0c84e862b1bf623044ae8f5d1f2a25cc1fc86ec82df0c846b1843f022a1e9c3d5902d0e4a05bc0d6887f06d906b63d3902d0f563da41a5843f022a192c0d688b11cb2371c49941ad887e3da4023864b09861a0c78484e10ad206b20b7c19100160c6441c4137826e1e9c354413791ea05bc482861f11e60c7c33d81370ebe40b41c288d48d5304dc6ad88fe8c3f23d40b78905026e0c9475088d502fa12d619084c682df23d409b816f02fa12d47f68b9111e2133616c81a4896b0ccc09b816f02fa235447a88f3063a131a0b7c13702dd10362068014889704c47158fb4881f13ac20043fd88020eee27582ea8193047c064416d81ba108a09bc13711ea20bc34d86e9120a05b4480813f11fa112c47c84b507fa23dc1fb841111f622ac2e38b85074e3e1c46a83bb081d112e0b689010d3623d4482813707e2102c47d88ab170a3e1c46a8423081f1cac47943fd86fa0ed41a686a90c3d05b609b86e9105e103c31b840911ee1aa447e88f9069a187a09bc69b099a23cc48188f5120a0c7c09b88fb02da102414c86eb11f209cc225833111a904de1ff83fd026d133634d84cd026e240447a89050e1a0c842448902899b23d434d89050e1a0c84481840905323bb447c88f7099a0ff447d470d91aa1a6c93e8233026d05b64808137081605b209bc70d026e23e448088f51156241447d8b8511aa1c3c74a80bd23ce1c548c4840311ed1c3e47a890511f63e1c479470d826e0fc447c4137920223d448289031e5a23ec09b80d911aa0c84720871711e504de48088f5120a240c1f888f90e1a04dc479470d91ea3a5419288d5064204b2307c49702aa1fea137c60f04dd1c1e0bc855e8e0b360c3a44703820a0492380c2d7061d13e627c920e8d47084c18485ef05d1097625586a308d5000e001825c8333000c0cc45cb8006172a074c00301d10b9e00182e6862f000c18b443d800610f2150c0030541099600182648df7000c7a246f98006380228ac0030a291bde001920685a3000c16846f58006294a17cc00305f1083e001820e8617000c18543d380060f4a071c00301c503ae00180ea8cab000c32a435380060d4a15ec0030579079600181e4882f000c20b46f3800647ba372c0030ded08960018224853b000c14e44e78006139a371c0031c051b86001878c8dbf000c37240c98006032236ec00314091b5600187b88b6b000c2da42f780060bda00fc003003d138600184e084cf000c1334631800618c21a4c0030691073600181cc87bf000c1ef46d380062092320c0030c81178e00185e2816b000c05a46cf80063b72364c00315b11b160018fbe8bbb000c2ee46bf80063aaa35ec00319011aee0018e688d73000c68646b780062c6a35ac00318d118de00186368d67000c3dd46af8006337a310c0030c411ab600191548573000c15c46a9800643fa13bc00304ed1a9600190248d43000c6f046998006387234bc0031af11a5600187c28d1f000c5a74685800631f233fc003148519e60018a508cbf000c4f7465d800627b2328c00316e919160018cce8c87000c5bd463b80062dca31cc003174918be0018d168c5b000c699461f8006350a30bc00315f918560018cf08c23000c684460980063142302c0031a79180e0018ccc8bfb000c35f45e580061ae22efc0030d79176e0018d408bab000c58145d38006351a2e8c00316f1173e0018baa8b9b000c62b45c18006334a2dcc003191916de0018bcc8b63000c52045ab800632c22d1c003195916660018c868aef000c5a245658006329a122c0030489157e0018c048abb000c567455b8006326a2acc003164515360018a068a2f000c504451180062f5a281c00317dd14060018bba89ef000c5ae44f180062962276c003170d13760018bf689b7000c55644c78006313a260c00315d512de00189d6895f000c53a4495800629da248c0031449123e00189d8860b000c182448d800627f2245c00315f512160018afe8903000c6a4446d80063462230c003160911660018cae88af000c62c444f80062a7a226c003166511260018bf08877000c5cc44398006330a21bc003183110a60018cc4884f000c56d441980062f52200c00315790fce0018b9e87d7000c4ff43e980062eb21f3c003174d0f560018b94878f000c58c42ff80060bfa1cec00319b90e560018b9c871f000c613437f800633021bcc00319e50da60018b5486bb000c67c434780062b9a197c00315510c8e0018ba0862b000c5c7431380062d8a188c00315dd0c3e0018d14861b000c5be43098006352a183c00319ad0bae0018b0685a7000c5d742878b32084a13dc0031a61005e00d864d04f6005c1ea8f690ba20c1a00bc003050e) (ReplayFast.packedGroup 6 0xe5c2de880b0a161fa45488d9f1fce3e0c155850f0b060bf43728005000e008c19584ab03c615dc154801d01be0bc42af816701b60fdc0c042a9820a157a0f1c5bd15221b9432a82ed06fa146c0f183350ab20e0c06e80f300020bc4353804f06160aa436b43839522195437281e30fd2160c2de82ed069e094434785890e8e0b9439d86a7240a0c2a1a7c01d2112178c27582e4866b1bec32a85410dca16f41be8515042e0cd41ae833d8d4e0b9219ac1e30a3648143e887428657197c27882170cfd0c3e12a86d885930e8c03c41b78a1e06da05fc0bf06761bb20dbc4c50bf9023604681b685571aac000428d8a52182c20387e884df131419d85fc845b03749464171803207e409b408781fa08cc0188237008209bc10982ab0c1a08b4043817104ae0984242846d0b3e041e083860482e31d540c284eb02e205fa137c26f07a20f5c4ed869f1e9d09862f785d50b8213d42ed420d880206e41c0860883ff0de41c0861483d34854328417b8c7605ec32841ad87ce0e0431c418b8db21bb20b7c4490c0a10bc2404143884e180c1c08644816f44cc376409f86de01e200ec8b3013e22a40a188c3003a062a04fc143003a22c40ff88c2803b0c940a188c3003a22a40bc84b4803b027c00e8e1b117602dc093811b22ca137437488c082871a6c04fc1ad03d206b445988bd11860834454809f117605bc09b82dd0d15027e4548143116622f419e809f016d08363e98142838b3bcc03c4143835a22cc46188b1117a050c44d88a8828722cc4588143016e06b445988c3063e2cd41988701026d050e4588143035a22cc45e81c5118640f4194834f0419050e45881ad116622dc45e814311760714461867b063e35743d387ab1c3e1fbc32686c708a2098403c83830aa619ac33786e723d909860d688c31f020ca460f820d8e4622e20a1c143116507160d688c3117a22a46fb902d132212c43d388bb116e2f448218078835b42944548131116622f40e2847111620c7474c409184b249d200ec01d028622c200ec09102aa0a64194847509761354407832b07e222e42d688c30b8e0074341820d0da604e474a828d0b7e06b45198d6704b20f142ea420d85320ca423a84bb1182208c143409181220a6419488b702aa11d425d84d5118236541d641ad82aa0a6419484bb09aa203c20188b7027e0b241d688c081230cac0aa84bb09aa109434184ab01220c120a1c14305ba0b6409b80b70ca6371c0d68e3f0d36072c46088bd24ca22a20d6c14305ba04dc16c80b7057615cc3298dc71186083445e81ad083a1c8c454420d9186050c16e813705b202dc15d8573065215bc3298dc717da0834454830107e222e2106c30f0287083405b8deb1152098446181430c7a22f20a1c80d085a204482c814284c31a6c130420d85b20834130c1830349050e0a18ec1118108368c988a906620982105c47b00f1073e106820b039d0ca604988be8327064c0c886ad0d6620e20aec0e102c23a8a049c0e101261b6c070809302c23c5a049c0e102ba23a42b8815d11d2032c0ae88e90272038419a898512fe467c3d381cb0126259c25c8e9507f605d47ac893d12e205242e186770f3d058619980e082bb024c4b389850972253409880e10d3625fc5a387a71af6393449e815d08de0ca40b0446f81c21a2418d85ea82bb038434d815d02fa13341b6440d8d360382049c0e10d36101c4bf894d01c2024c474807908de12243d3840d127a121c4bc809f17660db2243c85901c21fe4243448992fe03846ae900f12f238fc4c2440d81c2024c4a688e91af63932115d03503c608aa0f4c1e911650e1623f924085ab109416a8d8886f7143433742a7892612942ef425f880601e20e5ce9b0127024c86e82510f160cdc09c887921ba072c1bd894d00f244cc09b85571716134c7a08f010946119c33380691d4a1212049ce9b0d360e1403c809312fe11bc80787b30eda2cd426140938d361e2c049838502ba01e4065825f12de3d642e187d91811097e12f80cb1eb1097e25985c309ca0fe2049c33502721a6c2698183012649d409d82a704be361a1e0c0c7026d0e161c2869b1e5626021c2c0791d363cac3c5898512e6410c3d587ef1bbe0fe20b1c5bd070901e603c8162875b165c10940e5863a0eb203cc5ed00f2250c4af848901ca103445a848912b2250c03c895f07822574259926512661a247be90b912a9122603c869b12bd103603c895f0d3625641e0895d091242e47f689550b861032244c9430782257403c895f0d3625642f68933233e1e9c6bd8e4d01cb237c3c580e4878301e476c895e869f3b2c7108d5a82c708cc4ad40799286058c03c8e1111be09b61908325098d058e4998943063e01e426383310b3904b616e80630e7901e64a18163126608cc03c812d02fe413c072412d928601e44ac816312663c141a788de80f3250c0b1893300f204b446f832104da0c94139426d8dd201e2096c16307fa24ca03cc163126609b44ac84e1025a237c03c894312ba12240bc412d80f2058c499826d12b20cac09640799286058c499826d12b20c8446f817700f109b64a1895d09ae09b41908ea111bd09b667f894282c709b40b184e084db09b40be430f85ba0fe2136c94303ff0c7c1988b3504da0c3a0b1c943063e1aa41b6919302c6237c4ab817707820cc459a88b503fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0548411017f091c0a940a9848e047a035c0230c260b12022c63b043a1592011c0450c2601ac05480c300461a3c002863b084607440f986510b120e042a1851920bd01ae0ca80450b2202a411087590fae030c011868f00a2001431d802b01ba03cc1e380bf0ca205ec1c081dd00d61bfc6ce906d0be902fe07985350b2207cc06280bf152102a602280230186042405481f3084603cc082831481530014054810d01e606b2086c065003902a6086842303a2007404e80a90c0610ec322851904b21ddc2e087790a820a22054c42303a2007404b813301520f9c236837904b209542e9857d21021d1c3a88205027a1bd414884488267007404e80970b120ad43a381170c7218bc3a8861504b2095409e85db0c5a140c2be8291040a0b84308410d81ba03cc31c83e71f4e10ea084c0c30046037c00e8109020a043421b80df14be06e2086c10d0039042606180df003a042405e80450046031629a81f30f460ab401881330bf613e413180c50c9a000431a82cb078504ce3d182ad00620e7c1c8828d080e00042bf85bd0d4e098c86b81f48213011429a8591032a07ec548821f0eb21f5c13580bf826e024c040c40707ba01e2022c023018600141098081008a08cc05f81530302042409941818186008c00280450426020411980bf02a618ec084811682a7054c31d86030c0a045c06e8a5e82a704cc06e810502a606e47d3843682a7194427a868e8267108c126824b023e17441e386510d1e17bc02781e8823f092c00e80a901be13d421d40bf800a01140408023018602fc03c8411003a092c13380a901be027431c82b5087502fe02280810186001405f863b021a045e00e80df049618e2086c0050213041410640bf8046001402281430102030c1c08651015206040ec846c8153007406f824b07cd011630c852f03e606cc00384230102084c022840b015204cc40e40a98dd22072022c08103e6092c124852f03660114003824d0f46063400080bf0db2198406a86b70152124c108828b0ace15241378fb90829020606180810a5e07cc0d980450d8a04f41324081800a084c08480230586030c27a8080821318ec10d86148047079c123842300460286082818481030de410d86508047079c28e80230846041428040238102030c011813d06250206123824f05fe079c29a81b30012001c39c82ad04a208cc2118031020a02042de87e90556045c6c940818846041409b8093080e043403c4023848e094404081e70a6a06cc0118009000e1ce4119842301ba00c4061800505660414049813708ae0424385811f076a028208fc2ad04a208cc2de87e90556364c1428117a0fe056a084c23302120df4086c557222a06e2084c775111a04f4317408180fe02041ca40c3823e113c061834701021b9421e80050c2e0074211809d03a207cc0f38485084e150c084832f04b209542ea857d0e3e1d1c3a88773040a0b7c08686dc8213030c372842303e612140f384270a86001430b851906220744227801d013a0d1c0408189087a0d0c01781bf00a61d1c3ae87730de20d540a985d504ae045c26086dd18fe0424230873709b5045e148811709b5054e3b987510312001430b83430afa08043d082df04fa1304086c2910e5e136c3ad84608187001430b844f005e123c25b81db0496161419780c30cb6093412385d5084e047c21181d103e615741888527210a0a94151829708c2136c0c384c08187054c13581d1000a185c242851903b6113c125832f00fe00bc00e809d0bc6091c213810d0e8e1dcc1a8837d05d6184c24281d1048e109c086874b0e26092c197805309d610741ed82b70185076e22780050426091c21381db090a054c0e8824d0496098419780532429076e10e855d03e6054e211811f820a1002086c24b20ca0cba002c005021a007408f815303b610f412582a98776178a0edc153023e076c18684eb089909ee00e82678496178c275830c83b7043400e80df03b6054c08f810d003a092c2f184eb05a5076e00282130436054c08f8c2d09d609ea0a9c11f000a054c122843d04ca047439b813d0d89054e119811f021a108c0e8801d000a084c1238249049a092c0ed815301be013c2e8868f21021d1c39d81e90b2a17bc32881f3072e15dc3798029210a0a8c4488559144e190a0f4c57903a2349c1ed841d0aea07a20a9c11f000a054c15e41db823e0014109844f043a15740a9c7c7023a054615982cc823f0f2c946810d81fa043208ec73503e61634337410d823e0014069c105024103262e8821d0b45001606980050192011c21f40c9846614cc08e87e9000a109406982ab01660aa4064832b1b26142c7d7847700021a9c72b810d027e11dc212830302a636d40ce40c98192047e1358734823b034c06482a9000a14cc1af8151002d034e11980d281ab1bb400040c984660324069c3c90b790326119801d05520014059853301a6178c1e482ed0fd203242c187c704ce1b92064c50b0cb2060c0bc915b008e0322069c2330552001405983350cb2034c8ad8047023e0d1406a8179089a484c08e40d38cb2060c21f81db01a6495219ac7c703fa002c09f42fd89d60492133c2f101be42241b484eb04cd0aa6119853307922a42002c533000a0f241b041e387be04da0c0c26b026d059e1bf82170d1d036e09e85b6800b08cc05985330792) (ReplayFast.packedGroup 6 0x181c002853507a21f32002c001000a00641d980fd04ae0964126842303ce074410982a10046185c1a38427090a0d0c28f81890af6020c029854320ca1d1c3a887730f42081430e82df0dba1cbc2dd846109b61d6c2cd92148047006400080fd0846079c12b80290f320ab401580230c4e0b32011c001003203f421181e700521e6412b8151004500ae07e808b079e4a32011c005000200641d980fd0846074412681e70426061401a8107004600640008005076603f421181e7049a084c01a80290f32095c01582fe8047000400c80fd0846079c0148799049a061412b8be1000a000400c83b301fa108c0f38213006a074401187711b3a162421c813d0562106201ac03f08d9008e083821300461844015c2b1027a03a2014c001049a006400283b301fa108c0f3825904260a8412b86df09f614e40d38037006a00a4015403f8c5e13d421440358c2a13d41bf4029810600a2015c019000200141d980fd0846069c01b853903ce1d1c2c48143209201e2014c2130af600dc3a88773040a0b7c17080230ffe1842011c4f50e1210e42dd80b4803300641298001003209340b886010046061407c8001003209343008023084606149468017005213ac067402981aa17a40f540238a52032200cc023048e0062011c1710002006404480050056108c0e881ed0046185c2ae85d50622109c01a852704960cbc84282a3103e136a011c02b084607b40e8801900020014119824b0166008c2d185db0b9e32dc2e08029009e17340dd805113a5008e0448023084607440f680b3042600fc21b90810e8e1cec8bb8089103e080a01fc42303a207b412580b3042614840148089103e00fc028816b210a108c0f686790492108c0f6928d10420f3c16687fd01123d3414f91d502b50146044881f052a188415c862500b20a8c28b854d00a1016631284af092a01463fe829b05f60a4a01fc0290c7210ec19184ed0a4e420415189d2805703f40004019808a0064000800504260d4c0f28579043200a416d80fd0c36108c0e8802b007e0de40ff85410bde0d5c3de87b504f2172201fc18504ee03f421181d10426086429081e503da105c1218263210a0a541518297054a002c288839d06ba00fc0878dcd02560b2c2df402b8846074401482130432148404282510486014483387470e76105c0cd82a3103e144200cc001000a15742b2867f0b62168c2cc8343005615f40c480450426147c02c80fd014e00740e881ed048601442a290670e8e1d443d0801904ee098c04182010de209f42dc82cb1fc2019403c4019808a00042ae841701fa021400c4059800a159402282130a3e1574000829d070217bc0e18685041e03f43f8404581660002011c55b0033207c06d400180fa008c00080450186016402e83d4800301ac02280c300b2008c03e83d501be007400080930b2207ec10f87590fae16141358247026e0064040865a80fb025c09b826b012e000403e858500b2011403580c3000a008c447801d0846045c06f8247049a149c21d848d07d60c8c2e781f9037a14a43fb865b0e8e0aac1df873b1122066c1f4829704ba07841f9409780fa008c12383de80fb0114061805900460bc402ec0df003a04143574059808a000406180050046223c125825104b2095437d864101e60074211809d03a2016410b81670c2a420429387470e761dcc37b8891033621ec1858295052e10b4352833d080901660e8809d012e223c2b285990d0a15f484087470ea21dcc37b820505be0b842dc806506a204f429185b71b9a1162022c045078e094402283c7000a18ec011857701861a3c0ea805d0ca20e0412c85d100b2420202ec0c3004615dc34781d500a2000402283c704960da4002863b0a4e197432f806b111e14a412c85d10a8a15f40e087470e761d440cd825501e60c4c44882a3052e190c2ac84f71b9a0b7c3508d871fda081403e833d0b7a11ac06a815507e20172022c0050c76008c2bb8527000201ac061888f017a011406e842303a202a403c83810ca214a488a868f062602fc84285d1049a03263e680170d9902fe294865d0cbe0a5415282a3052e002c321855909ee37343128325017e098c2bf854709b102fe0c38a908153011406e842306fa15d402280dd0846074406180050c76008c2bb85270ca202a43b887791b3a1f042c4868f04a6118c2e840a98002030c0028023111e01ac31d8577008a037421186510152190c29880bd0eee0ed487d87e905da160c1a740a983a2149c054819b0e821de43bb83b50b7a1a446ec40a9854a0c4a02cc74d0f4a075a022c01d0186008c2bb826b026e077c18940018046030c00080d3048a007406f824b0579000605480050046084c022806b0186223c02c800106fa02fc06e80f3057a013c2bb82450426091c126868f019207543a29080817f15dc1228213084607440f6824d04961a3c06482bd00a207a44509080800301ac02c80010152008c1228005018a00741208c75049209341258e89092e178c232817502fd016610980050046011428f80c3111e02fc07982bd0aee09141098247049a1a3c06481d5210a0a5402c40bf804609ec12240a9800a008c1098045048a030c364838100f202a405f841104f502fe00280230d92030c10980450702091403580be818b041422640a980461b240618005042601141c08079048a)) (q (ReplayFast.packedGroup 6 0xc0b240eb80060662074c00305c5011600180448147000c05140e580060f4a071c637027d037e00186d481b7000c3fb40d780061e2206ac0030be5034e00184ee801f07c40074073800601ca065c0030f61032605f86e2818b000c2de40c3800616d2060c0030a0d02fe00185a480eb0df403a40b586fa1072059c37d06cd01e61f7807881630e5c03c40a9873201e2053c35900f102862038078813b0fec03c4099872601e204bc38d00f102562b38078812715b403c408d872201e2045c3a100f102261b98078810f0dc403c408588fe01e2041c473055d01be001806e80a3014419c40818006073203ec3751f7101b6094802280d7117c88340598aea01e2029c07908220072022c1971836002a020c6891efa42e44b840378006143c27785fc80633e0c3258037006201247b08d9a80633e0c024853b2072110c01b8d8b031a000c15880310bfa159c17740319b1600dc29d818d006100de7c180371b1500fe1608b09058d00de23b8f068063159c2874003846600c4001804f002e0afa001c003006200da001c031000600fc00b4003800600fe6e18000800702cc0018031007e1c0c20d403f8dd200c405982e4806300c40208423007e091c1268003046210742a881910b0a14246e34031806201060818000807f013c123803f04d6040c0f1403f806608f407140338112051c0004003800603f401f4003807e09ac0208033006e202c1fd8e5b007e024c135813700660fec03c85570006011432a4033800600cc022c03b000100ce0208003000e00fc13583fb0066024c09b80790aae091c081804480670cec01984f90cb601642fe4045820a40d201fc00308460104118841f00da0002018c42303ee0002001c041000600c401f8231083d00fe03c809304d604dc2ab80a11016396c05980ed0ca900de027824480630fec0018041251a00c41fb81fc8063010401b850b251a0dbc00184d1006600c429a83f705da1fa46c991e901b2035c046817f0d4e175a01bc041251a108c00180370489000e02084d100660644126824904961714029849f094a00fc0018815008a17f4035807d07f60fdc075407d806620542fe806b0d1a0482035c2b30f25011602984a50082127c1248003075e0ec401f84a704960934123822f21f62a442898533008901762ab8136808b00cc26888150002040c211805d03a200040c885c5008a1b843838b090d7610dc18a85cd164a421202ec6e908d1014e1258249048e09340c8804109a200cc1f6845b08be0ddc02990fb152214a402e869f0cd1017603e84aa80a7010415f824b049a013c069804104624312020c4d1006601441d483ef07e20fd402e824d048e092412591a507da117c1ba804107361714035808100a631d2040c0510b5e143c2b1807d82ae0852035c05101d616bc287806b0ac501061fa842307e20ea42688033000e0cec61186d9008201ac2ef86b703f21fcc071406b80a213f40f0860f0c5205fc35380fa8083001c19d842300a20ed4019804103e603dc02484fd03c2183c314817f0d4e0cb202ec04f002d0166019805880a7014c08e4059867619842ef40539b1219643e34051831a064400b404580da02c40bc403f89ce0a9a019c4bf098a124c0198095007e013c07a824501a6186c022404f800201060818228807f00cc04a84bf098a124c35580011b860b943098103008900ce2628033251a12fc2498423007e1aac35886130836010404c82e4807f1314019928d097e124c01f80f50c360914022c41b0083092c12690c4807f00cc211803783e20002019c0fd0189009e138801c801b42ac0068318804708cc00cc0230066007400c927311d500660138973130a00644c485c7129e00dc09b82dd24f500de019803584d60072019c02712e626144a7801913122e1447585c70046384449f831f066241fc12c8c5e803300644758023171500660138973003200744a7869b13023d741f2831d0b863fb449f4019929e1a6c4c0803311d600d449f8d5b00321eba01ac0e5129d00ce0119272804f009c00e80330d3626044a783fb0f1617a403c88eb20861ecc3b68fed141e24fa019c027003a008c1ff8028804f009c4c48023177a23ac4a7826d0e61009e013869b130100ae1fb8078804f253c0158033039623ac2f48027129e00ac1d280788067135c0118028805700ac4c484d701ba253c39190b911d6039449f402b89ae253c06e86c30dda00ac345872311d500ae16e8f95026d00a637680fa804f0c6c18e8f99127d008e0118029005623ac0bc80270d362622013c94f01ba0a644c2801910c6217c190803523423b8c0a5814d24f61cf419f85c7009e00cc06080270e2100d64a78321003237b2015c0290046253c74a8155017a0064827869512e6262411f8b89130900a6011835b02f9008e4a7893f004605f40c1802913120c7c198802b04e609d4376402b81fe0002014c02302fa060c09c81cb07f625cc26a898108e238ec065840708fe128c7ac896908ce170c809836b22d5008e34d894f127e262438d823f130a008c475817906020ffc4b94023863e05dc30f801c80330b7416c8137223e0db2006c00d042206a2002cebf158d00061198019000203f401180410846079c002804507361f2c07082d1066e098a011c045000a006400083b301fa108c0f381d1010e1a8a002c0010032) (ReplayFast.packedGroup 6 0x214028869d000a007409f80030042006c00f803f011a429c10389ca803f000c02880210036007c08882071b05007e05f84c5003e0f641d58499093e0144002800b08ce021c284401f827e008400d8051000a000c0538537012e007c08b89ca803f000c312801b04fe002c0ce8207098a02fc00f82e706d900860798021015a014429c8005003a18940058499077a0eac26c80870cc2119c164803b00ae07c403840f380a2131405f800301ee037606390d0815b131405f849f05aa0f62010c0510d3a001400e813f000602ac057803f011a429c2158021139500fe05780ab0016128c24e8113007e1b42002c051098a02fc0058005094e044c6c1815905f60bd400d80f721a2055c0e38430800b0014028813f017e000c00580dd09421a0c340867d01e6360c088810701ea02b411980b5230a1422083c0dd0d0601446c180090a6e192c05940dd80a2037432580510a6e000c05980090092050c6c140dd80a204fc26280bf0006192406e849f13960f6405680af022e0c5c7c4813a81bb1a6409f8c23016a0382046c4d51f121242002c051027e0012039c0b50029017619380fa800b02fc00186650cc6192c32480cb1b06004400480b301ea02b406e83270009014626280bf0006002c075807305f20a4c004836d00a2021402e838501be08dc1a44051801603ac0398293022202fc061849b1396000c0288467011a025c04380df020e08dc29e4051898a02fc17c8e57001603ac0398293022200244e586cf0bca04fc001805d00a202cc06f80ad0c3602d202ec36d00120044039805d0a5e089202ec00300ba068c29d813701be02b403a8067090a05462ab812a80bb0db400181450466031c02e8018827f02fc09f814b8dd217920a2c697090104fe00580e3027d050e103801a827f097c09f85370166002437480cb1b0504fe05f813f0dd203d4022910a827f000c00d80bf0dd2089c07a411b844e08dc00b41019836008a07cc5e9217503b67048022819f00d41fe8022816f081c01a40a58496091204cc067080100ce24984a50bf900360068034801f000404c80f9045a00cc00783d1019d026607c84eb064d02261e4802c80ef200c03b40838e4e00d2034c3250069018635982ff0069010616c83e0807f169c0444035807e008c04c893b006a08cc00c90430f52381403480410c5644ec0634041813200d449d823320861eac3f78725007e008c0768151008224e403484b30f521584238806108ba020c2a980b70cd5020e1c58e75069610d408a8341058e00043b7816e80c3026401a893b0466410c3d587ef007e05440348471107219bc3368cc70aa615a43768ec30a0a052a020c4790576194c2a98082807f01a401a8839007e11e421f8f690c9619bc6638047005a15a4083403f820201a404c8931000624ec01a90430f52158449c806105b224740cf864d008200fc0528935008e02bc06f410180d204c40804061813224ec01a90430f561c942388e7f028a018409e4069813224ec4988035026e04ac03490430aae1eac3f7872508a60a0a076c91d12620264814893a806b0264498893b1ab61ecc3b684c3006a03b449b811b11b6026449d8d5b0f661c746f98061027e0a02076c23300f2050c076814c8287026449d811b013a24c423888db0262137c3d58725232e0f0208dc099023624dc5de83270139046e04c8e3b094604e426a808508ce08cc00c80991c7612a408d893b1ab61e9c3c7836b1e220f8c49a80bd20fe0c9c00e411b8b86171c7b1894082032cd446d40ff966a39e204cc101025624c434d894108fa05442678839028624d407f802b126e2e1479688db004604e437480e3183624e448e812702362834558809908cd03fe0a18935025617b40a98137008a008c07f80c682a724c434d8941020204ac0a185ed008624d40a8812d05ba155c46d81530fbe17e42c8859701222ef401184eb0d69054e39487852505050e080812b12621a6c4a0825f07e224dc5c285c711b61f641fc411f818e0282080c69b128204ac09e81010046047c0a18938823f04f4080802302561a6c4a08053023e047449a8f39126d04060808e0882a3018409e8063026e018409f414d818a084a0a5d129126d051e6bd90c68287047408f8937077224d209fc001018d04f60008014826714dc05940898112119a095c233003103860018014812303647804019881a0ca400c832702c204e40b9809101c101060cf8447010a016433740198652038400c8041137604ac4e385e911d2053c206897f02ba2724259889522521294343847102622d1c3d387ab1af61fbc392815f218e02f489983ed00fa269c22d836b013e3ae48c5836d0aa60dea095c8e9029e10344bf815d00322724259844a808310344bf815d0032272425980e111d21a2485c8f7d138d0066206897f11d2057400c836301c20574206897f11d2006419484b30081037606e928a80eb037403a404381ba010a094c0dd0bfd02d606e80b480e30374038412181ba106a050c0dd0a490076050801c813b027400e40ad815a007200ac0150039047e205801c823b0ffc00e40f181e20072082c105003903e607c801c81fb03f400e410182020072081c10300390336066801c822f0bcc0e7410f80c208aa086c21b2495042614a823a820f02fc0db40ff876a058a07ac4c50b9503ce31181b081db))) (q (q (ReplayFast.packedGroup 6 0x200a01bc6611ca200da027c0050036013409b8237025602bc01a803d00ce028402783f1064e1002027c0a1026e019c175806f09d6013c3308b0d006d013e050804e806b006c003401f803e00d2039c5ed088101be2f680b4808717b4021406b8bda048202ec5ed0299016e2f680c480af42e401a40558bda15aa024cbe30069011e06b8034807f17b42c3403ba09e00d201cce95006900be06a803480531a0c01a401d860a00d200cc28f0069004e2f686ec800b08cc002801b0052006400985b3007a092c12280c70a5e06ac09b80670aae00742424013800a096400d80070026097c0248005005216cc2c0830e8027006c063801b0032001401485b3026e029429785390612155c0428668800b006c00380290b6600f40178245000a004c00c803904be13ac063813700ce093401d852b0d4500ee29e81ef05d500e601f8004802700bc06840058466004c00c801b005216cc0178245000e160401c853d000a0924126818b1065001632b8004807314ac061803a8027006c01485b3005e001c27f803d097a3e84009852b0072178a009c01b005216cc00c802f048a0934009402f805e00a429c8141003600a40d181370a5e006401f825f09d6015a01fc01b000e00a42d98483007a3c047c4402f8052006c00385b304460ed4304844d04260e3c017810c8053006c003803f00aa011c00d8007007a08cc063813700b6095412882590052064c07d818b0b02141411c8ab7034a025405085a100ce074c55a402984660154023802880b708cc023803d00aa006c063805b016a04dc00c8055007a017404585e280bb015400d8007076a0c54304844d037201fc2aa877a80b704dc00c8079075201f42ab84410371015e2ab830880ab011c1b240498dda00fe01f8004808f013401e8409003204dc12f80670092133c31884eb09d239e44ee89ab0272011a027c1370aae2b02026c01b018d012612f803d0036047a023cebd0881006e027804707a2006c01e8049064e0492024c04707a2006c172804707a2006c17e40478036091400780b88037006c00180472132064401e816d04660f241e6858501d2012420980348093000c11980e90182091c124824d049600f40b681d105be1fd4047825b069205ac08c8d8700de40c2023c247049a092c01e823300360f4406080a301d2144c0248123008d01260b681d1061a0ba416985ab060e026c1a49084808f08cc01e801b0b0a036c07483bf079a092412580fb008e45447a440479f12133c7a68cbd05820db200dc2330032000c00d403f8c9a037a01ec103027900ee1268249031603ea01cc25b021200e41b6803700b616a201bc6bd04b5007602a8074800f0f0400e8007016202a417b402d928a251c7968950803f38241fe8e78802706e401682128023384401a4009a06a043c76b4007800e04140038037064d001e003801d001200ec024824501fa0f2c8374009840e007c1198019001201242158011006e0074123824b049a00540638129016a04dc03a83bd1f0a134403e801308ca013200fc01f007700f400a80c7013204da00fc047003a00fc1b6805d00ae00ec00f405d8e0a2fea003c0070029015e01f836d00ae14b47908661234602ca01fc03f058d015e14a81451b060ae2003c05d000e012401b801d00e604a2023c057003a011c024806b00e70f2c104824480d700dc02e81290029017600e80d080af011c0248037003a005402883cb077a09140c880c7048e092c1268233026e006405a855709a209a48d2807d00d6042c03a804d206901461198128809314cc0444037806e04aa01fc653026500ee2ab83c0806f005400e8037018e17b409b855700ce00ec01f84850a5a11042a583de807f04dc2ab8add037100ee1dd8add086500de00e83c907960914063813700ce092c05082a8806334144a8402d8bde173200ec633003a067c09b802d002a0c9c0319051080100b600e8f83033e379437580190d3600c4011813707c2009c01683b900670b744a2402d826e14ec024802d05ba33ba013c2dd12a10076013825f004e14ec024801d033e0ab416a80b31bca01dc09b801500ce103a013c015064e088c0cf8237055a009c024853b070a0b544018070804f04dc024853b004e018415982b1234602cc05886be804f09542f14021870e11141c5401f8c360062005c00b0101007610584750165006e1438022802f000c08d40058006005c11180050036192c0934005800a0ae41b6401b802e00141b686b90006088a00bc4c50006002c00b801b004203ac0618681003a068c00f80270466002c01b80b50b260722013c0bf0295007626280bf002e0084019801c8043006c00b84c5017e000c010910b1b360f64072861b07521ba40394021804e005c29c80210036000c0d080b3003e001426280bf00761ba437380b507520f64055800b0b4e27e201dc00b01921a040774027803e11f4331805c804311e400b80030c9618cc61e401f8006009a00dc085017e002c00d80eb018600cc34086fd098a02fc00b801d81ee000c0da8d9b046e31b200dc01b002e131405f80030016007428482cf01b900763308017010e0074024803b0591007600b800301b9006e00b84c5017e002c06485e5054e1a0407b80ef21a10016028801b0196360c08880c90d02001405f800b003a17740438cb4803b0014042401b800a) (ReplayFast.packedGroup 5 0x4c400e85d9000e25245868a37006218ac08a802b023a1a4c3608b2e80333824001c025004e237441e894b096211c48098df70f4e01a46bd80330032008c0178003029202f48934019804a11c4809806f2115000e0348003005200bc02380b7092e129c00c807d01a617f42c7850880671b0c04d806b01c2028a013c025004e252c23890130f4e006c5de8099128d009e5de80110cf6251c01283a709963db483f8149017a02343c88421129202240764025809a00260558008801f01bc02d807b001e31c2002c69b0056001200fc69b1295005e34d89508013005405680170d36002401a801f004604dc16e8025216e01da012c0270049002600f80230012154c012801708fa19bc15d862b012e26f40134025802e01041b6401f802e00242a9847d0dd219c2005cfa3010e1934324863f0015002600b801f00460024055869b006600f401b805500de01c405380a500ce020c01d836d0d960092019c7e10eda06bc00480278156020a00fc009003e005a004c0170066002409b869b008a00d2004c033002e1a6c013803500fe008c00b8e0903a200240f7846c8067005c02c8137013e0b5c019836d00fe040204fc059026e0c7c33d8fd480b30c7c33d8017015e0cfc3b18e1f0d8e11543b38725002e39fc02c809f1fed02be16c836d1836008c03f8e41166a0092022c07f008a008a04fc4eb188d005e19380ad026e02c4028806b013e02bc00b85e9095a02f407c83ec802f0144035809f09a202bc05582dd0b16389c0978131063623b418f8085016e005c23340b1977a01aa057c0ad026e0c9c16e806b015e2ef447340af80d602b409b8131025a42cc02b8982815b031c055c003003a008a054c591009d00b64d5812a800b04ac002802c80630014018812a80670014019407380e604aa028c00500a1010e0958005008501ae095800500d50176002805d025501b6036812a814f001442240a5800a210a051c0050a7d016e002805b0255015600280550255026e377812a8133307c0954097800a13ca047c4c9025502364d2812a8117377c0954089877204aa040cf1b025501fe4dc812a80f3428c095403f807e04aa03bcff1025501d66e2812a80e3171c095406f8b2e04aa033c00512c101862f8812a809f17d4095404d800a251201ec5f7025500de2fc812a806b00144b54025800a238200ec0050256016c143401b8cf619d406740178942128c00e4013804a3cf2004c2dd00c60c42002c03d009e097c19380fb009e0214002801b007a097c193804d026e08dc113801702560f3c05780350026426401b806700120b240c7824f2142119403082350269019e4c980711426)) (q (ReplayFast.packedGroup 4 0x601286c30002026c4a3800508b60dac78887911c0a001c01284bf06d63c443c88561107a1ba40718949001616442f286f90c563f8c1b6400b804a0dac788878f0faa018402f85530015001e012802300da01bc25c8646800b000c275847d0006001c0788e7902d22cd465a8005026d001e001800d000e03fc0828002800f009400184e30002251c361809b099e04dc00284a10ce612a401f80990efa1c543ea808b00a601e4031804f000e039c1db8d56801b009423e8001128e000c9148137000a19cc25480990efa022c0298f011cf100160128001128e001402980751da2022a002c0250006138c00089470d86026c73c80430036001404c80230faa02a42ef40018006003c27584e3023a00ac73c80d9000200341f6400186ea00940018e7900ca2cd409b80a1005a000400380731616153c1a68948801f009423e85e70bc220f400184eb023a00ac007894900321dfc2b0804a8033019400c400f804a038c011800f0176001c26c864f161900660128949069a38e4010400d894e0242001c0031c120094006867b0006009c46e86c3004601bc02e802906da001c7258025001a008c037805d000e009c46e80031292023c063894700560474032834d01422afa006c003004e237441e86c30032008c33a800d06da00a601284b900de) (q (ReplayFast.packedGroup 3 0x254400f8025000e00044a884d702fa0c9c0078f590b8645b4006400f804a02f40668013128d002e0008016800f00044a8869b004a002c011894b1ab21e9c3d487ad0f1e38143ed817d000225443c58025010a12e40008951128e001c1d380491e3a19ba006c78b128d002e00089510db6000471a8950800f00940008951107a154c04a8093010214142e18f62800b00944a5800112a21e443c78e050f4e35744a48e3f00ee008a001c051038a01aa000c02500060004193894b02fa11c480987a70f561e3c70f87ef000e2cd409b80390cf602644a38e3b094e02747ba8004800f009405e80cd011a251a002c1510711) (ReplayFast.packedGroup 2 0x24012800b000e00044a8833300062374008927502721e2c0b980050b8646744a340038002254419980031d46008a001c00b000225440018057128e00740064003804a002c037894b0002254402e814f001a251c2f491290942129400a8d590006051c3d3400d87b601ac00a40078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29387 : (runProg 6 (evenMask 217) (s29387,get4 s29387 0) p29387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h30 h64 h76 h78 h87 h88 h91 h92 h96 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u27 := (R u91 Z1360 91)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29387 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1065 u23 23),(R Z6170 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u104 Z2085 104),(R Z7296 u16 16),(R u104 Z2085 104),(R u104 Z2085 104)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u1 Z200 1),Z4308,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1276 u27 27),(R Z6586 u30 30),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u45 Z2299 45),Z7408,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u104 Z397 104),(R (R Z5084 u14 14) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1514,(R Z6852 u30 30),Z1514,Z1514⟩,⟨(R u113 Z2511 113),(R Z7693 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R Z5185 u14 14) u78 78),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1853,Z7032,Z1853,Z1853⟩,(R u113 Z2712 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4020,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z6256 u16 16) u92 92),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7319 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2916⟩,⟨⟨(R Z269 u14 14),Z4648,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1317,Z6724,Z1317,Z1317⟩,⟨(R u109 Z2323 109),(R Z7451 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3188⟩,⟨⟨Z505,(R (R Z5118 u14 14) u78 78),Z505,Z505⟩,⟨Z1582,(R Z6907 u92 92),Z1582,Z1582⟩,⟨(R u49 Z2529 49),(R Z7744 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩,⟨⟨Z921,(R Z5363 u96 96),Z921,Z921⟩,⟨(R u104 Z1882 104),(R (R Z7128 u30 30) u92 92),(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z2757,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4156 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R Z6314 u30 30),Z1138,Z1138⟩,⟨Z2205,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2205,Z2205⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z323 u23 23),(R (R Z4766 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1355 u92 92),(R Z6774 u16 16),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2360 109),(R Z7492 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3210⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5147 u14 14) u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z6935,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7779 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨(R Z960 u27 27),Z5730,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u104 Z1973 104),(R Z7184 u16 16),(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2786,Z3799⟩⟩,⟨⟨⟨Z141,(R (R Z4182 u14 14) u78 78),Z141,Z141⟩,⟨(R u87 Z1194 87),Z6434,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2234 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5065 u14 14) u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1477,Z6803,Z1477,Z1477⟩,⟨(R u104 Z2475 104),Z7586,(R u104 Z2475 104),(R u104 Z2475 104)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z747 u16 16),(R (R Z5165 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,Z6990,Z1778,Z1778⟩,(R Z2653 u60 60),Z3613⟩,⟨⟨Z1004,(R Z6038 u16 16),Z1004,Z1004⟩,⟨(R Z2020 u40 40),(R Z7247 u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u87 Z2829 87),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1071 87),(R Z6200 u30 30),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u104 Z2089 104),(R Z7302 u16 16),(R u104 Z2089 104),(R u104 Z2089 104)⟩,Z2877⟩,⟨⟨(R u65 Z226 65),Z4524,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 Z1284 91),(R (R Z6598 u30 30) u64 64),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u45 Z2310 45),Z7421,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z5091 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1550,(R Z6862 u64 64),Z1550,Z1550⟩,⟨(R u113 Z2516 113),(R Z7698 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5192 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1862 u40 40),(R Z7053 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u113 Z2719 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1125 88),(R Z6266 u16 16),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2942 u123 123)⟩,⟨⟨Z277,(R (R Z4751 u14 14) u78 78),Z277,Z277⟩,⟨Z1327,(R Z6739 u30 30),Z1327,Z1327⟩,⟨(R u109 Z2327 109),(R Z7456 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3197⟩,⟨⟨(R Z509 u76 76),(R (R Z5122 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u91 Z1611 91),(R Z6916 u64 64),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2549 113),(R Z7759 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3437⟩,⟨⟨Z926,(R Z5381 u96 96),Z926,Z926⟩,⟨(R u109 Z1918 109),(R Z7141 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2769,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4164 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z6342,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u43 Z2214 43),(R (R Z7358 u16 16) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u87 Z332 87),(R Z4859 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1397 91),Z6779,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7527 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z618,(R (R (R Z5151 u14 14) u78 78) u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6944,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7789 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3501⟩,⟨⟨(R u91 Z971 91),(R Z5784 u96 96),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1981 104),Z7191,(R u104 Z1981 104),(R u104 Z1981 104)⟩,(R Z2809 u23 23),Z3813⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4188 u14 14) u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z6446 u64 64),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u43 Z2243 43),(R Z7390 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨Z380,(R (R Z5069 u14 14) u78 78),Z380,Z380⟩,⟨Z1497,(R Z6817 u64 64),Z1497,Z1497⟩,⟨(R u104 Z2479 104),(R Z7593 u92 92),(R u104 Z2479 104),(R u104 Z2479 104)⟩,(R u124 Z3302 124)⟩,⟨⟨Z755,(R (R Z5170 u14 14) u78 78),Z755,Z755⟩,⟨Z1782,(R Z6997 u92 92),Z1782,Z1782⟩,(R u124 Z2663 124),Z3617⟩,⟨⟨Z1018,Z6052,Z1018,Z1018⟩,⟨(R u104 Z2032 104),(R Z7255 u92 92),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u87 Z2833 87),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3979 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1083 87),(R Z6236 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u104 Z2093 104),(R (R Z7306 u16 16) u64 64),(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R u88 Z2881 88)⟩,⟨⟨(R u65 Z239 65),(R Z4556 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 Z1296 91),Z6648,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 Z2314 109),Z7439,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩,⟨⟨(R u65 Z446 65),(R (R Z5095 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6880 u64 64),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2521 113),Z7728,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5207,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1869 104),(R Z7066 u16 16),(R u104 Z1869 104),(R u104 Z1869 104)⟩,Z2734,Z3682⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4128 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z6288 u16 16),Z1129,Z1129⟩,⟨Z2176,(R Z7330 u16 16),Z2176,Z2176⟩,Z2956⟩,⟨⟨(R Z294 u78 78),(R (R Z4757 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R Z6763 u64 64),Z1341,Z1341⟩,⟨(R u45 Z2331 45),(R (R Z7460 u30 30) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3201⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z6922 u16 16) u92 92),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2553 113),(R (R Z7768 u64 64) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3463⟩,⟨⟨Z931,(R Z5611 u96 96),Z931,Z931⟩,⟨(R u109 Z1931 109),(R Z7173 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2778,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4170 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z6368 u30 30),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2222 43),(R (R Z7363 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u87 Z340 87),Z4881,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z6786,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7535 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5156 u14 14) u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z6960,Z1754,Z1754⟩,⟨(R Z2626 u123 123),(R (R Z7795 u30 30) u64 64),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3519⟩,⟨⟨Z989,Z5865,Z989,Z989⟩,⟨(R u104 Z1985 104),Z7200,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R u87 Z2817 87),Z3823⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4224,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u88 Z1239 88),Z6526,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7394 u16 16) u64 64),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u104 Z388 104),(R (R Z5075 u14 14) u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1501,(R Z6840 u92 92),Z1501,Z1501⟩,⟨(R u49 Z2495 49),(R Z7598 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3319⟩,⟨⟨Z774,(R (R Z5174 u14 14) u78 78),Z774,Z774⟩,⟨(R u107 Z1818 107),(R Z7001 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2671 124),Z3632⟩,⟨⟨(R u88 Z1027 88),Z6074,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u104 Z2077 104),(R Z7260 u30 30),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R (R Z2861 u40 40) u64 64),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4000,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,(R Z6244 u16 16),Z1102,Z1102⟩,⟨(R u104 Z2098 104),(R (R Z7311 u16 16) u30 30),(R u104 Z2098 104),(R u104 Z2098 104)⟩,(R u104 (R u88 Z2885 88) 104)⟩,⟨⟨Z251,(R Z4576 u96 96),Z251,Z251⟩,⟨Z1310,(R Z6698 u64 64),Z1310,Z1310⟩,⟨(R u109 Z2319 109),(R Z7443 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z469,(R (R Z5100 u14 14) u78 78),Z469,Z469⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6892 u30 30),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2525 49),(R (R Z7736 u30 30) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩,⟨⟨Z906,Z5241,Z906,Z906⟩,⟨(R u104 Z1876 104),(R Z7086 u30 30),(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z2749,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4146 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1134 88),Z6306,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2201,(R Z7348 u16 16),Z2201,Z2201⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z298 u78 78),(R (R Z4761 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1351,(R Z6768 u16 16),Z1351,Z1351⟩,⟨(R u45 Z2337 45),Z7484,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3206⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5142 u14 14) u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z6928 u16 16),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2557 113),(R Z7774 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨Z936,Z5642,Z936,Z936⟩,⟨(R Z1964 u40 40),(R (R Z7178 u16 16) u92 92),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2782,Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4174 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z6416 u30 30),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u107 Z2227 107),(R (R Z7368 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2991⟩,⟨⟨(R u87 Z346 87),(R (R Z5060 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u12 Z1425 12),(R Z6796 u92 92),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7558,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u109 Z664 109),(R (R Z5160 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1770,(R Z6970 u64 64),Z1770,Z1770⟩,(R Z2649 u60 60),Z3528⟩,⟨⟨Z997,(R Z5996 u30 30),Z997,Z997⟩,⟨Z1994,(R Z7238 u92 92),Z1994,Z1994⟩,(R u87 Z2822 87),Z3828⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4248,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R u88 Z1253 88) u96 96),(R Z6554 u92 92),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7400,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u88 Z393 88),(R (R Z5080 u14 14) u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1507,(R (R Z6847 u64 64) u92 92),Z1507,Z1507⟩,⟨(R u113 Z2507 113),(R Z7603 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3327⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R Z5179 u14 14) u78 78),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R u107 Z1830 107),(R Z7006 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2682 49),Z3639⟩,⟨⟨(R Z1039 u92 92),(R Z6108 u16 16),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u104 Z2081 104),Z7288,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1067,(R Z6172 u16 16),Z1067,Z1067⟩,⟨(R u104 Z2086 104),(R (R Z7297 u16 16) u92 92),(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u104 Z2874 104)⟩,⟨⟨(R u1 Z206 1),Z4368,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1278 u27 27),(R Z6590 u30 30),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2300 45),Z7412,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5086 u14 14) u78 78),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1515,(R Z6853 u30 30),Z1515,Z1515⟩,⟨(R u113 Z2512 113),(R Z7695 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3353⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R Z5186 u14 14) u78 78),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R Z1858 u40 40),(R Z7033 u64 64),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u113 Z2713 113),Z3656⟩⟩,⟨⟨⟨Z35,Z4032,Z35,Z35⟩,⟨(R u88 Z1122 88),(R (R Z6258 u16 16) u30 30),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7321 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨Z270,Z4692,Z270,Z270⟩,⟨Z1321,Z6727,Z1321,Z1321⟩,⟨(R u109 Z2324 109),(R (R Z7452 u64 64) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3189⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5119 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1588,(R Z6908 u30 30),Z1588,Z1588⟩,⟨(R u49 Z2530 49),(R (R Z7747 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩,⟨⟨Z922,Z5372,Z922,Z922⟩,⟨Z1887,(R Z7133 u92 92),Z1887,Z1887⟩,Z2759,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4157 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R Z6316 u30 30),Z1140,Z1140⟩,⟨Z2206,(R (R Z7354 u16 16) u92 92),Z2206,Z2206⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z326 u23 23),(R (R Z4767 u14 14) u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1356 u92 92),(R Z6775 u16 16),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2361 109),(R Z7513 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3211⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R (R Z5148 u14 14) u78 78) u96 96),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6936 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7781 u30 30) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z5743,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1975,(R Z7186 u16 16),Z1975,Z1975⟩,Z2787,Z3800⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4183 u14 14) u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1200 87),Z6436,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2237 107),(R Z7379 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z5066 u14 14) u78 78),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1489 u30 30),(R Z6805 u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u104 Z2476 104),(R (R Z7588 u30 30) u92 92),(R u104 Z2476 104),(R u104 Z2476 104)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z748 u16 16),(R (R Z5166 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,(R (R Z6992 u30 30) u92 92),Z1779,Z1779⟩,(R Z2654 u60 60),Z3614⟩,⟨⟨Z1005,(R Z6040 u16 16),Z1005,Z1005⟩,⟨(R Z2021 u40 40),(R (R Z7248 u30 30) u92 92),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2830,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z6218,Z1076,Z1076⟩,⟨(R u104 Z2090 104),(R Z7303 u16 16),(R u104 Z2090 104),(R u104 Z2090 104)⟩,(R u104 Z2878 104)⟩,⟨⟨(R u65 Z227 65),Z4536,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R (R Z6600 u30 30) u64 64),Z1287,Z1287⟩,⟨(R u45 Z2311 45),(R Z7434 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5092 u14 14) u78 78) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1552,(R Z6868 u64 64),Z1552,Z1552⟩,⟨(R u113 Z2517 113),(R Z7700 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5195,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1863 u40 40),(R Z7054 u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u113 Z2725 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4122 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,(R Z6274 u16 16),Z1126,Z1126⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨Z283,(R (R Z4752 u14 14) u78 78),Z283,Z283⟩,⟨Z1338,(R Z6748 u16 16),Z1338,Z1338⟩,⟨(R u109 Z2328 109),(R Z7457 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3198⟩,⟨⟨(R Z510 u78 78),(R (R Z5123 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1612 87),(R Z6917 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2550 113),(R Z7763 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3439⟩,⟨⟨Z928,Z5384,Z928,Z928⟩,⟨(R u109 Z1924 109),(R Z7142 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2774,Z3760⟩⟩,⟨⟨⟨Z87,(R (R Z4166 u14 14) u78 78),Z87,Z87⟩,⟨(R u88 (R u87 Z1177 87) 88),Z6344,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u43 Z2216 43),(R (R Z7360 u16 16) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u87 Z334 87),(R Z4867 u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1398 91),Z6782,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7531 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5152 u14 14) u78 78) u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1731,(R Z6945 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R (R Z7790 u30 30) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z5827,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u104 Z1982 104),(R Z7192 u92 92),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R Z2810 u23 23),Z3816⟩⟩,⟨⟨⟨Z164,Z4196,Z164,Z164⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z6494 u92 92),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u43 Z2244 43),(R (R Z7391 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨(R u88 Z382 88),(R (R Z5071 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1498,(R Z6830 u30 30),Z1498,Z1498⟩,⟨(R u104 Z2481 104),(R Z7595 u92 92),(R u104 Z2481 104),(R u104 Z2481 104)⟩,(R u124 Z3307 124)⟩,⟨⟨Z758,(R (R Z5171 u14 14) u78 78),Z758,Z758⟩,⟨Z1784,(R Z6998 u92 92),Z1784,Z1784⟩,(R u124 Z2665 124),Z3618⟩,⟨⟨(R u88 Z1021 88),Z6058,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2041,(R (R Z7256 u64 64) u92 92),Z2041,Z2041⟩,Z2834,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3980 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R Z6238 u16 16),Z1093,Z1093⟩,⟨(R u104 Z2095 104),(R Z7307 u16 16),(R u104 Z2095 104),(R u104 Z2095 104)⟩,(R u104 (R u88 Z2882 88) 104)⟩,⟨⟨Z244,(R Z4560 u96 96),Z244,Z244⟩,⟨Z1305,(R Z6650 u64 64),Z1305,Z1305⟩,⟨(R u109 Z2315 109),Z7440,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z5096 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z6882 u64 64),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨Z2522,(R Z7732 u64 64),Z2522,Z2522⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5211,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u104 Z1870 104),Z7071,(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2746,Z3683⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4132 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,(R (R Z6292 u16 16) u64 64),Z1131,Z1131⟩,⟨Z2177,(R (R Z7331 u16 16) u64 64),Z2177,Z2177⟩,Z2964⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4758 u14 14) u78 78) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,(R Z6764 u16 16),Z1342,Z1342⟩,⟨(R u45 Z2332 45),(R Z7473 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3202⟩,⟨⟨(R u107 Z551 107),(R (R Z5139 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z6923 u16 16) u30 30),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2554 113),(R Z7769 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3464⟩,⟨⟨Z932,(R Z5612 u96 96),Z932,Z932⟩,⟨Z1939,(R Z7174 u16 16),Z1939,Z1939⟩,Z2779,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4171 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z6406,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2223 43),(R (R Z7365 u16 16) u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u87 Z342 87),Z4892,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z6788,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7536 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u109 Z659 109),(R (R Z5157 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R Z6961 u92 92),Z1755,Z1755⟩,⟨Z2628,(R (R Z7796 u30 30) u64 64),Z2628,Z2628⟩,Z3521⟩,⟨⟨Z991,(R Z5968 u16 16),Z991,Z991⟩,⟨Z1986,(R Z7201 u64 64),Z1986,Z1986⟩,Z2818,Z3825⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4232,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1240 88),Z6528,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7395 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3105⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5077 u14 14) u78 78),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1503,(R Z6841 u92 92),Z1503,Z1503⟩,⟨(R u49 Z2496 49),(R Z7600 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3322⟩,⟨⟨Z775,(R (R Z5176 u14 14) u78 78),Z775,Z775⟩,⟨(R u107 Z1819 107),(R Z7002 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u124 Z2672 124),Z3633⟩,⟨⟨(R u88 Z1028 88),Z6088,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u104 Z2078 104),(R Z7261 u30 30),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R Z2863 u24 24) u40 40),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4008,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z6250 u16 16),Z1105,Z1105⟩,⟨(R u104 Z2099 104),(R Z7315 u16 16),(R u104 Z2099 104),(R u104 Z2099 104)⟩,(R u104 (R u88 Z2886 88) 104)⟩,⟨⟨Z259,(R Z4584 u96 96),Z259,Z259⟩,⟨Z1311,(R Z6715 u16 16),Z1311,Z1311⟩,⟨(R u109 Z2320 109),(R (R Z7444 u30 30) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u12 Z475 12),(R (R Z5101 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1572,Z6897,Z1572,Z1572⟩,⟨(R u49 Z2526 49),(R (R Z7737 u30 30) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3397⟩,⟨⟨Z907,Z5286,Z907,Z907⟩,⟨Z1877,(R Z7097 u92 92),Z1877,Z1877⟩,Z2750,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4148 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1135 88),Z6308,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2202,(R Z7349 u16 16),Z2202,Z2202⟩,Z2971⟩,⟨⟨(R Z299 u78 78),(R (R Z4762 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1352,(R (R Z6769 u16 16) u92 92),Z1352,Z1352⟩,⟨(R u109 Z2356 109),(R Z7485 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3207⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5143 u14 14) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6929 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7775 u30 30) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5713 u96 96),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1967 u40 40),(R (R Z7179 u16 16) u30 30),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2783,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4175 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),Z6418,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2228 107),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2997⟩,⟨⟨Z348,(R (R Z5062 u14 14) u78 78),Z348,Z348⟩,⟨(R u12 Z1427 12),(R Z6797 u30 30),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7578 u92 92),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z665 u78 78),(R (R Z5161 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1771,(R Z6982 u92 92),Z1771,Z1771⟩,(R Z2650 u60 60),Z3553⟩,⟨⟨Z998,Z6000,Z998,Z998⟩,⟨Z1996,(R Z7239 u30 30),Z1996,Z1996⟩,(R u87 Z2823 87),Z3829⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4252,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1254,(R Z6562 u92 92),Z1254,Z1254⟩,⟨(R u107 Z2273 107),(R Z7401 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u104 Z394 104),(R (R Z5081 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1509,(R Z6848 u30 30),Z1509,Z1509⟩,⟨(R u113 Z2508 113),(R (R Z7604 u30 30) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5181 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1833,(R Z7007 u30 30),Z1833,Z1833⟩,(R u49 Z2688 49),Z3641⟩,⟨⟨Z1042,Z6118,Z1042,Z1042⟩,⟨(R u104 Z2082 104),(R Z7292 u64 64),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2867,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1068 u23 23),Z6182,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u104 Z2087 104),(R (R Z7298 u16 16) u30 30),(R u104 Z2087 104),(R u104 Z2087 104)⟩,(R u88 Z2875 88)⟩,⟨⟨(R u65 Z221 65),Z4464,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1281 91),(R Z6594 u30 30),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u45 Z2301 45),(R Z7413 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5087 u14 14) u78 78),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1516,(R Z6854 u30 30),Z1516,Z1516⟩,⟨(R u113 Z2513 113),(R (R Z7696 u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5188 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1859 u40 40),(R Z7037 u16 16),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u113 Z2714 113),Z3658⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4036,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1123 88),(R (R Z6260 u16 16) u30 30),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7322 u16 16) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z271 u14 14),Z4720,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1322,(R Z6730 u64 64),Z1322,Z1322⟩,⟨(R u109 Z2325 109),(R Z7453 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3191⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5120 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6910,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u49 Z2531 49),(R Z7750 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩,⟨⟨Z923,(R Z5373 u96 96),Z923,Z923⟩,⟨Z1890,(R Z7138 u30 30),Z1890,Z1890⟩,Z2762,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4159 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z6320,Z1146,Z1146⟩,⟨(R u43 Z2212 43),(R (R Z7355 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2978⟩,⟨⟨Z328,(R Z4789 u96 96),Z328,Z328⟩,⟨(R Z1357 u92 92),(R Z6777 u16 16),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2363 109),(R (R Z7522 u30 30) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z5149 u14 14) u78 78) u96 96),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6937 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7787 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z5748,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1976,(R (R Z7187 u16 16) u64 64),Z1976,Z1976⟩,Z2789,Z3810⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4184 u14 14) u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z6438,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u107 Z2239 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z5067 u14 14) u78 78),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1493,(R Z6808 u92 92),Z1493,Z1493⟩,⟨Z2477,(R Z7590 u92 92),Z2477,Z2477⟩,Z3298⟩,⟨⟨(R Z749 u16 16),(R (R Z5167 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,(R Z6994 u92 92),Z1780,Z1780⟩,(R u124 Z2659 124),Z3615⟩,⟨⟨Z1009,Z6044,Z1009,Z1009⟩,⟨Z2022,(R Z7249 u92 92),Z2022,Z2022⟩,(R u87 Z2831 87),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3977 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z6230 u64 64),Z1077,Z1077⟩,⟨(R u104 Z2091 104),(R Z7304 u16 16),(R u104 Z2091 104),(R u104 Z2091 104)⟩,(R u88 Z2879 88)⟩,⟨⟨(R u65 Z231 65),Z4540,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u91 Z1292 91),(R Z6626 u64 64),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 Z2312 45),(R Z7435 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z437 65),(R (R Z5093 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1554,Z6875,Z1554,Z1554⟩,⟨(R u113 Z2518 113),(R Z7703 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5197,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1864 104),(R Z7055 u16 16),(R u104 Z1864 104),(R u104 Z1864 104)⟩,(R u113 Z2726 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4124 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z6278 u16 16),Z1127,Z1127⟩,⟨Z2155,(R Z7328 u16 16),Z2155,Z2155⟩,Z2952⟩,⟨⟨Z289,(R (R Z4753 u14 14) u78 78),Z289,Z289⟩,⟨Z1339,(R Z6755 u30 30),Z1339,Z1339⟩,⟨Z2329,(R Z7458 u30 30),Z2329,Z2329⟩,Z3199⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5125 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u87 Z1613 87),(R Z6918 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2551 113),(R Z7764 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩,⟨⟨Z929,Z5391,Z929,Z929⟩,⟨(R u109 Z1925 109),(R Z7143 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2775,Z3761⟩⟩,⟨⟨⟨Z88,(R (R Z4168 u14 14) u78 78),Z88,Z88⟩,⟨(R u88 (R u87 Z1178 87) 88),Z6350,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u43 Z2218 43),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 Z2985 124)⟩,⟨⟨Z335,Z4870,Z335,Z335⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z6783 u92 92),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7532 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5153 u14 14) u78 78) u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1742,(R Z6949 u92 92),Z1742,Z1742⟩,⟨(R u113 Z2613 113),(R Z7791 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3506⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z5828,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u104 Z1983 104),(R Z7193 u30 30),(R u104 Z1983 104),(R u104 Z1983 104)⟩,(R Z2813 u23 23),Z3817⟩⟩,⟨⟨⟨Z183,Z4212,Z183,Z183⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z6496 u92 92),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7392 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,⟨⟨(R u104 Z383 104),(R (R Z5072 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1499,(R Z6838 u64 64),Z1499,Z1499⟩,⟨Z2484,(R (R Z7596 u64 64) u92 92),Z2484,Z2484⟩,(R Z3314 u96 96)⟩,⟨⟨Z772,(R (R Z5172 u14 14) u78 78),Z772,Z772⟩,⟨(R u43 Z1789 43),(R Z6999 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 Z2668 124),Z3619⟩,⟨⟨(R u88 Z1022 88),(R Z6066 u30 30),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2048,(R Z7257 u30 30),Z2048,Z2048⟩,Z2840,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R Z6240 u16 16),Z1095,Z1095⟩,⟨(R u104 Z2096 104),(R Z7309 u16 16),(R u104 Z2096 104),(R u104 Z2096 104)⟩,(R u104 Z2883 104)⟩,⟨⟨Z247,(R Z4574 u96 96),Z247,Z247⟩,⟨Z1307,Z6694,Z1307,Z1307⟩,⟨(R u109 Z2316 109),Z7441,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z459,(R (R Z5097 u14 14) u78 78),Z459,Z459⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z6883 u64 64),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2523 49),(R (R Z7733 u30 30) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3392⟩,⟨⟨Z883,Z5221,Z883,Z883⟩,⟨Z1873,(R Z7073 u30 30),Z1873,Z1873⟩,Z2747,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4138 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1132 88),Z6298,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2178,(R (R Z7343 u16 16) u92 92),Z2178,Z2178⟩,Z2965⟩,⟨⟨Z296,(R (R Z4759 u14 14) u78 78),Z296,Z296⟩,⟨Z1343,(R Z6765 u16 16),Z1343,Z1343⟩,⟨(R u45 Z2334 45),Z7480,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3203⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5140 u14 14) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1617 91),(R Z6925 u16 16),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2555 113),(R Z7771 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3465⟩,⟨⟨Z933,(R Z5616 u96 96),Z933,Z933⟩,⟨Z1943,(R Z7175 u16 16),Z1943,Z1943⟩,Z2780,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4172 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z6410 u92 92),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2224 43),(R (R Z7366 u16 16) u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2989⟩,⟨⟨(R u87 Z343 87),(R (R Z5057 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u91 Z1412 91) u123 123),Z6790,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7537 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3261⟩,⟨⟨(R u109 Z660 109),(R (R Z5158 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,(R Z6962 u30 30),Z1756,Z1756⟩,⟨Z2641,(R Z7829 u64 64),Z2641,Z2641⟩,Z3524⟩,⟨⟨Z992,Z5978,Z992,Z992⟩,⟨Z1988,(R Z7206 u30 30),Z1988,Z1988⟩,(R u87 Z2820 87),Z3826⟩⟩,⟨⟨⟨Z190,Z4240,Z190,Z190⟩,⟨(R u88 Z1243 88),(R (R Z6534 u30 30) u92 92),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u107 Z2269 107),(R (R Z7396 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5078 u14 14) u78 78) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1504,(R Z6843 u92 92),Z1504,Z1504⟩,⟨(R u49 Z2505 49),(R Z7601 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩,⟨⟨Z776,(R (R Z5177 u14 14) u78 78),Z776,Z776⟩,⟨(R u107 Z1827 107),(R Z7004 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z2674 124),Z3635⟩,⟨⟨Z1031,Z6094,Z1031,Z1031⟩,⟨(R u104 Z2079 104),(R Z7263 u30 30),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4012 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z6252 u16 16),Z1114,Z1114⟩,⟨(R u104 Z2100 104),(R Z7316 u16 16),(R u104 Z2100 104),(R u104 Z2100 104)⟩,Z2893⟩,⟨⟨Z263,Z4616,Z263,Z263⟩,⟨Z1315,(R Z6721 u92 92),Z1315,Z1315⟩,⟨(R u109 Z2321 109),(R Z7448 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3185⟩,⟨⟨(R Z484 u14 14),(R (R Z5116 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1575,(R Z6901 u16 16),Z1575,Z1575⟩,⟨(R u49 Z2527 49),(R (R Z7739 u30 30) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3399⟩,⟨⟨Z908,Z5303,Z908,Z908⟩,⟨Z1879,(R Z7098 u30 30),Z1879,Z1879⟩,Z2754,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4150 u14 14) u78 78) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1136 88),(R Z6310 u92 92),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2203,(R Z7351 u16 16),Z2203,Z2203⟩,(R Z2972 u60 60)⟩,⟨⟨Z300,(R (R Z4763 u14 14) u78 78),Z300,Z300⟩,⟨Z1353,(R (R Z6770 u16 16) u30 30),Z1353,Z1353⟩,⟨(R u109 Z2357 109),(R Z7488 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3208⟩,⟨⟨(R u12 Z579 12),(R (R Z5144 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z6930 u16 16),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2574,(R Z7777 u30 30),Z2574,Z2574⟩,Z3491⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5726,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u104 Z1970 104),(R Z7181 u16 16),(R u104 Z1970 104),(R u104 Z1970 104)⟩,Z2784,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4176 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1190 87),Z6422,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2230 107),(R Z7373 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z353,(R (R (R Z5063 u14 14) u78 78) u96 96),Z353,Z353⟩,⟨(R u12 Z1430 12),Z6801,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7579 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3292⟩,⟨⟨Z724,(R (R Z5163 u14 14) u78 78),Z724,Z724⟩,⟨Z1774,(R Z6983 u30 30),Z1774,Z1774⟩,Z2651,Z3555⟩,⟨⟨Z999,(R Z6026 u64 64),Z999,Z999⟩,⟨(R Z2017 u40 40),Z7244,(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2827,Z3830⟩⟩,⟨⟨⟨Z194,Z4280,Z194,Z194⟩,⟨Z1273,(R Z6564 u92 92),Z1273,Z1273⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7402 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5082 u14 14) u78 78),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1510,(R Z6849 u30 30),Z1510,Z1510⟩,⟨(R u113 Z2509 113),Z7628,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3339⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R Z5182 u14 14) u78 78),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1837,(R (R Z7008 u30 30) u64 64),Z1837,Z1837⟩,(R u49 Z2694 49),Z3652⟩,⟨⟨(R Z1063 u23 23),(R Z6134 u30 30),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u104 Z2083 104),(R Z7293 u16 16),(R u104 Z2083 104),(R u104 Z2083 104)⟩,(R u88 Z2870 88),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1070 87),(R Z6198 u30 30),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u104 Z2088 104),(R Z7300 u16 16),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u104 (R u88 Z2876 88) 104)⟩,⟨⟨(R u65 Z225 65),Z4520,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u91 Z1283 91),(R (R Z6597 u30 30) u64 64),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u45 Z2309 45),(R Z7414 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z406,(R (R Z5089 u14 14) u78 78),Z406,Z406⟩,⟨Z1518,(R (R Z6855 u30 30) u64 64),Z1518,Z1518⟩,⟨(R u113 Z2515 113),(R Z7697 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5189 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1860 u40 40),(R Z7044 u30 30),(R Z1860 u40 40),(R Z1860 u40 40)⟩,(R u113 Z2718 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1124 88),(R Z6264 u16 16),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7323 u16 16) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z272 u14 14),Z4732,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1323,(R Z6732 u16 16),Z1323,Z1323⟩,⟨(R u109 Z2326 109),(R Z7454 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3195⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5121 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u91 Z1610 91),Z6913,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2532 49),(R (R Z7753 u64 64) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3436⟩,⟨⟨Z924,(R Z5378 u96 96),Z924,Z924⟩,⟨(R u45 Z1892 45),(R Z7140 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2768,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4160 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z6336,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u43 Z2213 43),(R (R Z7357 u16 16) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2979⟩,⟨⟨(R u87 Z329 87),Z4793,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1359 u92 92),(R (R Z6778 u16 16) u64 64),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7526 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z5150 u14 14) u78 78) u96 96),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6939,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7788 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3500⟩,⟨⟨(R u91 Z970 91),(R Z5770 u96 96),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1979,Z7189,Z1979,Z1979⟩,Z2795,Z3811⟩⟩,⟨⟨⟨Z160,(R (R Z4186 u14 14) u78 78),Z160,Z160⟩,⟨(R u88 (R u87 Z1230 87) 88),Z6442,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7388 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,(R u124 Z3095 124)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5068 u14 14) u78 78),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1494,(R Z6809 u30 30),Z1494,Z1494⟩,⟨(R u104 Z2478 104),(R Z7592 u92 92),(R u104 Z2478 104),(R u104 Z2478 104)⟩,(R u124 Z3301 124)⟩,⟨⟨Z752,(R (R Z5168 u14 14) u78 78),Z752,Z752⟩,⟨Z1781,(R Z6996 u92 92),Z1781,Z1781⟩,(R u124 Z2662 124),Z3616⟩,⟨⟨(R u88 Z1016 88),Z6050,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u104 Z2028 104),(R Z7253 u92 92),(R u104 Z2028 104),(R u104 Z2028 104)⟩,(R u87 Z2832 87),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3978 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1082 87),(R Z6234 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u104 Z2092 104),(R Z7305 u16 16),(R u104 Z2092 104),(R u104 Z2092 104)⟩,(R u104 Z2880 104)⟩,⟨⟨(R u65 Z237 65),Z4552,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 Z1293 91),Z6638,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 Z2313 109),Z7437,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3153⟩,⟨⟨(R u65 Z440 65),(R (R Z5094 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1563,(R Z6877 u64 64),Z1563,Z1563⟩,⟨(R u113 Z2520 113),(R (R Z7704 u30 30) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5198 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R (R Z7059 u16 16) u30 30),Z1866,Z1866⟩,Z2731,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4126 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z6280 u16 16),Z1128,Z1128⟩,⟨Z2175,(R Z7329 u16 16),Z2175,Z2175⟩,Z2953⟩,⟨⟨Z292,(R (R Z4755 u14 14) u78 78),Z292,Z292⟩,⟨Z1340,Z6759,Z1340,Z1340⟩,⟨(R u45 Z2330 45),(R Z7459 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3200⟩,⟨⟨Z512,(R (R Z5126 u14 14) u78 78),Z512,Z512⟩,⟨Z1614,(R Z6919 u16 16),Z1614,Z1614⟩,⟨(R u113 Z2552 113),(R (R Z7765 u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩,⟨⟨Z930,Z5463,Z930,Z930⟩,⟨(R u109 Z1930 109),(R (R Z7144 u30 30) u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2777,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4169 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z6366 u30 30),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u43 Z2221 43),(R (R Z7362 u16 16) u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u87 Z336 87),Z4874,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z6784 u30 30),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7534 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3241⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5155 u14 14) u78 78) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1743,(R Z6950 u30 30),Z1743,Z1743⟩,⟨(R u113 Z2617 113),(R (R Z7793 u30 30) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3517⟩,⟨⟨(R u91 Z982 91),Z5864,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1984 104),Z7198,(R u104 Z1984 104),(R u104 Z1984 104)⟩,Z2815,Z3818⟩⟩,⟨⟨⟨Z186,Z4220,Z186,Z186⟩,⟨(R u88 (R u87 Z1237 87) 88),Z6518,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u43 Z2247 43),(R Z7393 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨(R u88 Z387 88),(R (R Z5073 u14 14) u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1500,(R (R Z6839 u30 30) u92 92),Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z7597 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩,⟨⟨Z773,(R (R Z5173 u14 14) u78 78),Z773,Z773⟩,⟨(R u107 Z1815 107),(R (R Z7000 u64 64) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z2669 124),Z3620⟩,⟨⟨Z1025,(R Z6068 u30 30),Z1025,Z1025⟩,⟨(R u104 Z2076 104),(R Z7258 u30 30),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2841,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z6242 u16 16),Z1101,Z1101⟩,⟨(R u104 Z2097 104),(R (R Z7310 u16 16) u92 92),(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u88 Z2884 88)⟩,⟨⟨Z250,(R Z4575 u96 96),Z250,Z250⟩,⟨Z1309,Z6696,Z1309,Z1309⟩,⟨(R u109 Z2317 109),Z7442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u12 Z463 12),(R (R Z5098 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1570 u78 78),(R Z6891 u92 92),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u49 Z2524 49),(R (R Z7734 u30 30) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3394⟩,⟨⟨Z894,(R Z5237 u96 96),Z894,Z894⟩,⟨(R u104 Z1875 104),(R Z7081 u64 64),(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2748,Z3688⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4140 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1133 88),Z6300,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2199,(R (R Z7344 u16 16) u30 30),Z2199,Z2199⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z297 u78 78),(R (R Z4760 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1350,(R Z6766 u16 16),Z1350,Z1350⟩,⟨(R u45 Z2335 45),Z7483,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3205⟩,⟨⟨(R u107 Z556 107),(R (R Z5141 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1618 87),(R Z6927 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2556 113),(R Z7772 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3467⟩,⟨⟨Z934,Z5638,Z934,Z934⟩,⟨Z1962,(R Z7177 u16 16),Z1962,Z1962⟩,Z2781,Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4173 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z6414 u30 30),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u107 Z2226 107),(R (R Z7367 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2990⟩,⟨⟨(R u87 Z345 87),(R (R Z5058 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1424,(R Z6792 u64 64),Z1424,Z1424⟩,⟨Z2435,(R (R Z7538 u30 30) u64 64),Z2435,Z2435⟩,(R Z3262 u123 123)⟩,⟨⟨(R u109 Z663 109),(R (R Z5159 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,Z6969,Z1768,Z1768⟩,⟨Z2647,(R Z7831 u64 64),Z2647,Z2647⟩,Z3525⟩,⟨⟨Z993,(R Z5994 u30 30),Z993,Z993⟩,⟨Z1989,(R Z7218 u30 30),Z1989,Z1989⟩,Z2821,Z3827⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4246,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u88 Z1246 88),(R (R Z6536 u30 30) u92 92),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u107 Z2270 107),(R (R Z7397 u16 16) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u104 Z392 104),(R (R Z5079 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1506,(R Z6844 u92 92),Z1506,Z1506⟩,⟨(R u113 Z2506 113),(R Z7602 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3326⟩,⟨⟨Z812,(R (R Z5178 u14 14) u78 78),Z812,Z812⟩,⟨(R u107 Z1828 107),(R Z7005 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2677,Z3637⟩,⟨⟨(R u88 Z1034 88),(R Z6098 u64 64),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u104 Z2080 104),(R (R Z7264 u30 30) u64 64),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z6254 u16 16) u92 92),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u104 Z2101 104),(R Z7318 u16 16),(R u104 Z2101 104),(R u104 Z2101 104)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z268 u14 14),Z4620,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1316,(R Z6722 u30 30),Z1316,Z1316⟩,⟨(R u109 Z2322 109),(R Z7449 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3186⟩,⟨⟨Z495,(R (R (R Z5117 u14 14) u78 78) u96 96),Z495,Z495⟩,⟨Z1576,Z6902,Z1576,Z1576⟩,⟨(R u49 Z2528 49),(R (R (R Z7740 u30 30) u64 64) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3418⟩,⟨⟨Z920,Z5341,Z920,Z920⟩,⟨(R u104 Z1880 104),(R Z7119 u30 30),(R u104 Z1880 104),(R u104 Z1880 104)⟩,Z2756,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4152 u14 14) u78 78) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),(R Z6312 u92 92),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2204,(R (R Z7352 u16 16) u64 64),Z2204,Z2204⟩,(R u124 Z2973 124)⟩,⟨⟨Z309,(R (R Z4764 u14 14) u78 78),Z309,Z309⟩,⟨(R Z1354 u92 92),(R Z6772 u16 16),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2358 109),(R Z7491 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5146 u14 14) u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6931 u16 16) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2575,(R Z7778 u30 30),Z2575,Z2575⟩,Z3493⟩,⟨⟨(R Z959 u23 23),Z5728,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u104 Z1972 104),(R Z7183 u16 16),(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z2785,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4181 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1193 87),Z6430,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2232 107),(R Z7374 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z354,(R (R Z5064 u14 14) u78 78),Z354,Z354⟩,⟨Z1466,Z6802,Z1466,Z1466⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7584,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3293⟩,⟨⟨(R Z746 u16 16),(R (R Z5164 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,Z6988,Z1775,Z1775⟩,(R Z2652 u60 60),Z3589⟩,⟨⟨Z1003,Z6034,Z1003,Z1003⟩,⟨(R Z2018 u40 40),Z7246,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u87 Z2828 87),Z3831⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4300,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1275 u27 27),(R Z6574 u30 30),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7406,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u88 Z396 88),(R (R Z5083 u14 14) u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1513,(R Z6851 u30 30),Z1513,Z1513⟩,⟨(R u113 Z2510 113),(R (R Z7688 u30 30) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3351⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5183 u14 14) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1851,(R Z7021 u64 64),Z1851,Z1851⟩,(R u113 Z2708 113),Z3653⟩,⟨⟨(R Z1064 u23 23),(R Z6136 u30 30),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u104 Z2084 104),(R Z7294 u16 16),(R u104 Z2084 104),(R u104 Z2084 104)⟩,(R u104 Z2872 104),Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29387 ok29387)
