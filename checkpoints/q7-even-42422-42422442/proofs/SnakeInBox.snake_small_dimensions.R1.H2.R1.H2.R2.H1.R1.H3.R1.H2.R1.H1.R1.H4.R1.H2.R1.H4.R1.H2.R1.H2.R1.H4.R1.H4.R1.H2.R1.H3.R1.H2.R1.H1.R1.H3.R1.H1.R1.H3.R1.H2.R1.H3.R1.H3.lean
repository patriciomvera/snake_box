import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29537 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211625) (lf 1044939574134423608) (lf 90119)) (node (lf 1044928033423917192) (lf 954849988058529820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 565315) (lf 9150539923744552026166) (lf 565315) (lf 565315)) (node (lf 8855486620552901755048) (lf 855787292689154108) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885804043) (lf 107214866432028) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585067) (lf 1117005965339246620) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 103363488931900) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 8707628896098669903892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893331) (lf 878307492936286266) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 6862963506918730334248) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 1044923083607834632) (lf 2023641) (lf 2023641)) (node (lf 16846266557) (lf 1098981673909780540) (lf 16846266557) (lf 16846266557))) (node (node (lf 105563922088088) (lf 756688305382555672) (lf 105563922088088) (lf 105563922088088)) (node (lf 1548349) (lf 9150485875051465343020) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1071938084570775572) (lf 1990891) (lf 1990891)) (node (lf 3506477) (lf 8560081977201117233194) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 8707908141265799938108) (lf 7158066364012550996100)) (node (lf 1417261) (lf 864785690750451740) (lf 1417261) (lf 1417261)) (node (lf 1026930679425286276) (lf 9150512904345811009594) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1071986463082397804) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 878296495940796446) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 7084324430306089467934) (lf 7583703085) (lf 7583703085)) (node (lf 1071971074416656526) (lf 950352990869733412) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16443662515) (lf 1044916484390191124) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560971784) (lf 954870336271843392) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1107986125593821334) (lf 7084387486198430908456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777877) (lf 6567806576947399835656) (lf 1777877) (lf 1777877)) (node (lf 3252619) (lf 9002776810074652622884) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284316102818) (lf 900803493190025240) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244535) (lf 900822184887795758) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906709733) (lf 765702106002047012) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 8781496949281563050026) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3277185) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 837769590141796380) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259970569) (lf 8855392024062220468288) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927759) (lf 8781442890692871716878) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219407) (lf 878307491728326696) (lf 5436219407) (lf 5436219407)) (node (lf 3691405331) (lf 819741998700740638) (lf 3691405331) (lf 3691405331)) (node (lf 16174948553) (lf 639588122027474952) (lf 16174948553) (lf 16174948553)) (node (lf 991351) (lf 801730904363253796) (lf 991351) (lf 991351))) (node (node (lf 10671579275) (lf 1080977173353726030) (lf 10671579275) (lf 10671579275)) (node (lf 66524816023593) (lf 9150539916047970631720) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007691) (lf 7674692286165279014920) (lf 1007691) (lf 1007691)) (node (lf 3424537) (lf 846766893926121508) (lf 3424537) (lf 3424537))) (node (node (lf 26940786663461) (lf 7822257240352062128152) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638307647519) (lf 1117002666804314158) (lf 34638307647519) (lf 34638307647519)) (node (lf 16577798375) (lf 93467884060714) (lf 16577798375) (lf 16577798375)) (node (lf 3457353) (lf 1071953475719856176) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677795335) (lf 878307490654584856) (lf 1677795335) (lf 1677795335)) (node (lf 8707709974640019669132) (lf 105558217064476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 9150539936938691559502) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856913489) (lf 1044923084413141012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946361877) (lf 131954482479150) (lf 1946361877) (lf 1946361877)) (node (lf 7852236851) (lf 900806791993557022) (lf 7852236851) (lf 7852236851)) (node (lf 134704470204565) (lf 639585917635510280) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643491687329514818043960) (lf 801737501433020464) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1288063580368977934) (lf 1080947480969052184) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 105016045559963) (lf 7379535393577343860780) (lf 105016045559963) (lf 105016045559963)) (node (lf 1769632) (lf 855762003921715214) (lf 1769632) (lf 1769632)) (node (lf 3178789) (lf 9003083054849314373668) (lf 3178789) (lf 3178789))) (node (node (lf 31339370061833) (lf 1116976278525280280) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592313) (lf 864791189114060854) (lf 4362592313) (lf 4362592313)) (node (lf 108807751456828358694338600) (lf 1062946278478807088) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424597) (lf 1098976173398360114) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1071986461069115448) (lf 1204357)) (node (lf 32438747504683) (lf 92362064068636) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663171) (lf 7600923351756606799930) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1062952875548573756) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 109964249595932) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 6346436652957855711262) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322785372643846045710) (lf 127557509939304) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507057856689) (lf 6936768486617095995412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546503) (lf 927848738104918074) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855654) (lf 7600833269868454576168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728663) (lf 6272631650169745866760) (lf 1728663) (lf 1728663)) (node (lf 16779149500) (lf 6494001601647080685604) (lf 16779149500) (lf 16779149500))) (node (node (lf 417827) (lf 774702701878804504) (lf 417827) (lf 417827)) (node (lf 4094124061) (lf 1116987273641558060) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 93469226926122) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 6936777505910978658346) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7674728344649111994430) (lf 4630585349)) (node (lf 33538124898341) (lf 954857684640038940) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302198343) (lf 900825483691229248) (lf 5302198343) (lf 5302198343)) (node (lf 132507057873069) (lf 747685508603494414) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301854223) (lf 878307491057238046) (lf 5301854223) (lf 5301854223)) (node (lf 7583834161) (lf 7822194193255813709854) (lf 7583834161) (lf 7583834161)) (node (lf 44535523156041) (lf 950363985986175012) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 7010609506107596963860) (lf 2007157) (lf 2007157))) (node (node (lf 7969714099905612644488) (lf 1116999922857476160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120639543) (lf 7379562412976084877352) (lf 8120639543) (lf 8120639543)) (node (lf 1777865) (lf 792708304966385672) (lf 1777865) (lf 1777865)) (node (lf 3547567) (lf 7010555471708161441828) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1080947480969199640) (lf 1368103) (lf 1368103)) (node (lf 35738356211759) (lf 1080966172666970158) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443613413) (lf 846766899294863396) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 9003074050948594499626) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 107212584484888) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 927841584031383580) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877768) (lf 1117002666804346952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507192058063) (lf 8707709957593427836942) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023082331226120) (lf 864785690951942188) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 133603213631667) (lf 7084387480700872769566) (lf 133603213631667) (lf 133603213631667)) (node (lf 679955) (lf 765688911594078216) (lf 679955) (lf 679955)) (node (lf 974903) (lf 1098968479770247204) (lf 974903) (lf 974903))) (node (node (lf 837756402512576650) (lf 1117024662070427760) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 94563100639276) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 7231979435594699227144) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 1071946878650089508) (lf 3375389) (lf 3375389))) (node (node (lf 31339370061863) (lf 864774696439644184) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405495) (lf 136347495530542) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040911015) (lf 936842190377320490) (lf 16040911015) (lf 16040911015)) (node (lf 3440973) (lf 8707709976285125509168) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899282953) (lf 954852741401444376) (lf 4899282953) (lf 4899282953)) (node (lf 26941189349391) (lf 1116998268757737500) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 950340894362599432) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 6493992585651732906004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235091) (lf 900819991971561526) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094107685) (lf 9150485867354883948574) (lf 4094107685) (lf 4094107685)) (node (lf 1098995421161226388) (lf 666607515399782408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521933528) (lf 1098975076840013872) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282383) (lf 711652307095502872) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001394393259) (lf 8855274919476792344620) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 87970863480852) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 8560081975002093977638) (lf 3326245) (lf 3326245))) (node (node (lf 92919941079177) (lf 8855392002071987912728) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362543153) (lf 9150449851752004452406) (lf 4362543153) (lf 4362543153)) (node (lf 132506789404841) (lf 846774595876257842) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424599) (lf 9002857882564526833714) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 8781505966376422457404) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 92364077334556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336097181701) (lf 900822185156345914) (lf 42336097181701) (lf 42336097181701)) (node (lf 16846266603) (lf 1062953975060201534) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 116559171977244) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 7084306415907579953182) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967755) (lf 950349691261059092) (lf 131405666967755) (lf 131405666967755)) (node (lf 1085498367919587504) (lf 801722101290909716) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 1116999922454822970) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 819747494782418984) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004269683425430) (lf 6272640657369000624136) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1720442135784570942) (lf 6494019616045590200356) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1466531) (lf 7379472332187444281368) (lf 1466531) (lf 1466531)) (node (lf 35738221912093) (lf 8855392013067104190508) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 104464343203902) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 846770192461004842) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 9003074061943710777406) (lf 11074084997)) (node (lf 59926672416805) (lf 102258474074140) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503843527) (lf 9150485886046581620800) (lf 15503843527) (lf 15503843527)) (node (lf 16175177901) (lf 1071944681774759950) (lf 16175177901) (lf 16175177901))) (node (node (lf 86871016292486) (lf 954852741804097566) (lf 86871016292486) (lf 86871016292486)) (node (lf 132504104607917) (lf 837756396002197534) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965263) (lf 950362886877184042) (lf 7583965263) (lf 7583965263)) (node (lf 16443662549) (lf 8707718968091217477652) (lf 16443662549) (lf 16443662549))) (node (node (lf 972865490711117960) (lf 1080973874818842696) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 66524279136281) (lf 8855301938875533361192) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270233) (lf 8560081958509419560968) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 8781442902787499622436) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 7379517368183718068248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 927847081589604398) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 1044925282899525668) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 8707664940288851722288) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 878296495538143256) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 864793387331960860) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 9150539933640156676168) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957436268750) (lf 738678309751390228) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1204243) (lf 954857689941966892) (lf 1204243) (lf 1204243)) (node (lf 1089973376418857106) (lf 8855274911780210950174) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728659) (lf 855760904141651976) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 91270202982438) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020038606868) (lf 83565970948120) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638576115755) (lf 1116987273641312300) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 8560226073697495678984) (lf 2056347) (lf 2056347)) (node (lf 3490077) (lf 8560136017098110894116) (lf 3490077) (lf 3490077))) (node (node (lf 57728185999399) (lf 9150449835259330035736) (lf 57728185999399) (lf 57728185999399)) (node (lf 105565935583414) (lf 1117009263874179118) (lf 105565935583414) (lf 105565935583414)) (node (lf 1908841) (lf 1098971776962953258) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 9002866888664269963312) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110512261111941) (lf 107212987154460) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026184060967) (lf 1080973869248479260) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053955576127045770) (lf 116008409989140) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194641) (lf 7010501419716539875348) (lf 7584194641) (lf 7584194641))) (node (node (lf 116558434312338) (lf 927848737836482614) (lf 116558434312338) (lf 116558434312338)) (node (lf 7852204069) (lf 7822347315643144585246) (lf 7852204069) (lf 7852204069)) (node (lf 680007) (lf 8559955857719852957704) (lf 680007) (lf 680007)) (node (lf 1007675) (lf 1098976176351641650) (lf 1007675) (lf 1007675))) (node (node (lf 855771900802187414) (lf 7822131139562495524888) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138001528610987) (lf 7600923344060025405484) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925349) (lf 801722106928054292) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 8560136018197622521894) (lf 3309863) (lf 3309863))) (node (node (lf 128104447402121) (lf 774706000279355420) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691323553) (lf 8855337975369133785142) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835899593) (lf 103363488743480) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 9002866889763781591090) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 8707746011679214305340) (lf 1335435)) (node (lf 1053944578930204834) (lf 1116985074618007580) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125908377215173) (lf 927843783054819386) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 1044949472155336784) (lf 16040943819) (lf 16040943819))) (node (node (lf 94567463469188) (lf 136350381572124) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583703087) (lf 9150341752166807830558) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 950363984912433172) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085497268139327664) (lf 8781451901190661357588) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10330573011789929414664) (lf 107215269232704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 954855485616799784) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 7010510420318724866056) (lf 5973385241) (lf 5973385241)) (node (lf 8121098305) (lf 7010528450110397169700) (lf 8121098305) (lf 8121098305))) (node (node (lf 95119098552453) (lf 8855211858086892765208) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685107373) (lf 900819985864507438) (lf 12685107373) (lf 12685107373)) (node (lf 7315693605) (lf 129753110642796) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1098971775351849002) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865974057410602) (lf 113254932529180) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1646665) (lf 1116998268757835840) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 7010528438015769264142) (lf 7584211023) (lf 7584211023))) (node (node (lf 113260302033030) (lf 1116999920575774750) (lf 113260302033030) (lf 113260302033030)) (node (lf 131954281685160) (lf 1116979577059917854) (lf 131954281685160) (lf 131954281685160)) (node (lf 7583965257) (lf 950362887279837232) (lf 7583965257) (lf 7583965257)) (node (lf 16443547861) (lf 9003083046053221351444) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378251) (lf 116561319460940) (lf 1946378251) (lf 1946378251)) (node (lf 3825541145) (lf 954855485617045544) (lf 3825541145) (lf 3825541145)) (node (lf 1007709) (lf 855758700152291336) (lf 1007709) (lf 1007709)) (node (lf 3457297) (lf 7010564478907416199204) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981128999074) (lf 9150404799263056248856) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4228341815) (lf 109956263641134) (lf 4228341815) (lf 4228341815)) (node (lf 7047274535) (lf 91268860805158) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 855780690384846896) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 878304192119652376) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 954865381221548060) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668971721) (lf 1080980466318344268) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129856946281) (lf 801728704534691860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 107215269134382) (lf 12013723795) (lf 12013723795)) (node (lf 3825623061) (lf 7600923336363444011038) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 1071933686255829000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131113) (lf 93469226237994) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302559) (lf 900803493189877784) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 819749695282135084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 738668413609869326) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 8707718976887310499876) (lf 3440927) (lf 3440927))) (node (node (lf 57727649128485) (lf 8855337958876459368472) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015844192414) (lf 7822257256844736544822) (lf 105015844192414) (lf 105015844192414)) (node (lf 62129453998121) (lf 855780695619387440) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490127) (lf 855781789896474674) (lf 3490127) (lf 3490127)))) (node (node (node (lf 900812293645844612) (lf 13086605340) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637770743847) (lf 131948912148508) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493458500) (lf 116010289037360) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 111225344864161882050265136) (lf 747678905762365460) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1677910035) (lf 1080963973643788342) (lf 1677910035) (lf 1677910035)) (node (lf 7852236821) (lf 9150539910550412492830) (lf 7852236821) (lf 7852236821)) (node (lf 974871) (lf 792721504474628104) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 129753110380600) (lf 16846315707) (lf 16846315707))) (node (node (lf 106113677910169) (lf 756688303369289752) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227824150620029098) (lf 900814488574951468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 882786900220870676) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 792726996664057898) (lf 3244331) (lf 3244331))) (node (node (lf 128104984289417) (lf 864777994168942620) (lf 128104984289417) (lf 128104984289417)) (node (lf 869299194305052832) (lf 1116992771199696950) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 132506789159081) (lf 127552744915000) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162467) (lf 855787287454646328) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 1062953972912341048) (lf 77978150488493595035746308)) (node (lf 1044931881915957384) (lf 1080950779503951900) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 9150634525732254580904) (lf 882808890453426236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 105564055535644) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 1080980466318344220) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 116011094343740) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192074417) (lf 9002776801278559600660) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671562903) (lf 900822190994817082) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930791) (lf 7084324435803647606824) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 1062937482117349384) (lf 1777815) (lf 1777815)) (node (lf 16443613373) (lf 936856485370658884) (lf 16443613373) (lf 16443613373))) (node (node (lf 303139) (lf 7822176175558769311768) (lf 303139) (lf 303139)) (node (lf 4362575931) (lf 927836086473424940) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 1098959682335047700) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 8707655929791062081578) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3424633) (lf 8781695117560772362300) (lf 1089541)) (node (lf 26941055131685) (lf 900814488306286620) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 8855392020763685584954) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722466349) (lf 1099008060846669932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5301723147) (lf 107212987285534) (lf 5301723147) (lf 5301723147)) (node (lf 4362477609) (lf 7379472335485979164702) (lf 4362477609) (lf 4362477609)) (node (lf 1071971074416623758) (lf 950356289404665892) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577880243) (lf 1062930883168108564) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929301) (lf 1080969474624847936) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220062870) (lf 7379535391378320605224) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368585) (lf 765686707202113544) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 6567833613938326896676) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 83567984361496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244527) (lf 102259682132014) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443580645) (lf 792723703766319140) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 8707718980185845383210) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 107215269134371) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 864791188308672540) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 9150539929242110165056) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 9002812826777043746830) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219401) (lf 900827139132686376) (lf 5436219401) (lf 5436219401)) (node (lf 7717969971) (lf 7822239229252087496734) (lf 7717969971) (lf 7717969971)) (node (lf 131955422773448) (lf 666609719791747080) (lf 131955422773448) (lf 131955422773448)) (node (lf 8121147447) (lf 90170691354660) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550660251) (lf 1117005970372755534) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023577) (lf 9150666016837537234984) (lf 66524816023577) (lf 66524816023577)) (node (lf 614427) (lf 8560136001704948105224) (lf 614427) (lf 614427)) (node (lf 3473689) (lf 855774093315080228) (lf 3473689) (lf 3473689))) (node (node (lf 31338833174565) (lf 8855274908481676066840) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228309039) (lf 113254932774958) (lf 4228309039) (lf 4228309039)) (node (lf 15638257863) (lf 846770197829746730) (lf 15638257863) (lf 15638257863)) (node (lf 3539273) (lf 1098975073886732336) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1677795333) (lf 900827138058944536) (lf 1677795333) (lf 1677795333)) (node (lf 8707709976289488437388) (lf 927847081589604380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262138234951729288) (lf 9150666037728258162766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856913457) (lf 1062937482922655764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190542357) (lf 136352529055790) (lf 46731190542357) (lf 46731190542357)) (node (lf 3422855189) (lf 7600959365160463040542) (lf 3422855189) (lf 3422855189)) (node (lf 1098997070630109380) (lf 6936615357632695353352) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1121531563521933528) (lf 96767761121328) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551816850382935736334) (lf 1116976278524887064) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916399648939) (lf 837764093791649836) (lf 103916399648939) (lf 103916399648939)) (node (lf 1704096) (lf 936826797214531598) (lf 1704096) (lf 1704096)) (node (lf 3195173) (lf 6936741474914936373286) (lf 3195173) (lf 3195173))) (node (node (lf 57728186064937) (lf 7822347312344609701912) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738222010417) (lf 7600923349557583544374) (lf 35738222010417) (lf 35738222010417)) (node (lf 108807751488355205487591464) (lf 1071953477733564464) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473749) (lf 7010609522600271380530) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1099008059235991608) (lf 1335429)) (node (lf 25841543503883) (lf 837761893560287260) (lf 25841543503883) (lf 25841543503883)) (node (lf 1613893) (lf 7822284280641524072506) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1071960074803331132) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 10939367452) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 756691601904173086) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551566) (lf 129751768203347) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507057660081) (lf 7010555462912068419604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282224791) (lf 954870335869190202) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855638) (lf 7822194198753371848744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023623) (lf 6493992579054663139336) (lf 2023623) (lf 2023623)) (node (lf 16376496316) (lf 747687701855387684) (lf 16376496316) (lf 16376496316))) (node (node (lf 1351843) (lf 6715389545532692463640) (lf 1351843) (lf 1351843)) (node (lf 33539064438813) (lf 7822347323339725979692) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 96767761809456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522869) (lf 7010564482205951082538) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 8560172060188781084734) (lf 4630814725)) (node (lf 59926403964965) (lf 1080958476085461020) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217785703672605851654) (lf 7600959383852160712768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 765699907113009166) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301985295) (lf 900827138461597726) (lf 5301985295) (lf 5301985295)) (node (lf 91882494649641645491191848) (lf 8855211861385427648542) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843434573) (lf 1071972720797663268) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131093) (lf 8560136008302017871892) (lf 8121131093) (lf 8121131093))) (node (node (lf 972865490711134356) (lf 109964249628744) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35737953558553) (lf 864783492532666408) (lf 35737953558553) (lf 35737953558553)) (node (lf 2040025) (lf 6936768480020026228744) (lf 2040025) (lf 2040025)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 1116976278525034520) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211743) (lf 1116994970222805038) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676933) (lf 855774098549620772) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 801737494453698608) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 878288798956634136) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 954863182198259740) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485861384) (lf 7822347338732888768584) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080995317913796814) (lf 7231979438893234110478) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149538950479886) (lf 878307491996762156) (lf 149538950479886) (lf 149538950479886)) (node (lf 837769598262853778) (lf 7379535385880762466334) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 792710509358350344) (lf 1745107) (lf 1745107)) (node (lf 16712130803) (lf 765703206855852070) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025429) (lf 711652306021744664) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638710399027) (lf 927836086473179180) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056403) (lf 7674701293364533772296) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 1098968476816965668) (lf 3391773) (lf 3391773))) (node (node (lf 26940786663433) (lf 7600923333064909127704) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405471) (lf 954876376337989678) (lf 106115691405471) (lf 106115691405471)) (node (lf 16577781927) (lf 1044928581434409002) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 8781496952580097933360) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134926082057) (lf 954870333587488792) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060971) (lf 109956263641116) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 74772361183240) (lf 5302231115) (lf 5302231115)) (node (lf 7584194665) (lf 6567779561946705330196) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108257235077) (lf 900827140072210486) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094107669) (lf 954849988058906654) (lf 4094107669) (lf 4094107669)) (node (lf 729159) (lf 6936642379230459625480) (lf 729159) (lf 729159)) (node (lf 136905708339416) (lf 97867272749106) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 105014032031895) (lf 6715326495137909162008) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911276715) (lf 9150422824656682041388) (lf 105015911276715) (lf 105015911276715)) (node (lf 843843) (lf 738671712144752660) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 846767993437749286) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402149) (lf 9150539907251877609496) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238779568176) (lf 900819986133090358) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 136904835915977) (lf 855781795131015218) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473751) (lf 7231979458684443410482) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 9002866895261339729980) (lf 1335431)) (node (lf 102815948431499) (lf 927833887449874460) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412128261) (lf 7822320309438543102010) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726091) (lf 1071961174314958910) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 116561319460892) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 7379454321087469649950) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858300559) (lf 950352989795991572) (lf 114912858300559) (lf 114912858300559)) (node (lf 8892402629997261095088) (lf 6936777493816350752788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 31337759301653) (lf 900825489529700416) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642841239) (lf 837761893560336424) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 6494001586253917896712) (lf 1777753) (lf 1777753)) (node (lf 991345) (lf 6567806592340562624548) (lf 991345) (lf 991345))) (node (node (lf 1351717) (lf 774702703892070424) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 9150539918246993887276) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 107762878087236) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 855777391849963562) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 9003074085033454960744) (lf 13221568645)) (node (lf 59927477755949) (lf 105557411610652) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893165191) (lf 927847081589702720) (lf 13893165191) (lf 13893165191)) (node (lf 15906676909) (lf 6936723447322287325198) (lf 15906676909) (lf 15906676909))) (node (node (lf 927828394254614662) (lf 954870333990141982) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607913) (lf 864777994169073694) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843418185) (lf 1098994318964588586) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712114405) (lf 9002866873271107174420) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 1117002671837872200) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 9150449844055423057960) (lf 4362543145) (lf 4362543145)) (node (lf 16711884953) (lf 6936777487219280986120) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 9002803831672416895012) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120682653817520134) (lf 819738700165857304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 954868679756480558) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 1062939681409040420) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 8781451916583824146480) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 107212584632344) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 900822184887795740) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 9150666034429723279432) (lf 128107132035269) (lf 128107132035269)) (node (lf 131957436235982) (lf 747685509006147604) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10134659219) (lf 954870334929666092) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 9150422816960100646942) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 882782501905924104) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 846768000148668454) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279072875734867994) (lf 819738698689249304) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 94902964506261946789871642) (lf 6863008545114027376684) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 137453047988378) (lf 8707800026287440527368) (lf 137453047988378) (lf 137453047988378)) (node (lf 3522845) (lf 8707709969688055742500) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241161) (lf 900803493458673688) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144299327646) (lf 1117024657037197358) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57731139051561) (lf 801737500090843184) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408207) (lf 9003056039848619868208) (lf 3408207) (lf 3408207)))) (node (node (node (lf 110512261243017) (lf 92369915805724) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637904994319) (lf 1117002666804314140) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551710789) (lf 10738565203) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194609) (lf 8707601874500905631764) (lf 7584194609) (lf 7584194609))) (node (node (lf 116558232961156) (lf 954870335600754742) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852204053) (lf 8855364983772758523934) (lf 7852204053) (lf 7852204053)) (node (lf 679959) (lf 738678308946083848) (lf 679959) (lf 679959)) (node (lf 2056435) (lf 103364830920760) (lf 2056435) (lf 2056435))) (node (node (lf 855771900802187406) (lf 8855148807692109463576) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 102816351084699) (lf 7822284272944942678060) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 81373256155156) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 8707709970787567370278) (lf 3326247) (lf 3326247))) (node (node (lf 97318121808009) (lf 86864505847836) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557105825) (lf 927841584031563830) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835899561) (lf 104463000387640) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539291) (lf 9003056040948131495986) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 8560226102284798001212) (lf 1597579)) (node (lf 1053936882281627786) (lf 94561087356956) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111478853765) (lf 954865381221695546) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 1062963870664851536) (lf 16040943787) (lf 16040943787))) (node (node (lf 11543879818) (lf 136352529055772) (lf 11543879818) (lf 11543879818)) (node (lf 35737416605737) (lf 774706000413687838) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717199) (lf 90170691575844) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 9002812830075578630164) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988180) (lf 927847087293972544) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 855784546461073558) (lf 1116985074618056744) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 7674593206973476683784) (lf 8120901705) (lf 8120901705)) (node (lf 211114286514240) (lf 7674611236765148987428) (lf 211114286514240) (lf 211114286514240))) (node (node (lf 125905692598437) (lf 9150359763266782461976) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 954863182198259758) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 130852622270574) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 7674692304856976687146) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 116553870065692) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 7822347334334842257472) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 792711603501269006) (lf 7584210991) (lf 7584210991))) (node (node (lf 927828394254614662) (lf 774711505823563816) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564863656) (lf 6863008537417445982238) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14027448521) (lf 950363986791481392) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004498644) (lf 747687708834709540) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959660571) (lf 131954482479180) (lf 3959660571) (lf 3959660571)) (node (lf 8120639529) (lf 1116985074618302504) (lf 8120639529) (lf 8120639529)) (node (lf 761883) (lf 936823494652919816) (lf 761883) (lf 761883)) (node (lf 3522833) (lf 8707664933691781955620) (lf 3522833) (lf 3522833))) (node (node (lf 1035920284480454790) (lf 7084387477402337886232) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 34638576082975) (lf 927851479636181038) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449927719) (lf 846767998806491174) (lf 7449927719) (lf 7449927719)) (node (lf 3375433) (lf 936845484885475376) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208417415) (lf 864774695634100248) (lf 11208417415) (lf 11208417415)) (node (lf 6936768500368374268044) (lf 1080966172666970140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 1117009263874179148) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584211053) (lf 87970862792724) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013756563) (lf 109964249595950) (lf 12013756563) (lf 12013756563)) (node (lf 7852204083) (lf 7822284265248361283614) (lf 7852204083) (lf 7852204083)) (node (lf 102762089264516544363790356) (lf 1098955284020101128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131065) (lf 882798996190953514) (lf 8121131065) (lf 8121131065))) (node (node (lf 1288046537603203086) (lf 83567984214040) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 94905178115550791936065562) (lf 7600878308063751618604) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564335777) (lf 792711609138413582) (lf 14564335777) (lf 14564335777)) (node (lf 3473695) (lf 9002866882067200196644) (lf 3473695) (lf 3473695))) (node (node (lf 31338833158153) (lf 9150485864056349065240) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 8855274924974350483510) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 882802293383659568) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539279) (lf 1044932977064607794) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7379454317793297612932) (lf 100066497314844) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 136347495530524) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531386436) (lf 116010423255090) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192107241) (lf 6494019607249497178132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080579607) (lf 1080971125167358006) (lf 2080579607) (lf 2080579607)) (node (lf 7852040213) (lf 9150666011339979096094) (lf 7852040213) (lf 7852040213)) (node (lf 12618104419557378146326) (lf 87970057486344) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16846250171) (lf 134151156957240) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805829785) (lf 6715371531134182948888) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029082) (lf 7600959372857044434988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 936830095749414932) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 6936768498711723900970) (lf 3326251) (lf 3326251))) (node (node (lf 792726454291169416) (lf 900806791724777500) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115624206496) (lf 7822347328837284118582) (lf 106115624206496) (lf 106115624206496)) (node (lf 136904835670185) (lf 129751768203320) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309923) (lf 1062952873400696888) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 1106053) (lf 3260777) (lf 1098982770468175928) (lf 1106053)) (node (lf 1044931881915941000) (lf 1116979577059786780) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1614019) (lf 7379562422871689527354) (lf 1614019) (lf 1614019)) (node (lf 9150666052579047833768) (lf 936852085981970492) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403029131) (lf 107215269134364) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 1117009263874179100) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197556239) (lf 107761535443012) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191877809) (lf 6567833605142233874452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282175639) (lf 900827140340645946) (lf 12282175639) (lf 12282175639)) (node (lf 34638307680295) (lf 7379472340983537303592) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 1098966279136378888) (lf 1728711) (lf 1728711)) (node (lf 16779215084) (lf 1071964474192019524) (lf 16779215084) (lf 16779215084))) (node (node (lf 319523) (lf 8855193843688383250456) (lf 319523) (lf 319523)) (node (lf 35738222026781) (lf 954857684640301100) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 90170692042788) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 9002803834970951778346) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8781713131959281877052) (lf 1409359877)) (node (lf 33538393350187) (lf 94563100622876) (lf 33538393350187) (lf 33538393350187)) (node (lf 1026937276495052932) (lf 9150539925943575281722) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429734148749317144620) (lf 1099009160358297710) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301723143) (lf 878304192522305566) (lf 5301723143) (lf 5301723143)) (node (lf 62126769446953) (lf 774706002426953758) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071970524325265550) (lf 950357388916310052) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846315699) (lf 1071938082557067284) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954912905) (lf 1080971125838446656) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543159) (lf 7822257249148155150376) (lf 4362543159) (lf 4362543159)) (node (lf 16711885013) (lf 7010528434717234380808) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 792723698129174564) (lf 3326211) (lf 3326211))) (node (node (lf 1026913085091496068) (lf 927825091356901400) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356244511) (lf 927843783054671918) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241477) (lf 801730903021076516) (lf 15638241477) (lf 15638241477)) (node (lf 3408193) (lf 9002866885365735079978) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 136352529055779) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125925) (lf 900819985864507420) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877828) (lf 9150666030031676768320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110620845065368920025317422) (lf 846754799298215950) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 149536802717704) (lf 864785690750451747) (lf 149536802717704) (lf 149536802717704)) (node (lf 63225610002451) (lf 8855256897381701435422) (lf 63225610002451) (lf 63225610002451)) (node (lf 696403) (lf 87970326577160) (lf 696403) (lf 696403)) (node (lf 974963) (lf 846766900637040676) (lf 974963) (lf 974963))) (node (node (lf 12550627475) (lf 1080980471888609364) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 819749693805674540) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007643) (lf 8707709954294892953608) (lf 1007643) (lf 1007643)) (node (lf 3490073) (lf 1044925280483213348) (lf 3490073) (lf 3490073))) (node (node (lf 22542605918217) (lf 9150422813661565763608) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309023) (lf 116553870311470) (lf 4228309023) (lf 4228309023)) (node (lf 15638257831) (lf 855777397084504106) (lf 15638257831) (lf 15638257831)) (node (lf 3375437) (lf 7674692308155511570480) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2751668233) (lf 107212584878104) (lf 2751668233) (lf 2751668233)) (node (lf 26941189349415) (lf 954868679756480540) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 9150666041026793046100) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584211025) (lf 1098966279941685268) (lf 7584211025) (lf 7584211025))) (node (node (lf 5704458261) (lf 864791194952532022) (lf 5704458261) (lf 5704458261)) (node (lf 7852154917) (lf 7822320294045380313118) (lf 7852154917) (lf 7852154917)) (node (lf 972894631594852500) (lf 7010402333927667777544) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905708437736) (lf 846773497706807344) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88521357615247) (lf 6198817661073102192664) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399648923) (lf 7600896322462261133356) (lf 103916399648923) (lf 103916399648923)) (node (lf 14497218720) (lf 1062927586781134862) (lf 14497218720) (lf 14497218720)) (node (lf 3227941) (lf 792724797640802342) (lf 3227941) (lf 3227941))) (node (node (lf 57727649128457) (lf 8855364980474223640600) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362575929) (lf 7822284278442500816950) (lf 4362575929) (lf 4362575929)) (node (lf 108807751488355205353373736) (lf 1098975075497836592) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3539285) (lf 8707709977384637136946) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1099009158747635768) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 864783491727163420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734412161093) (lf 8855301948771138011194) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960491) (lf 1098981672567603260) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 13086851100) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622125) (lf 6715371534432717832222) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920481182758518798) (lf 129756533194860) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132506789224625) (lf 8707655917696434176020) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159239) (lf 1080966176089964602) (lf 12282159239) (lf 12282159239)) (node (lf 93696104703966975552176150) (lf 8855211866882985787432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630359) (lf 6936714436824497684488) (lf 1630359) (lf 1630359)) (node (lf 1007727) (lf 7010510435711887654948) (lf 1007727) (lf 1007727))) (node (node (lf 1368227) (lf 6862963498122637312024) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 8855364991469339918380) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 10738565176) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 8707664936990316838954) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 8560226103384309628990) (lf 9463472261)) (node (lf 59927477723179) (lf 1116987273641295900) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893181639) (lf 7822320312737077985344) (lf 13893181639) (lf 13893181639)) (node (lf 16175177957) (lf 792721504877281294) (lf 16175177957) (lf 16175177957))) (node (node (lf 43433863667727) (lf 107212987531294) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751766697) (lf 9150359766565317345310) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465229) (lf 1098994318561935396) (lf 5436465229) (lf 5436465229)) (node (lf 13724918087124272316500) (lf 8707709960891962720276) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 972861642219094152) (lf 927851487487967304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023607) (lf 7600923341861002149928) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777817) (lf 7010555456314998652936) (lf 1777817) (lf 1777817)) (node (lf 3211529) (lf 8560081973902582349860) (lf 3211529) (lf 3211529))) (node (node (lf 88858040197222780681601030) (lf 6863008534118911098904) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 900825483422728238) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 882795696313892900) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 6936777509209513541680) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 878294296514854936) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 1080963973643681820) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 9150512912042392404040) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957436268774) (lf 7674701296663068655630) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1225023082331226120) (lf 94568939356204) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1089973376620322978) (lf 837756397210255390) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728707) (lf 76974941208584) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 792724804620124198) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279055281468424212) (lf 756688302966538264) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 34638710399019) (lf 954857684640055340) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056395) (lf 8560145008904202862600) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 7010609514903689986084) (lf 3440925) (lf 3440925))) (node (node (lf 57727649128487) (lf 7822284261949826400280) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372703) (lf 1117005965339246638) (lf 106115691372703) (lf 106115691372703)) (node (lf 15503777959) (lf 1062942979943923754) (lf 15503777959) (lf 15503777959)) (node (lf 3490125) (lf 8560145030894435418160) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869319544422404) (lf 1080971123154092056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34637904994343) (lf 927851479636181020) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772278987) (lf 950373879711924232) (lf 15772278987) (lf 15772278987)) (node (lf 62129722695761) (lf 738671706507608084) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83572884127876) (lf 100066497495094) (lf 83572884127876) (lf 83572884127876)) (node (lf 7852236857) (lf 1080950779504328734) (lf 7852236857) (lf 7852236857)) (node (lf 974937) (lf 7231790284410349322248) (lf 974937) (lf 974937)) (node (lf 136905574121688) (lf 846774597218435122) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 105014032031887) (lf 6862900447727854010392) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911276699) (lf 7379562415175108132908) (lf 105015911276699) (lf 105015911276699)) (node (lf 106994141370981130044981282) (lf 765693309909024788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 855775192826708006) (lf 3211559) (lf 3211559))) (node (node (lf 97318121824393) (lf 9150666008041444212760) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421873) (lf 7600959378354602573878) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835915945) (lf 1062947377990434866) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539287) (lf 8560145031993947045938) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 7674728343549600366652) (lf 1597575)) (node (lf 129205167038635) (lf 954855485616750620) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681079912863791333380) (lf 8855337977568157040698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 1098982772079231038) (lf 15906726059) (lf 15906726059))) (node (node (lf 94567463469188) (lf 131952334995484) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288719401) (lf 756691603917439006) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 950356288330924052) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919390896) (lf 7010564470111323176980) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 31337759285257) (lf 900827140743299136) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 864783491727212584) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 747672308692598792) (lf 5973385289) (lf 5973385289)) (node (lf 991297) (lf 765702100364902436) (lf 991297) (lf 991297))) (node (node (lf 3020234789) (lf 7600833261072361553944) (lf 3020234789) (lf 3020234789)) (node (lf 11658630518499585654812) (lf 9150666019036560490540) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7852630117) (lf 114359947853904) (lf 7852630117) (lf 7852630117)) (node (lf 3211577) (lf 1044928579018096682) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723173) (lf 109955994992668) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503777927) (lf 954868679756578880) (lf 15503777927) (lf 15503777927)) (node (lf 1080994218402152620) (lf 7010510423617259749390) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113259295359110) (lf 1080953531370700830) (lf 113259295359110) (lf 113259295359110)) (node (lf 105564995944616) (lf 954849988058660894) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436448841) (lf 950357389721616432) (lf 5436448841) (lf 5436448841)) (node (lf 16712114389) (lf 9003056024455457079316) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080612379) (lf 113262784528460) (lf 2080612379) (lf 2080612379)) (node (lf 4362543129) (lf 7822320299542938452008) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 7674647250169005228040) (lf 761939) (lf 761939)) (node (lf 3408145) (lf 801730897383931940) (lf 3408145) (lf 3408145))) (node (node (lf 127005875314855) (lf 7822239225953552613400) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148527) (lf 1080969471201902638) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041038983332) (lf 1071946880663797796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 9002812845468741419056) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 878301993096364056) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 102259682131996) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 954876376337989708) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344877774) (lf 765699907515662356) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403094675) (lf 1116999921515298860) (lf 10403094675) (lf 10403094675)) (node (lf 4094107699) (lf 7379562407478526738462) (lf 4094107699) (lf 4094107699)) (node (lf 48933972254741) (lf 936825697434468360) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117028513516142774) (lf 1098969579281874982) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10478164998020038606868) (lf 837753097467166744) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558541550665770) (lf 7084369473998944649260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 9002947931467330224136) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 8781496945983028166692) (lf 3359007) (lf 3359007))) (node (node (lf 31339370061861) (lf 7600959361861928157208) (lf 31339370061861) (lf 31339370061861)) (node (lf 105565935583390) (lf 7379535399074901999670) (lf 105565935583390) (lf 105565935583390)) (node (lf 66528037642313) (lf 96766418944048) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440975) (lf 9003074054247129382960) (lf 3440975) (lf 3440975)))) (node (node (node (lf 756688309476966532) (lf 107213658325020) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61027123601455) (lf 113254932774940) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928820162629) (lf 116009483730980) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161873) (lf 8781388850795878055956) (lf 7584161873) (lf 7584161873))) (node (node (lf 116558434312324) (lf 1080963973643681827) (lf 116558434312324) (lf 116558434312324)) (node (lf 4093943829) (lf 9150512888952648220702) (lf 4093943829) (lf 4093943829)) (node (lf 974919) (lf 747685508200841224) (lf 974919) (lf 974919)) (node (lf 2056427) (lf 107762877497400) (lf 2056427) (lf 2056427))) (node (node (lf 855771900802154638) (lf 9150296712871999160344) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 138001260109995) (lf 8855301941074556616748) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 846758103201841172) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 8781496947082539794470) (lf 3162411) (lf 3162411))) (node (node (lf 128104984289445) (lf 819741997224149020) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115624304816) (lf 954863182198439990) (lf 106115624304816) (lf 106115624304816)) (node (lf 136905372803273) (lf 107761535320120) (lf 136905372803273) (lf 136905372803273)) (node (lf 3318163) (lf 8781713126461723738162) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335443) (lf 3195253) (lf 8707800054874742849596) (lf 1335443)) (node (lf 8633913990596238000266) (lf 819749693805658140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1026937276696404162) (lf 1116994970222952506) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846250155) (lf 1098992667683881040) (lf 16846250155) (lf 16846250155))) (node (node (lf 94567463469188) (lf 878294296917508126) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288703017) (lf 6715389548831227346974) (lf 3288703017) (lf 3288703017)) (node (lf 1071971074416656582) (lf 10738098232) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852679219) (lf 846758097833099284) (lf 7852679219) (lf 7852679219))) (node (node (lf 84628054252196339615170568) (lf 927848738507571264) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107989974220161190) (lf 6863008542915004121128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 8560036922513145774088) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 8560054952304818077732) (lf 3162371) (lf 3162371))) (node (node (lf 125905424130181) (lf 837753097467314200) (lf 125905424130181) (lf 125905424130181)) (node (lf 105565801365676) (lf 1080963973643681838) (lf 105565801365676) (lf 105565801365676)) (node (lf 7852564517) (lf 134151157153908) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 8560136020396645777450) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3211649) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 131948911902748) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 8855365002464456196160) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856700463) (lf 6936768483318561112078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3288457225) (lf 878296496611885096) (lf 3288457225) (lf 3288457225)) (node (lf 1466419) (lf 7084369466302363254814) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 1062965522482430002) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 765702107344224292) (lf 2023543) (lf 2023543))) (node (node (lf 3959676955) (lf 136352529055820) (lf 3959676955) (lf 3959676955)) (node (lf 8120639513) (lf 7822347321140702724136) (lf 8120639513) (lf 8120639513)) (node (lf 680011) (lf 1044909887320424456) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 8781451909986754379812) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981061849222) (lf 7379535382582227583000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228341807) (lf 954873077803057198) (lf 4228341807) (lf 4228341807)) (node (lf 6912794663) (lf 792727002301202474) (lf 6912794663) (lf 6912794663)) (node (lf 3408201) (lf 1044931877552980016) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13356032135) (lf 864780748853870616) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 1116994970222805020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 1117024657037197388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856946257) (lf 846764700808478740) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 113262784528430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094058533) (lf 8855301933377975222302) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632852) (lf 720654014831771656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 1044928582776586282) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1288063580369010710) (lf 927825091356753944) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105016045559987) (lf 7822239236948668891180) (lf 105016045559987) (lf 105016045559987)) (node (lf 1769680) (lf 78074721271822) (lf 1769680) (lf 1769680)) (node (lf 3490079) (lf 9003056033251550101540) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999397) (lf 954846689524023320) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592317) (lf 9150422830154240180278) (lf 4362592317) (lf 4362592317)) (node (lf 108807751488355205487820840) (lf 936845488912203824) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375445) (lf 1062947375842525234) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900812294652502150) (lf 107214597963804) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026049810471) (lf 954876376337989660) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504266) (lf 9395920952) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507192107217) (lf 765693304271880212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691192343) (lf 1116999922186387510) (lf 3691192343) (lf 3691192343)) (node (lf 11363716799950965997588) (lf 774711497971826728) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1777875) (lf 846764700003172360) (lf 1777875) (lf 1777875)) (node (lf 16846332141) (lf 1044938478381236284) (lf 16846332141) (lf 16846332141))) (node (node (lf 12953329823) (lf 6862945483724127797272) (lf 12953329823) (lf 12953329823)) (node (lf 9224227824150619963546) (lf 7822320301741961707564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 1044916486806503444) (lf 1892547) (lf 1892547)) (node (lf 3375405) (lf 7010555475006696325162) (lf 3375405) (lf 3375405))) (node (node (lf 1044931881915957412) (lf 86866519113756) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 106115489988768) (lf 8855364996966898057270) (lf 106115489988768) (lf 106115489988768)) (node (lf 9150666052579048063176) (lf 130851279847480) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342691) (lf 1071960072789655608) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 1138821) (lf 3309929) (lf 1071984262045827128) (lf 1138821)) (node (lf 1400875) (lf 774711497837576220) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 864793388137316410) (lf 1630403) (lf 1630403)) (node (lf 9150666052578913616040) (lf 1044938477039059004) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476770955) (lf 109962102112284) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585063) (lf 1117024657037197340) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920481182758551622) (lf 116012436521040) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057856721) (lf 792714902036152340) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 107214866579514) (lf 12282159251) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 774711499985092648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635)) (node (lf 16779215036) (lf 1099005863165591656) (lf 16779215036) (lf 16779215036))) (node (node (lf 352291) (lf 9150341748868272947224) (lf 352291) (lf 352291)) (node (lf 4094124077) (lf 1080958476085723180) (lf 4094124077) (lf 4094124077)) (node (lf 1990851) (lf 91270203670566) (lf 1990851) (lf 1990851)) (node (lf 3309873) (lf 801734195918815274) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 9003074060844199149628) (lf 2483101701)) (node (lf 59926672416811) (lf 927836086473162780) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 738678309348737038) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154370575) (lf 864780749256523806) (lf 3154370575) (lf 3154370575)) (node (lf 7583703081) (lf 7600833264370896437278) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 116009483042852) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 1098959680723943444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720660063086346376) (lf 1116998271643877440) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825655833) (lf 9150422822457658785832) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 7674611221371986198536) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 6936768495413189017636) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 954846689523777560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592315) (lf 954865381221548078) (lf 4362592315) (lf 4362592315)) (node (lf 15638241445) (lf 90169349177380) (lf 15638241445) (lf 15638241445)) (node (lf 3440961) (lf 9003056036550084984874) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 89620398440472) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059277) (lf 100060658843676) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135164195684672269221896) (lf 954873077803089992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507192090831) (lf 855761998687174670) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 149538950201352) (lf 864785697394393132) (lf 149538950201352) (lf 149538950201352)) (node (lf 102816619585683) (lf 9150404802561591132190) (lf 102816619585683) (lf 102816619585683)) (node (lf 942163) (lf 738667313829806088) (lf 942163) (lf 942163)) (node (lf 7986896951) (lf 1062939682751217700) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627467) (lf 1117009268907638868) (lf 12550627467) (lf 12550627467)) (node (lf 94300641436780481776779288) (lf 900814488306303020) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 12765696388744587329562) (lf 8781496930589865377800) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3522841) (lf 1062939679261130788) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241189) (lf 7379562404179991855128) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228243487) (lf 131948912148526) (lf 4228243487) (lf 4228243487)) (node (lf 16040911047) (lf 882798994848776234) (lf 16040911047) (lf 16040911047)) (node (lf 3391821) (lf 8560136023695180660784) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899151881) (lf 927848735823216664) (lf 4899151881) (lf 4899151881)) (node (lf 34637904994347) (lf 1080969471201902620) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443753096) (lf 76974941429768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584210993) (lf 6272631656766815633428) (lf 7584210993) (lf 7584210993))) (node (node (lf 5704491029) (lf 878307492667850806) (lf 5704491029) (lf 5704491029)) (node (lf 7852154901) (lf 8855337962174994251806) (lf 7852154901) (lf 7852154901)) (node (lf 1098997070630109332) (lf 7674485120582419595272) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905708437720) (lf 1044931881311469616) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 105014166282395) (lf 6346391613663047041048) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399583387) (lf 7822257251347178405932) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 1071934786035892238) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 6936768496512700645414) (lf 3309861) (lf 3309861))) (node (node (lf 97318121824421) (lf 9150512885654113337368) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362575921) (lf 8855301946572114755638) (lf 4362575921) (lf 4362575921)) (node (lf 136905372803303) (lf 97865930571826) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359063) (lf 8781496953679609561138) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 8707718990081450033212) (lf 1138823)) (node (lf 90068884532267570048622626) (lf 900812289282998300) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 55530505183301) (lf 9150449853951027707962) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040960235) (lf 1044939576550686782) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 113262784528412) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 6862945487022662680606) (lf 3288719405) (lf 3288719405)) (node (lf 12322920480632667160590) (lf 134154579705972) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1085498367919587536) (lf 9002803822876323872788) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6715326495144419672198) (lf 1080971125435793466) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 9150359772062875484200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 8560027915313891016712) (lf 2023575) (lf 2023575)) (node (lf 909375) (lf 8560036937906308562980) (lf 909375) (lf 909375))) (node (node (lf 1400995) (lf 7084324427007554584600) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 9150512896649229615148) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 103364831576124) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 9002812842170206535722) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 9003056047545201262654) (lf 10000343173)) (node (lf 33538393350181) (lf 100059182383132) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503794375) (lf 8855337980866691924032) (lf 15503794375) (lf 15503794375)) (node (lf 132507057823917) (lf 846764700405825550) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955787) (lf 927848736225869854) (lf 113810124955787) (lf 113810124955787)) (node (lf 132503030833321) (lf 819741997224280094) (lf 132503030833321) (lf 132503030833321)) (node (lf 5436465225) (lf 116009885696042) (lf 5436465225) (lf 5436465225)) (node (lf 16712114419) (lf 9002857866071852417044) (lf 16712114419) (lf 16712114419))) (node (node (lf 972865490711134344) (lf 954873085252239432) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772715033) (lf 7822284270745919422504) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 7674638242969750470664) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 8707655926492527198244) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952419553314) (lf 7084369463003828371480) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356146207) (lf 105558217064494) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443547845) (lf 936838891842437156) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 7010564485504485965872) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 774708756306296856) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 1116992771199516700) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 8855392028460266979400) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080995317913796814) (lf 8781505941087655018510) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149538950479880) (lf 107213927055404) (lf 149538950479880) (lf 149538950479880)) (node (lf 1089971177395601554) (lf 7822257243650597011486) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 846753704886894600) (lf 1990867) (lf 1990867)) (node (lf 16712130743) (lf 801732003874881574) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279072873654468628) (lf 774702701744455704) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 33539064487979) (lf 1080958476085477420) (lf 33539064487979) (lf 33539064487979)) (node (lf 1663131) (lf 8560172030501967134728) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 7674692301558441803812) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174537) (lf 8855301930079440338968) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015911309471) (lf 1080980466318344238) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266164902) (lf 1071950179198681130) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539277) (lf 8707718983484380266544) (lf 3539277) (lf 3539277)))) (node (node (node (lf 92919001325703) (lf 1116999920173121560) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189316623) (lf 954873077803057180) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 81373256376340) (lf 13893197963) (lf 13893197963)) (node (lf 62129722695729) (lf 6936714443421567451156) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954846693886673028) (lf 107214598144054) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825508373) (lf 1116979577060163614) (lf 3825508373) (lf 3825508373)) (node (lf 729111) (lf 7674512142180183867400) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 1044932980823097394) (lf 2056315) (lf 2056315))) (node (node (lf 720663361889681550) (lf 7600770210677578252312) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015911211163) (lf 864785691555921964) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892581) (lf 792714907673296916) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 1044926379994841126) (lf 3227943) (lf 3227943))) (node (node (lf 128104984289447) (lf 756691601501437980) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421857) (lf 7822320307239519846454) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803301) (lf 1098976175009464370) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359067) (lf 8707718984583891894322) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 8560172059089269456956) (lf 1204363)) (node (lf 837764100167843978) (lf 1080956277062172700) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115941660810297348) (lf 9150485882748046737466) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846282987) (lf 936856484028481604) (lf 16846282987) (lf 16846282987))) (node (node (lf 9463480452) (lf 131954482479132) (lf 9463480452) (lf 9463480452)) (node (lf 4362477615) (lf 8855193846986918133790) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967695) (lf 116008409301012) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367650955440) (lf 8707664924895688933396) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10330428896601853558792) (lf 105564055633984) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015642742935) (lf 927833887449923624) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 6936723444023752441864) (lf 8120901717) (lf 8120901717)) (node (lf 925761) (lf 6936741473815424745508) (lf 925761) (lf 925761))) (node (node (lf 88255274378863047984037892) (lf 7822194189957278826520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559227) (lf 837769590141796398) (lf 12953559227) (lf 12953559227)) (node (lf 7315693637) (lf 127554087387240) (lf 7315693637) (lf 7315693637)) (node (lf 3227961) (lf 1062942977796014122) (lf 3227961) (lf 3227961)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 11068316686594672508964) (lf 5100650524) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8486430125394151096454) (lf 1080969471202000960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 6936741461720796839950) (lf 1957999) (lf 1957999))) (node (node (lf 113260302033034) (lf 1080971123556745246) (lf 113260302033034) (lf 113260302033034)) (node (lf 131954281685164) (lf 1080950779504082974) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965261) (lf 116010288349232) (lf 7583965261) (lf 7583965261)) (node (lf 136905641205973) (lf 9003074038853966594068) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946378259) (lf 116559171977292) (lf 1946378259) (lf 1946378259)) (node (lf 8120705081) (lf 9150485872852442087464) (lf 8120705081) (lf 8120705081)) (node (lf 761931) (lf 846751500763332616) (lf 761931) (lf 761931)) (node (lf 3440913) (lf 6936777502612443775012) (lf 3440913) (lf 3440913))) (node (node (lf 127005875298439) (lf 8855256894083166552088) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 1116998268757737518) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449944167) (lf 1098968478428069924) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 846773490995888176) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 837759151089598488) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 927843783054671900) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1117005965339246668) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974385) (lf 792721505279934484) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 102265520603182) (lf 12013707411) (lf 12013707411)) (node (lf 3825623077) (lf 864777994974527518) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 1062926487001071624) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 792727003643379754) (lf 2039929) (lf 2039929))) (node (node (lf 1279072875734867988) (lf 864774695634042904) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 94905178124558541550665754) (lf 7379517379178834346028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 87970460827662) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 9002857874867945439268) (lf 3408159) (lf 3408159))) (node (node (lf 26940786647049) (lf 7822320290746845429784) (lf 26940786647049) (lf 26940786647049)) (node (lf 105565935550622) (lf 837769591349788726) (lf 105565935550622) (lf 105565935550622)) (node (lf 66528037642281) (lf 846773496364630064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457359) (lf 846774590507515954) (lf 3457359) (lf 3457359)))) (node (node (node (lf 900803497552822404) (lf 10939121692) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 116553870311452) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 116009886384170) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161841) (lf 9002749779680795328532) (lf 7584161841) (lf 7584161841))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1237015) (lf 1237015)) (node (lf 7852236837) (lf 8855392005370522796062) (lf 7852236837) (lf 7852236837)) (node (lf 581655) (lf 765699906710355976) (lf 581655) (lf 581655)) (node (lf 2056379) (lf 127554087092280) (lf 2056379) (lf 2056379))) (node (node (lf 855771350710796430) (lf 6346436649659320827928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7010609527555859234970) (lf 9150449846254446313516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 855765302456598548) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 6567833617236861780010) (lf 3195179) (lf 3195179))) (node (node (lf 128104447385737) (lf 837756396002066460) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115624304800) (lf 1080963973643862070) (lf 106115624304800) (lf 106115624304800)) (node (lf 136905372803241) (lf 114358605185080) (lf 136905372803241) (lf 136905372803241)) (node (lf 3514795) (lf 9003074055346641010738) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 8781587031169715273788) (lf 1597587)) (node (lf 1053944578863022218) (lf 837764092583575580) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 954873085387358340) (lf 7822347331036307374138) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15772246187) (lf 1062977064804384872) (lf 15772246187) (lf 15772246187))) (node (node (lf 11543879812) (lf 774708756708950046) (lf 11543879812) (lf 11543879812)) (node (lf 4362477613) (lf 6862963501421172195358) (lf 4362477613) (lf 4362477613)) (node (lf 936862535504150670) (lf 104464342736958) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846332147) (lf 855765297222058004) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560988168) (lf 954868685058244672) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974220161174) (lf 8855256902879259574312) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 6494019600652427411464) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 8707628904894762926116) (lf 3187075) (lf 3187075))) (node (node (lf 774711505958748292) (lf 864774695634190360) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1564735) (lf 864793387331960878) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 747687707492532260) (lf 6778560549) (lf 6778560549)) (node (lf 3178813) (lf 8707709972986590625834) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221798021) (lf 3244417) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 136347495284764) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120437257) (lf 9150512907644345892928) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 7010555459613533536270) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435940873) (lf 864783498371137576) (lf 5435940873) (lf 5435940873)) (node (lf 3959873587) (lf 7379517371482252951582) (lf 3959873587) (lf 3959873587)) (node (lf 16174948559) (lf 1062965523153518652) (lf 16174948559) (lf 16174948559)) (node (lf 8121147507) (lf 792723705108496420) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671579283) (lf 954876383787122766) (lf 10671579283) (lf 10671579283)) (node (lf 35737953443865) (lf 8855392010868080934952) (lf 35737953443865) (lf 35737953443865)) (node (lf 679963) (lf 7231970428395444469768) (lf 679963) (lf 679963)) (node (lf 3408153) (lf 9002812838871671652388) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 837753098675372056) (lf 1384489) (lf 1384489)) (node (lf 4228341791) (lf 1080973869248479278) (lf 4228341791) (lf 4228341791)) (node (lf 16040927463) (lf 801734201555959850) (lf 16040927463) (lf 16040927463)) (node (lf 3424585) (lf 1062946276330897456) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1122313) (lf 864774695835664408) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 900825483422728220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 8855392031758801862734) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584211049) (lf 882793497827508244) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 116561319460910) (lf 1220629) (lf 1220629)) (node (lf 4094058517) (lf 9150449838557864919070) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771093) (lf 6493893499862860808200) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121032761) (lf 1098971778305130538) (lf 8121032761) (lf 8121032761))) (node (node (lf 1288063580369010702) (lf 954846689523630104) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 105016045559979) (lf 7084387488397454164012) (lf 105016045559979) (lf 105016045559979)) (node (lf 14497218720) (lf 846754804666957838) (lf 14497218720) (lf 14497218720)) (node (lf 3522847) (lf 9003074047650059616292) (lf 3522847) (lf 3522847))) (node (node (lf 57727112224777) (lf 1080947480969445400) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356228145) (lf 7379562420672666271798) (lf 35738356228145) (lf 35738356228145)) (node (lf 108807456308923179341512744) (lf 1044931879969292336) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391829) (lf 1071954575231483954) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900812294652502148) (lf 102265520603164) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34637770743823) (lf 1080977167783411740) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124504285802504260) (lf 14161117240) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507192107185) (lf 7010528441314304147476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691241495) (lf 864793393975787578) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 6715389554328785485864) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 882793497022201864) (lf 1777863) (lf 1777863)) (node (lf 16846332093) (lf 1062952876890751036) (lf 16846332093) (lf 16846332093))) (node (node (lf 12953329817) (lf 7084306412609045069848) (lf 12953329817) (lf 12953329817)) (node (lf 9224218816401005428890) (lf 8855337969871575646252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892515) (lf 1062930885316018196) (lf 1892515) (lf 1892515)) (node (lf 3457325) (lf 7674638261661448142890) (lf 3457325) (lf 3457325))) (node (node (lf 8560081976655523119240) (lf 927828389891653660) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1597507) (lf 8855392018564662329398) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063144) (lf 134149814779960) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178857) (lf 1098981670956531768) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p29537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ae0028096a12f1854043824904390a1e18185bb050d027e04885528137026c003809ea12b14bc28850918b92186c84b81bca113185410c50878d461b9a1f1c19107c542160c890b3043d4206306828301020842838c5c503de0dd2832c0d70597064416550518b7e193281dc08104f608426aac58105a3064416842878306070c14381ae9aa7023410d47b38fea1eca6a8c3730ec134ee01a80ec9a4f19646934d358802135c20b4d278c121892376c0d7007a138407946e58dca14043764803903e200a677c147028a0082673c5a7214531b63bc872120fd202e30786348e3b1c7400147fd8b6e1e1633185dc8e8f062c81d47298e521d1a3bac05d0a211dbe2df8600884b101421243118c4a0aac188880c87bf062c01b8253033d0dd602b81ba862320ac3c2420f8b6206860c581a0834f0c44107834903160dd469d83df1a6a1dac6aa82f3034d1dae0c59084834f33bc01d80d7034e15cc168471f831642021f1c0d721250dd61f18d3506ea42c21f1c31107c6083c693834f21610f8e1208d4106ea0f8c69a437586ea035c38f43758622083c1a4818b217d0dce414876a8623062c0c381891a4e34d41888d3b0ede066c1208d4105d60bb46778d5501ae424c3508213042a0dac1ba837318d91dbe69d81891a6a061c693818b210e33bc01d80d7034e15cc2d882d11aaa0d8c1768d408623061c69387fd215a339c6aa420f8316083c188822121550c46107818b062216b40d081a504aa00ec6a0871fa16e33ba188c20f03161dbc10787fd1aaa42b46738d271aa616548328d2f031615cc2d38d510cde33541298d4105c20be469a8cef20a240e440583110e3e1dd485a4d1b831600fc2d981a499cf090468d47fd831616c43b7d09103491c86390876e8e4f15b439387fc87bf062c16c82db19de0f7c6aa420f841e34d40c58d3b05aa0b6416d8d4119de355401d85b1215e069a1f1cd3b03160b5416c82db1a8233bc6aa824107bf00ec2d881a6841f4194697818b212a33bc01d80d707c640f40d385730b4e16b42d8903905a235446a98d550cde0f7c844820f0622086c838808d1a9609cc6735089844e08cc8448d26841f06fc15587830e3e1dd41078d2706c6346e85e8d40841f182c10743dfa12a33bc0c5803b07c6069c2b985b11aaa035c16890651a5e42f46a0835d1a960f7c69d43e39a76346c84a8cef03160f8c81c86a11aaa0bb41cc8d4087c70f8c12b8cd4a1871844309855287c7430c6939065062242d43ba871f0f06346c11081bf1a5e354c1f18d4106ba352c1ef90c487c7354c11081bf20ca34bc1f190c58ce60aaa85ac22121690c4669383111a5d346e84a8cef01ae062c8498d551a760bb485843119a36099c1888d4aa187425467780d7031609046a090c3217f424c85f50c3848235040cd836b06ea0dcc109821518da1a8485f50c185561dac4148782a17f355485ec2ed1a7531b60c5903901ae00ec63681b7217710242a941b78b1600840db858b00421b4c0868322a17310d401050b785d634ea859c01704260b42843c18b210d425684a90b31a7542d61078cd50c16095c6a950b385d642c66a090af84a6335284acd3b05e635540c590aea0cb062c84a8d3b20ca33bc1798d55215f16c484881a68eef1db44158776a15b062c855d091033d42a630a821aa14f062c00381a6a14b16c4850c18b21411e7e84c879ea147062c0d350a1806e069a841c18b2105427e202803f0b66108284ec405007e16cc212509b8316169c0d0509990521dd2832c03b212a34ec0c58c6d034e16cc2d88d5505b634d406b80f301da149c8325097801e086a84ac24d19a9424e35082d0a12300dc66a508f831600fc2d981a2a11b00dc04c480f901e1d9640f8764a117187c049821ca10f421c69d508986c63502843c2eb05b20bcc6a08d351aaa0d8c842c5b10d420b4400481a6a1070d74840c2cb059a00242b981a6a0ff061c025827b036141f6399907b90621d5205cc5ab0e0902de05b800f017141e657d80a918c541de35086baa00f1b6436d90069a5b011c2dc81b09a4b30c419a89da9a2334b46888d1f04da3492696cd2d1a32099c6894d2d84f209946964a938bfa07d42d082608c0f181c5498ae90bae2b9a3e0c81b0f81346e68d8d2f04ca349a303c6071532175454b46078bb2176c57d46058c0e15bc302507585520a5c4d45073899614842884d0f839a070468744578a561582226c457089a1442327c61b0c9d41c60c8836b05a2160410c506f8c3a086a37dc6170c9518661bf84678df61be42c5446188ce13fc23045e5814e179230bc6190c2e154a4b7c531025917964b480ab12dd178e41687de8acf17942b385e2a0db155c26d906b829e41a63f088250e99419e2358478a0cb062c0d380f30b62138a831c6cd0d96418637a858aa0bf05fc4fc505d8a52416e25d855ca0b310b482bc4bb093d194e30d821e8ca3194c2bc8650a0ab047c829c75510621cf21bcc75d0fee20e2098c13b07120d5a093c1310a06049a1b3c367012208721bbc3790aa20dda828c60b0c49413e2db860d0c8941362d185fca09704d482050498c5618cc2c55047828605c2822c3250742410e15f830aa0830eac81f465d8cc21974810503f81fe0572044c0850112154a81ec5850ae240ee01d81a6a073035c16750378306065a81ac035012d) (ReplayFast.packedGroup 6 0x40fa3c8c0fb068a1e42090c31d02422a8487d852b0aba0e3c151914722a61c5c5555153894e44b45518aa500d245462ac80cf02ae453e8648734a28f037c0739146a29b15640ab50fb82422ab4550831d0e32259c0c085610ac60a8c032852921f601f415d8cf88e332ab4550831d0a5a157415190fb0e322aaa87dc4a7225a12fc5518aa700d243d43e180cf0e771eb439d50a9822e448439b47d18fa212223ecc8310fa10486090831d0666048415a831d05461f62463c06500d22642273c18f2151048618e84e716ee115c0bd898f0672139c5bb845702f6263c18e80650a56231c46581430dee43ec8a68704822f04842778116a29b1b9c37285070d9a1b2c2d085530c26162a87dc6a90d6a2dcc07084c50aae146487d812089cf0c748a4898f0dee03841a2851f0e26139c5ba8827225a1fdc5b6874500d60482273c6c111961c4c5ba912d16da176c37086a90d561c145b9862d0996148427384e3007a10828a5c6c10e261c1c5ba86a9225a1b842ed8b6ca29305ec89a5147854a2aa28a2c5450a7205428a1c70f1f81450689087a6854b132c152513f898a145c07386ab0aae1372897c4ad019543d62ed851b00d210a425784489033206c40c50e98a06143c37350df8d9a179c3714b0f8a221b8c2fa8436961b1aa435a90df16e52c1e20c84e2960b038486b42a58d6a139a149c2a505262d3a544c7a3140f0e3c1f549778a3244ba3ecc09b1ba91e46070811a8ebb1e4c3c887f7104a1f6441a848b0a821c4218ec31d21d2281c0be8a89026a05fc4bb80fb0eba2c3c28f8713161a44b40708b0500ce2c1c585c1190ab22c0e87a87409603042c0a1817695fb04ec1c480e102a10fe60748020863b0c741c08a0707f22c0409d875d161e1584289852116160cb607385570d56433a18ecb0307ee0cb45818afd079a2a243ae8b0f0e262c340538561225a14b42b18b0500fa25dc25f8067016e337218dc31b0a1e0c721fccb03065a0f243ae8b0f0e262c3437b83970ac61c2434583f882570414293812a96072c0c3ae8b0f226a25dc1a185610a522c1403e806719f544f624b80b69043178c410513b827a0c2c1ab878f8f1e44e6416879aa26f131420684d88f1b20c43c651358a5a15823f3c8310fce13ea899c52709cd44b6260911d8a521572825c2dd1d851eae3d687aa95ff20dc3ebc81b0fad0cb657f8a07225a0cb40be8a8902fe25dc3ae8b0f0662147c07f813520954426033811ea097038408d873d10621d5481f83c115f90cb68258aff0eba2c3c581832d0a5214b4582807d12ee0ad488480671a51412e57f8b03140e44cc544904b0eb6206c3eb875d161e1c6488e8b0ca2672bfc3ae8b0f16060cb4896817b12ee1d745878719161a1574260809b160a01f4898c067199944be071811aa0871b0c1949042a25b281c3ae8b0f15fe158428985290a5a14845828977161603f419884c50aae038c08d873f105a1f7c26d840d160d43a63ae8b0f0e2a2c0a869c2bf0261418626785529613171430048bd8112008245dc6cf0dcd1d7622b90d320c214ac37386cf15fe281c0be8a89026a0f1481f875d0fee20e436586cd0d7a1b948748977117622f42ae911716021bc4388912b161a196c31c8b0909762c1403e86010136019c2d08cd6a25717bc0a0858aa22f0e5c88b51298eaa20c43a4814ea24f019c08c41418c4e1bd4382413f879a04fc0278174827f0f348738141027e0082874d0e920c1411e1e590468ebf1eb43af51259de63c041788ec4a0c32c0c86986e5117622f438b8b0d0a5617bc2f3855d0dce1a1c36590610e09448e4128790a24320943a0511f8d9a1b2c2c5511d8aba129c25f84c1160e2c24582911b88d602a488cc4290911445e37b8706a22b1474033842918ce047c889c4fb0e7a20c43f3407f80fe0572888c4cb09cd443e26584e2a21b04ec1c28150a2170544862d0c90e7d414e09a80fb218a057203fd053023501f603e800500fd442614b8afca20f1744375510580ce111a881c0e7219d440607190cf898a433a87fc2bf0eba04c43fb879ca1fb0c9c18550e7879a042c0b850db82f61582869ca0721ce2c0c86d8a890d6a2c2c1c790d2a1af146426290d6a1f7435426e50e7a1ce281a87cc6cf21ef14bc2fa86eaa1cf439c22b482f906220ba873d0db15121ad458586a9026a155c26290e702fe25dc28c906b09b943d6412874d029d436e22b90db02fa2c0a86dc4570d6a2c2c3548a07071e436a879c3cf0216411a878c42d08c943be1d2813d02b943b60be8456a1d7019c66250e982fe115a873c52b0aae131406f80e312ee05fc09581270aca143c02f84a7160e1bac2e8845b160a145420684d921cb112c871c7df21c320b43de50df81ce137286ec0e702a11f8641287e0a1a70ecc86950db81ce155c262817b12ee146426e87e1104a1d340ab50d9905a20ca86bc4dd023643563ef882d0e7d434e2ab84c50d5204d407381510e961d3441688250eae1f840ae84ef09b943463ef882d0ead433e26e87e1104a1d340a850cd8d5e1acc2c550cb8fee1d72864c82d0e95431e09a904b218b054485fc75510621d2285ec5250dcd05060a08170832f00ac0cb50b788de41622e6c5ab0841172e2e685cb0a2142d630d864ca16700d404e50b18fee1d12857c5a10bfd42b62d08634848f063c04382470439)) (q (ReplayFast.packedGroup 6 0x1e2e3d6878a8ea31fdc3a84797903e1e5a3fcc82b10391ec641587b08ec720ac3b147f5905620323e5c81b0f951dfe40d877e8e73206c39c47b7904a1eda3f5c82510451e2641287888fd320b43f447c7905a1f1a3d0c8310fd51e6641887988e4b1e8439247f38f4220523f8c7a110111ed63d087b488571fd4215472f8fea1cba3f7c813108115b6414856c8e3b20a438e456d8ff215b23f6c7fb0ad9151e3f985468fd71fbc2a347e98fe2151a27dc7eb09f51ee63f684fa8f6f1fa427d442b8f6e10aa392c7b90855000e3928002836706140d9518586d608642c082172307005c16851738a6645ca840c1872101354e0c78d5286eb06341ba50778b6241da849c191212541be0c7906e8ca7063c32941a58316069220ec4050839108e20284228d4f133c3534367831e0d9a06ec4d101b9068e0c581a2833f062c0cf41bd831a06f210bc18f042d06ee0c681ba837306340dc44e9899613a2272c4cb09c911c62048470883f101420f4421880a108221bc407086d087e0c7821e8433063c10c421d831e087210dc18f04350b4e0c882d2859f064416742cd83220b3281cc19120712c061e78b00a12f063c84b5071831a41c2845c18f211544ae37386e521be1b2c8955181885e14428bfc15b22fb150c244517b8a5e17d437151798af617fa8bbc0fd061d2c1e26586b9160d45d617982fb1e81459e19780fd21ad45963de873f023213dc25c84488f9b1fdc3e6515b8d521b92870c42920ce111c87087c6a1b3169c30050cf820a04b25b2d0e30889208641086e096c7442c08b498d82f643ca40bc6e30e0a17443dfc6210cf11d1607d815c8e83155c071910c824326640718b9080d70a9418e8333063a0a9403581210e820e1414982bb0e891d0638b8b6886831bd4379858a80d70d04295806a8e3320943df406ba25a01aa2e9c3eb2282047a0a5c62d102d01ae2e9806b054a0e1418e812100fa0e7415188c7056a34aa035c2a50ba60c740908333131a2d84035855d094e12fc03e8b6516c6026c151855908d6319c66580cf0d0a1ccc39b873919b220c4412881b0e1e1c343f787410f52151c08b814b07d5174e152831d06660c7409082a50ba60e141d391490e311d161ce8fb68ba7174c2ae8135076612fc5b2874516c51c661ea839d1ff10d061528121063a0d0438c4811a21a452c1f543418a520d023a9c7ad0ea50d0629688110a420d0438a899b17022e4c0358b558aae038c08b90c522191c6689687188e9720b43a58afc8e330c741528719068201f404d87151336209e0328ccc902f189c2c54719863a04841528811027615748a484bf0e320e9441348118e2a2daa2e9d149153d0a9618e915b054a263c295855d094e174c5ba881109762dbc04d82bb16e215642358065054e033c665873508b620b46ef87c70cd611f2408c31d16da0a940908b5f102215645b74811931e01ac57e833901c21d563a69121022d174e8ad852b0aba129c152898f0dae04845af813b063a195c89684bf16da01f45b88b6f01361474035855908d6319c38d8841102620442e986f10a8d174e23584290fe21fbc41688310f7a1f4c3e28449090e11f42e98d26854b45945ba915b0a6604845af813b063a15748a48aa1054e459c5b680690eaa1b3c37386a90d6a2dcc1c482a50aae1454867475596be452455085330aba129c09d8b5521f61d5441888168f3743643cd5165a2b614cc18e855d2292459455050ff8de204ec87f90faa2e71b3c37551718de20ee486942a581be039c1528b72a2b7456c8b7cb7522bb1c4c5bb515b82422ddc8ae8b5f02761bc44c7831d225a2db4035834500fa45bc8ad84bf0f762dc45b7809b1062156423587ef18ce151a8b7c55d0a422dcc2ab80e31606045a8b6c82d0e96053a8aed14915420c748ae8b76a2d718843844a07881a112a2e6c7d90f75136e26284da89c711ac23e41218242056450387910b99106627184190c692a2607085570d56435a2e6c12102b2281c2e688ca86830d0419f899a8b9b148450381210b9a0ecc1c7871513362e4c070855720a5281e18e85cd02422a241498333076604d450387a310621d540af80a722d31c5c5a74a89876614b42ae84bf05460ccc09a8a8910621d540af9161814e02a45a5514ba1921e92413c715171e2e243a2c2a30152057c83e912e8b9b04840ac86f7063a17343a28b770f23060422b4745931e04d40ac851f0f221cfc3a2882d0fee1d2c413898f068a147c465852116e6155c071914b07020542465c1810ac11f7e21484488b9b048437b831d22c214b42ae916516ea0a9c465916716da1f7c28a8b7309961ad415284e30e0a03ac2e65167894e12ec5b78b710c7202a42358b0da25e458c24547df8a5a15748b28b75054e129c09a80690bb21f7c40b88310eaa43ec45d8b54902f1ccc06747df826a1aa435a8b73098a155c8818b0d07021f7c384882d0c421d5c3de88170cf2112438784f702b94596253912d097e2db45b88b6f00d202a4214846b018e12248b1c7d90e6545865bb831d22ba04828afc559029d4576296855d22ba1c4c5ba515d894e44b425f915b16da2dc45b787bb015210a43e8c46b10621f428add12d097e2db487a8b70a2b3149415251578a661b9a8aac6eb0b861442391c0030fea1c8a8a9c0fb023544ce2659132a28f019408f50fb878a) (ReplayFast.packedGroup 6 0x48960468020a4470f241fa5221827603f407185571606046a90fc5a10e15470614c80cc8e4f1c9c03080029073186c10d42a580e60a940be89f1129e28ac51480fb0a3244b45118067238228b43608839143e445c3548a2501ca155439148398a32131407d86f1144204f41df87570eb2432c3db8839084e10a43888a270c6e12fc24e84690fd21554512521d8d1615728e0d12d1446466425384bf144a289c20680a90852470290dd1b30919486607290d7864e435a90bc05f242b06a4101521381ca4846193811aa28f0d148a3520f810e086a906c78d0e79482e15983f4a41302b40ad520780d203328d4c3c723510a96039894f054a28a2503c6a9222d0a96152871314590a9628c817d13e203ec2959199094e281c50e86cf0dce1bac35485d101ca0a94511806721ca2892152c5190bf6289418e85550549281e8cc84a70a321b241e29207143e2884378875921961c6441c87110cbe18e451384bb144628940338a06a40f146488b86a916e946f61e091a9814e05828aec3bb02bd2dd607d80e5064e046c86b873d0a7641ec87d45cf8c6e173a5b9d07b14411fb63f687b30829263e054898f09152dc62fd86ea96df150c23e4b6d8152031a550c0a902b5288609e91a8854b01943914073854a14b42b082a50a5a05ec5508a21026a2dbc2ac807316ea45745b684b516e6349c25f8b7108d610a405484890fa643243e3814f237a419a5b9c2a516de45745b68a2102f62a8409a8b73240b1454902515d80e644b45ba407380e64572418c5ab084101ce0398b6d144201ac4188b730a2a01cc5b682a514422dbc0bd8aa1026a48145b94073854a14b42ae8a2100d62dbc25b855902f62a8409a84bb00e62dc423580a9240603dc27b896f0912037c8b687d2a40b1034073881aa40712dc23580a92403056c3ab875b0f8e1f5c23e865b091547fe09a90faa3fb04d40ae4437886e14428c8c0a9232147ee26c918908fd47e62aa9067231213628fbc40d1b2547d63d087c4a3e71d2483d87d923a7474c0ad51f1a0f6057a8f7c5af083947b63168420a3d7041409751e9885a12728f3c54108f9479623587a0a3c700e420f51e18152057a8efc4291081477629991db8bee1baa8ecc05703790c46321863f0621475e3108704a3ab17cc2c5450f8a1e04ba8e9c4f7091145ae8b5847ca3a30edc8e2c13d207d2dde36582cc931f150c0ad42a5931e0a945108b77238a44b45b685610ac6019c29084a7097e2dcc5b78b710aae473e20690e0a39b01440fe51cb8a5213042b24b7796ea2ddc25b8b6e96ef0a948c382a508ae2ddc8e28b75131e28845b980e323962db403385d521ca2dba8e5c2a50ab5472637b8708a38f03f419889768f0f109c3c351c5854a263c28f845716ed470e2058478a1cb10342aa90e509b546a61df8744a2ff1aa426e516f80721082696c0fb01520464464d12122fd23162fb86e48c2710a4054861322fd1c8e69684dc8c271c64224455b8a521582152c2a5037e263c46488c52352129c309865722de2db4033851d1442156c25f8b6f16e21564870840b081a10445b980e1221e1ad45bb833d022e1cfc3a190c90e72053c09b8722a383111c38c917ea37f03f419886c3233a31f488951bd8816037c27251bb89ee047a8b7c613098246a28b2c1b50da6173a3c3c05f08c51c8e06380cf014a028c05582ab0e461e1a8adc47d16bf1f2c3a74613a2de46a42ad82a50c262dcc8ac86b5221e00f437285fb0be61082309cb6f144215648d4855b131e038c8b286eb0a0e456c3a68157029e0e04099813b0c261bdc5af515b931e14643f0915b09b94596510898f01c614645b78b752352129c15285d10bf62db4033840d235a4592687cd0f022d46e628e840d01c6462c2a1881aa36f01dc8dac01101d946ce3eb875aa363039486b46138e121c1c2a985a90c2618d28d7c50b08c546a64c791af225a349c5b98a210136038c8d451afa33245ba8d6c55921921f1c0a7854308f1106e86a811680e301c420d845ea35713ec3e08448a3532dcc5b7898f16da019c25a840d19aa35ec70b802f083d469e2368647093946960178076a347005c076444b8896438e87184d8a2ff1d643ea917ea34313dc223449b8c2e126c238519f81fa0c9c08f519d81fa0cc408f40338066107a374c5a90dd1466e041809ca33314ac2ae519789fe15728cac0fb026a056a8c9c7010aa546460a7918fa17e056a8c6caff090d462e20684db08ee46263e587e296cb15542068b6509b5461e290856087a305bc0a183d0a2eb103472f51038ba21ba2880c5af084142462958564a11317240de506d8c421c2a414c55901c625dc2068828a0bf1c8c3f6503b8b4a1082696d0d50231349e290855c9a1f1b6c26e4a93807e16cc851484188d6121a418c6b5105b1494372910f222217cc415450b8a161baa415c03d084120a686a84da904b169420e42a5854a2882086c02f00661392029c10d00a61442411ca930c0910662658418903f155c881413f821604fa40ec5572201206e262906c85370be48ba429385360a4a0cbc59f032d20562c68d269027063c844480d830a40ea404c18f21211fee0e58d0e8fef074c69647ad82f6417a0d6c185035906c60c281b0835f06140d74211830e0842106c187041910562008414882f100420b44dd898a137226cc4c509b1))) (q (q (ReplayFast.packedGroup 6 0x7340f28d069a273d440ef81c71a253d469428d0a9e3b3c747ce8f5104463f1a78ecf81044a08bc78e4f819e5a08a47c04de99b4a36fc1148de8a56b38141148daea56738246e1822b1b514ac66e682291b6542be33d90aea55f059404580b0a55b006c006809ca5571b7c6f852a98712207a953c67f0c693e4616b8f90a54b0e4c43f52a382fe1582944c6ab25114a866c482291b094a7e01b819ea53b186c123529b9e86400c94cd0f71be54a5e11182271e6a3f7487b8de6a52b038c7435293811242ca05cc6b90172443a948cfd106a23ed2947cfab1f720d447bc528d867a147c070915325171cfc864814ca51344fc073878b8fca1e2c17e52879e423d7c1138f3286cf422c30d83670aa54a160e98f08a50707cc0cf4fb18c360862789cf1325063ec41118f3aa507089c1158f229eef005c0794f139f1a3ddc1188f12a503022493480949fe73fcc9408f3f05e639aa940c2f105de3a6a7f9cfe11d220bec79a4fdba5023fcc36d8fdaa5031b7c36c8fe0a4ff36941118dd2865b145c19648218d5620828ecc5ad034114ee01a80f282ab15640aa41578b9247620a6c14d0a76055a93ece0d0db2381a93dc03924f3020c04b527780ce49aa93ac087012d49ce40385dea44f489c20b430d807600fc2724189830a0624186453d8eb61f5c3ac80a908521edc29e8488a2db1d5c2ac916c8237147c08d52718a4249b6887926d222149be8248708a4db00f4076526b896a031a0bbc54f02ed49a601a803909c94636321842908d6463438850f7806e43da933c083016949962ef87f10ed11436281850d08c5498e1188f18a4c3160435d525f85be0c2a92ec6c9061505ce1e58172a4b709c43885259810e00b404b525788d6122a92ac40d1af1491e3188708a087410c92391d0a4a705141674b5381fa2d4a718c6431c61494607e80fb13e946ae21491aaa49f1f0427d48218a2e208426e4b058aae03f4582524d826a1d12821c0ff2085492e2c08634a49311c42a95247a1961e4a90dd21b02c547ee2aa840d23f5410e1db9042a48b10a46965243a4723792920c5030ac148ee91d9243248236f2921c223045e370a920c2291bad48ee6d1923b1b4148fe1118231045e3e7a91ec22904563f2291dc2251b5148e61118dd0a46f46442fe857b0d7548d601d8ab18b62428a557cab1155e0f1c1de8aba955f2abc1df8b9695630f0c1dc83c5156101fe07d807ea45f1bcc384522d8e2626da911c71313d134b60338d2c88b3155426e444f88b2113c288521f8b8617042885211896643928e7c5b10d7546e62aa847d231213728c8c5a3243d43de2d682572145435e07e811aa0d7103426d4b69800e086a5a9c0fb158d231e20691f88f1f12fc2b1467981fa0afc1dc86c922e21e3c18542a580e60a9433c88c7132e2e440be8aa9026a03ec8968b7d0a3a019c07081190e7a41ec3a283c716992c0e1cb92229317038490848c78cf20a94039855702fa2c0c4cc8967026a2d4c4c588c71336039c835913e96a744b44c88515098a03fc8ff86c90eae1d642f187b70852265425f9199227e266a463c52b24661b3c35490f70dd6264c4c885d10bee103425a8515063a231c2254b0380e605f415285570cf2038c28c8b69225a2d4c86b8b03155a2a8c03386ab09ba1f943949129867a045a5b0c6370d212c0e8969191246203ec09a851901c6155c354911722162c0c5b0510b81f628843ac86db224225da5a9d12d0a3205f488591b901f648c4354911722521b6c4bb873d20f628848ff8b52a21744b428c817d0aae466425384bf22162a8c5528aa700ce473a885d1990a32038c2ab813501f648c435486e50bee1a1c18e870b00ca0e048858118a3732a745568aa301fa0cc44148aa4a1af1464071852b24661b3c35490f70dd617442fb831d24622a945518065096a43925b4c0e302fa155c555813524621aa488b90d716d1463e1a280f580ca045a078c0f5001203c2894c0e30aae2ab45b5813521af44a45104b67a0f647fa2fac52f0bea11723dfc5c5037919e6152807302fa19e44cb8aa9026a03ec8c78b5d21ae1c4c5be8b930a3a12e4033852b0d9e1bac2e880e102321cf43a1907b103228843a28b67073e1c3c37b839707ea1c2414587bea31f05f455480fb21ae2df428e806723fe1d64890919ea1af04d4294855d170a12ec2ac9203171519e6039817d054a435c38985570cf2259c4cd813524661aa48dc84ef0a2a463c4c851b981ce48ba33cc55701c614648c88aad0a56466436786eb2466129c2e886a909ba1f8c3f288190ea62bf454f86f7072e0f2438483f50c420a2c33c8639154e12ec55291b91545464628c80e30aae03ec91886a9222e48cc5b5919114422e049168758a46714ac45d5231826a1464071922f8aae41ac26e522da242449a915c7a10e91435e2ab817d21ae262c4b380ff026a47fc3ab90c90f8e178c8c78991097214544c9840d02a6136423f83810d5241b28c5c515231548862068992a31f04d4294855d132612ec9018994a1af05f48c78a9d0aae038c86b8a9f0a320c9c910518f8a32038c2ab813501f648ac8c78b571607019c5818118a45704d40718557225243ea86bc0fd222e1aa486b518f81f604d4294855d0976053c8c78b5aa32304d4294855d097646445c7518f8152463a914c15d21a21372913c7b50005) (ReplayFast.packedGroup 6 0x1324208c41120bd470e23591c2a0ab03ec82a815aa75f103440d45378a6e054a9bed37d02bd4eb61ea831ea75712ec5fe51e1827a47829d4c057016147c69348096a3bf12a48ef4b5f88d62d7c23c47a3a3e21e8a9d3c46908f94e162059384a3e702a423591f302a52cfe2ed8b3ea2b7456c90844d9881a13629d2c73b0fc94e8e1948be6982b11ac9c74b23897630ba2ebcb230bae305226cc5170aaa13629d0c46b26fd4e7e3699180a72b02a42359394a73b0434096539b8b5610729ccc0a7015226929cbc4bf1a4d4e1e84f938708414e560b091b3271d11c630f8470a72712b48335391852e032a3c3c40b0f0d4e3e2568488a23712d488d538d8a4244429c5c529085a12ec22f5389896a033a9c3c5ab04b9441625a9104a70b037c98f53838a4249a49aa537986824de29c0c4bb18794dfe25b862308f94df683e80caa6f711ac05484ad1f1a056c27887e90ead43c62d085fc895712ac05690f0a6f31c2438386b120914dde23587d90f4213c44205375806e4cda9b9cfff05ea3d2a95fd2bf1e823f5c1718e9c8dab15f42c386d51a254dc62ba857d0bf94dbe90f85fca62315f4203858308124c429b6c10506454dae75982ef1eb54da60348982a6cf0ab41fe5365881a27029b1cf5108394d8601d81a4a6bf00ec99c535d81ae0b429adc6d30da241229acc5770b0a18d29abd235213e4c5a9aac52126a74444880931ea6a306ec02d831ea69f188c1508de0a69b024c10f524b8ae6492a9a5d08b0aa54d2630a821ca68f062c0c7825a88ff064416381b688f711ec29b847ea68b3edc16f8faaa68714042818320a077114c81d5341814e0a64065533f85620ff277cc0a90911398e02780749a073be473181151a05041e18d8323020e0b4299ec0fb15414cee2d485ab09d14ce62d690a28427084c1be53378b620692939c25d0dea3f1a215c42b24e547368e68204a66b0eec3a2533385921aea314c6290b1547368e6807691f7029c14780ca91ef23dc47d8020a66307b4997c05100f14cb61e389a8a4c315c49305287814e057a8f3c20906b110662918418a1e318f492b5033800a001c0584fd58a5212ec878429385260a7c18e4f8d88d602a40ad91b3091114e629c91e69f073cbc8ce8f82869b0d347d18fef069e403a1a6c34d1f3e0d2c7c6434d86a20d347f24fd3843a15c48514d13880e13342884d079a26176c6834f85a50e3e1411882231f513e167ea822b1f093e9e7e99033044e3e9a3c5c78b08b14cae6f284d71add4ca62b885790c05037608080dca64f47640d085b10e094c966bf8d6b046235ba991c191031a0c82232c46508be16942125241898a15543f448919122224c01050e390fa21ec0104445a1c6111291ed24102e9157e29484bb0abd2d960728b64a0d7155483552118ab2054a4c5c0fd1315451e28f9146a37b145490850e58a2a43925b2c51516c90c261798308a33b088c91e472581fe46f2038c52300e116be28f919c8807100c392442b880610aa1aac5af06a942be2df90ae9f3b021c7ce528380624a0a0cbc08d042d060e0c18196a64308fc409531f8a421392951c52d25452c1e2918b06a63b05fc8c3531b8aa6126e047849aa633050c0b751c180ce47027afcf5f26320bb417b8f46a6333fec81382f11ea53d7e8058f5f05d2409a98bc521221d4c56449888d211a2222989cff31d4e0b5c73b53118c9a1292698c1f30345347634585628ff7154438441e583ca34c43fd8f0f03ae347295ad2b51b914c3e15985f704052dce5b987dca61b0acc1fe530b83264acc11a92b086df0dbc2a9530985ae4c1e7df8f9704623de27dfc22304563efa982c515103d4c0e7e3825ca453155c91453018dee154a8f0c3bf23c14bfe6ea8dfb044e3702698c1e51a623cb40e28f688beb101420385f4a5e307d497852fd8a66133420386cf020a144297dc38902760542914c0e7026a48a27f3c38f1fcd431e20292b69ffb0e4c0a64fe781ce155c8634f559fce3d547a482dd1ff93d5616b82d51ea93f9e79e8fdf05d23f9a211c919081a24821aac4e108450d4e1aa854506a547562f691d4903b146440e4839811a20e297cc00503754bd610b8219000e4bd23fbc1850fed4bde0288074a5eb15c40d152f3810e085a978c5a7006e068a3a2c13d0e894bbe2d381f70062068a976c72f0ecd4bae2bc8634a5d31a2415d52e788b601e2972c0a917614b8e241904ea5c301440dd52df80a24b762e281ba962f18ec31c8b16951b0f1c1e18a8c86f30de438842ab8cc60aaa966c04725994b6e2e481baa5b30c0c0d752d7808e06ca96ac6570ca14b4e3068210a5a3198c2db85dea59f012c14492cc96272c4c1df8a8aa59b16ec0d852cb811a194a964c5df258f1fc43b952c58b920dd2184c2eb05de3d5a183c30909f20c1a03dc52f0a6601ea961c027206d4b0630a823f1aa54afe95f8e9105ea3cd295fc2df05ba39b233cc3270cf14af649c893700414aee35082cea4f300b493c52b985de0b647914f3ba5720bbc16c8f3aa5733d1c1718fdc81b3036418982cea56f149435a910ea50b1924218849c96db12b45b651fb89ba41a48af508d8a2a47ea374c5a10dd13f1e10c821f010e098a122c6150b5a091431a4f9d848642327c0c00b003202527a8c5ab0b5e1c2a689ca710bae283a683ca170baa283a0f2cd1303b2)) (q (ReplayFast.packedGroup 6 0x12fc04d80b722c2357250dc4b519a919b650d866d00e6407c5a8852b169a03f45a286cf2332129c8118b4700ce0cd407081170e861f048838448969b407c5a891990cda407c5a8852b094e408c5a3851d00ce425425f8b491696156488190e1233a2d3284ac66d2129467620592b6a20710a428e84c501c6155c39181190d521cf43a187e70f821af488187dea12b45a4039502380e644b48b4466d822219741ed817d054a2a6c50d8d2701f619b4811865d143605f454d813501f614740338b0b1691408e0708a1aa03f044432e853f07b605f41528a9b25b2286a336cb47225a12ec5a78b4b1aaa2d2229fc71500e514d607e898b01c20e3c39e873f0fce432429f853502a1197632e8b49226a26248c391cb169a2d1c28c8555081a19b45a89091097e019c8708b4a8cdb197489a940d1311197622b940b16a117fe30085ff0d9e425232cc66d0cba406c32c901c8cdb407c811866d20493c9e793923f233a3dea793cf271ea6089c78b52298a3203ec09a80e7283201fc1769228a6e70cbc032811c8537504414d93729e6b0bdc79a4fd785c23f827a0cf4105b60bc479b4f419e820b947eb545383ea426a677c0d720720f241684213804233bc1095451896a1034225521b885212bc054921aa1bb155c86e543d82f650f2a27c169016d4f7e012858f0882135c20b93df0bc1513601392d71aa240daa25c24b250551261b182d082e705f40b95319820605ec98c51ab8852147c8d587b90dbe1ca488454478d9e0c7aa22c0f30259479e09d838b23cd123e3ab875b0fd21f5c278848e8dd31ba431a544380ba06ea2e0c7070dca1b9c2e08340a7e71bdc1cc8708a67704349aa51118b421b923f6c4010fd931b6636880c8a474cec27491110a4645ba732ce651cba3c041798ef29ccb4fcc72d82ed1cc94fce17582f91df54da69b4806527e54da69b489d6a88311d421f8414a87f114c20e543d8a5a1592959c2210c693fa6007800700f13d5e7ab8fe925660bdc16e8e9a9eaf50f4a1f8f5705ce3cdaa1fc2df05f23cfaa1ece6b1cde0b8473b52b39fd23a4c1728eae9fd30bec17a82e31fd14ac695992b1045a3682108c7730ef600060d88001042150ee93d927908bd414e1d99052a1af0cac86b51098a3a442220dc41b20d550e63ec907b026a4f6a5afc559271a4c5c06f840b16be0532024c04900d950de217846288db11b425240d581aa0522a1ac18b031a07eaa19c08d043d50c610281fd00a206f2a17c0310b4e0692a16c4d1099603caa15c6a1059950a657f848c876f04f407f83b702c5509e2c685b9088619b42ef54258b221fdc20a87b10ed9507689f80e70fca1d4c0a6510b809e01dc00380b49b5350746d4444989de13dc2244b738a32155c8858b7327a14b6669384a70a3e04d4070833d22a601fc389870f0e7a2d3c4c7939716953ffe0e492d88c3b187410e4fe19ffe3cfc7f482e91fc13ffea128f5705ae3ffaa12c2d505ba3d2a9f5c3cd07ed128636686cb0b1643349f54433893a128421980b0a847012c13781b0a8433c947a281cd1e15507e73682e71e955076a0e941f045e3822a0fcde1283b08d41188dd69b5336cc6d182331b5110de2e58436861f1b24187541b8c3a0862a0cc0e120a5505e3ec907b23a53be627b8ef8961b11ac25680ab161950568b1912e87a30354076417582f6040c1e88174a38312e48e0520182c2057c27b84f90a8615142478aff0e21355623584ad0152156409a920082eb040c0bd81748483002400383630482355410e541388821052106c0810419504674e8ea705ee39b2a07c6b5222d4aa609d92a8a81b147c5a48561225a14845a3878f169a10345a5855500ce4382a05c713169d187e30f821aa813038c03f5351863615ec3689350a80f0e7c0af540591ca500e08286cf2645500619283ea931f1f6483d898ea40f0a8c903449b8a9e126a06ec14501b941ae28a906aa69b187c9a64b0fa1be2c3a8dfc51f237d47ee2ab91faa503132c940453d895e14f28c6c4a92319112e28a844a905314644144b758a322dd2391c5190e45438625490e0a7ff17ac37144f589ea1c429fdc52527f54ff62fd8462a7f71ad445d450b89fe142a9fcc0a9014e2f329d9c0a92766122a9fbc1ef05714fd636686eaa7e7019c59a53f18b4e1d1a9f7c5eb0dd511fe164847e966f019c59b42cf89a2133c16753ed802a006c20380b1093d4fae2f786e4a2fb1f6483d80a902c2057c27b917ca723029c9c853e9852a033285dc4cd21754f9e14f80caa6670494101437ba6660dea9f2c10527590b1e2ba85870d75037616380dca7c70a7c151831ca7c317e422e53df8f6220024c7c0a9131e13dc24653dd814e47028aec13d22b94186034844889b31aac26c44678b16119c83053db88d6474e05491d2a2bb029c8ae53d98e121c1c31686baa7af10c42884155872605529eac3c1026a40fa287c38918111406280850ea7a718e453153d181c61372544c0fb067a2a229e7c00b003a03b29e6d11109d2148c84f53cb867a0cec4bf53c98ae60b429e3c03b01e50d5601e8354a78b1fcc3b953c38076067a9b2d365137d475e35491d6a78303fc1d58160a77f08cc23e53bd826a038403f41cb83964b329ddc191031e0dda212cf5108494ee601d9336a76f10a42548446a76b00d407753b38fb61d7c0ad53b1898e) (ReplayFast.packedGroup 6 0x4cd61108031033d4a0e5848ebd04424a0a584c22b17ee36220f7c1ef16114b1e03680431c57466c71552279d8608ac76c472d8442083c91a85b115624284011803f006206fc1108d6917ce36646c98cc528a6079c2cb8d971b0e363422085b9008e0454036872d0e6247ee3d887f1082a188c2ef51f39b1e36241168d989d8f3af4763822d1d8942b634490aca35f08840d04d31806234c28a0d2c70bc142de72a8edf20b70bcc76c50578dba3b626cecd9d1df61b7c7834d9d8db61b6477b4bff97ee2ff45ff8bf120ae1c0c6ce505797ee2ff4601822117e216b43a38d6905e63632601cd89044636125ffcd8f044a36225fecd8b17ef088404d4bf18442026c5f3cd8b1b32089c6c445378e661cd4a0b90c90a6d2f6e03282a3022e2dc68a083ea969f20cc3ab83c72352467431d84f90a8a1c425a2c52f235d2c7e29786cf16e11c9e02b80b480c7018c393407180e241aa562c39b248d293603384af018d26de07f86c9078a2d1247cc429095e123247ac28f019d0a361c8828d07d5136e07184da890f456435a92b70e0a00f441840718fba1f648ef406180c2129c8cc807128aa300a1a1c55727a101c603084a7158901860388be7149a2d3c4db8bf700c2300c295838f01c20cd40a687490e9a1d3c86487d922421f2c3d2811700be019c0328bf1163e17ec7ea8bfd08d64f6c2058463084e4e3c24380bd0e1e0faa07cc543237101865a789b717b6019c5f8806100c601c45f38343149a2fdc82b88f911ea0e3c070941d029a2ffc3a4874d0e9e349c3ec878922421f2c25d82fd02362ff427b80f908d64f6c9c7859f0146489a5edc07117ce2d3c4db8343149a0e3c5cec0e10eab1d540a64ac5a0ae2d3c4db8a4d1a4e158c5ff817d24622b12038ca4d00e22f6c09d9057169e26dc5fb8b0b17fe416c3a4907b28322b1499a8b9ca0b729342ac8b4f15fa26da585c0e30a3247ea038ca4d169e26dca058ac5026a03ec5fb807117e2147403391f31615416629092110e9a448408c80df26764e0c6674071a8162b145fb8a4d169e26dc82b923117fe14840388b6d20b62ff25b6d4390e662db2038d40b158a4eac8f98b4f136e019458f805f17ee293482b923117fe416409a915f0e9250e45fe84bb216e4e2c2168071012e13846bd53ab949a2fdc2ac8b4f136e415c9188bff026a03ec050815b0eae1d6c86487c70e72457c06380df022a4c7c205927b20ce4eac6fb540b82fa411c2819456a3e72d3c4db80e1149946b60168077220b003c04b5057969e26dc82b806717e2017ca0a91f3158a1aa45fb8a4d026a2d3c4db905917fe038c28c881b28be102c3a4938b28722ff282cca4d0ab204d45a789b701f64c5c9c6840b01be46b48af87570e9e502c0ad87cb17fa028423c846920b1415ea0a8a4d23e62b1409a8b4f136e03ec354941317fe2fdc2ac9317271a102c06f91ad22be1d5c3de873f0e9e502c0ad81190f962ff4050851d08f244145f8846920ad504e5268135169e26dc07d80e30a32046439f90c92825505652691f3158a04d45a789b701f61aa4a0a941117fe038c28c81190e7e4324a2f5415949a04d45a789b701f602fc0ad87572192517ca0a8bfea8bf155c071814ea8bb0e64383545ba29e0532a2cc52928af05f42b051f38d5247cc96c8c032832515638a8be6a83305f48c352d9a62e4e3401e852125b21572a0ad38d01be504e8af8bf6a823129c6935105969e26dc213842d17e21474882540b8e9e1f2c5268bf727b715649c951f397fe47cc5f386a927b6300c2958b4f136e2934071855d094e502c19f86e5163e17442fd8bf100ce43945fb540b949a2d3c4db80e328162fc4033841b17ed502e295855d094e29345a789b701c612ec5fb8bfd281650361c7814ca8172d3c4db8a4d0e921d343ec912112ee13dc4208643173948ae2ab84c502761d04378922aa7b71aac5ff51f382fa115c3558c02969f47cc9ed8715169d4f6e0bd91f3149a0e3c56283b3026a14b438a855d1806129c9c88bff0aae039c86e87490e9a41ec8be87e102ba2ff427784bb09b62fdc2068bf0a72314b42ae86b5256e456407592d9a0761b92781d07b23f9365621c840d096a36548f18f02a50f12b49ed51f3a5462f9a8cec0a722d30f1c0af516186ee0df40a292baa20f3fdc83e9390a12b04d425691f2a04750e43a4501f88d647d48334ff7875e4a1a5a7c45718052d36072807e96970ef432186f10e212a761de83c7151d2a6e0c8818d063520362c89412800316ec306827d000115a61b9909920fe15a440641b183624b1c2ee49f188d6505424449678c624fca188c96713e20f6c8c38a9b01c22a749fd8aad067a1c4c69384a70a3e2aac896939715462a9c552806708d615648708117081e1cf439f87430fb21f1c3e0873923be11f487a8311019d2a7e8458615013e087254dc9f112ce2d2c4f8896715361bdc54f4a9b92ce0f6c15287070e121ad41938aad0a42349c389928115564e5c33e8aa71536190c6fe4a9f8cf22a7a5a5c679072e2a7a042c085012d2d2616b8ff6968f133c1684b458a7a058a4c4c29717a50a4e1498073053a0a84598466d811e02d232ec66d131214b42ae8b450cba05fc039817b1536129c1f483e1168e12fc8b44b47969645848be8733225e2d225a2c65d02fe01cc0bd8a9b0e2a1c5c5a88b4f2332)))) (q (q (q (ReplayFast.packedGroup 6 0x2c24019812699cf3bd48f7841d0b4a36720b1c0fb014e339c0b14e2b8dbe19dc5ca4e29861a2ac2713cd27054a158a6c8cb7f20ba2e3229ec53d2781361e883865c8a7b03fc29e477587ce44ba21bc775086d111628a840d095210a42224d5786562c1269ac0e300ce41ac9d280ce97cf04d40538be69a0b0f6c22b92a305020a9267ec7e120d51e6e36486f122e21e6c3884cfb8d4240e22f3c6cd0bce1baa67bd0c502310a0626592b70d6a456437290bd080a169401e93cf0d9a1b2c1e8858b06820a0267aceeb20963bca679c02f236d339e83e91c099bb149435a912a993710345124bfd89a611d25f8c32b01fa1d063a090c512ed2036014880c97cf0a649be4b7196e244220eccf6f03b23d9213dcf671c7a09ec7bd4b83881a4382584c03d083d2086072841a900f04d428c94089003432c8e847ed8036007c0a490ba8f6b12f48f447b3a2e204ec1c4879d0ea243723d7c0690d8d19be073866e8f471c4c5c347318e262dfa38ec71317211b1e2aa94508d8b4764107870a8d7f01945b1466f8aae2082188c3db054a05f418845958e2644b4515456d8f460faa08ed0d5023914d6032813d20a914065158b87171a13ee2ac909489ab019c88143ab8d9203fc1d583830de20afc89d407f826a01fa1a9c181230d0c1e86e874921921e343cc87a5060e0d4c13283ea891710a44f8447581ca03845144433852e10ae3218b0c882f483488444158a3a10a429a435d970e12fc5c142c581fe4e52140d0c30e0906c630792a6809305b40458433016d008e5848023009106862dc81d1009609ec0d84023804616cc5fb8d92804b0454012806c80472c240118048830f061c04080430e39008e0d0805f004619bc2ca822704420a047738d97006e2ac416287470ae60f7c0f3835d1dee3bbc16d8f0686bb035c81c935d01da0d74280936c858b088401b8ab11e0e3bdc1798e6085031884110828128a62f9a140c2211a6906860118595044e088416281a119f233149788d00834308849778bf71b2d0116293910e80472c240248023088219bc310822117e2512c04d8cc4804719bc2ca82271612008c0228ebf07be362a022c0230cde16541628221008a0f7c0cf944b03420014662856f0376361c13fc1d319cd011611083df04fe01146c8427f84f20a0413f8d871b364b146ab404587da0ad2011c59516120884022802300521ed420a87310b7206fc2cb822103e62ac467d848b1a0a41fc36e9140882b06fc2cb822704423afc67c8ab103d21afc7748ecd1dc61b742dc914120fd01162ca82271612088402285b9082a3afc6c58ecd006e07a45588ee31dd20bcc16d90a11cae3b842b980d720720c5407980ed0a4e04ba20ac0450b722c2411086c7058a079c7688d87006e2ac476a82f305b642847298ecf0ae6035c81c80f301da149c8f542c59612012611087b4808b06fc2cb8595044e2c2411084fb008a3afc6c586bf006e122c5588ee31dd21b749ef85e11dae395a022c4fb058a088402281e71b0e10ac7144045961213ec1628731037e165c2ca860b044e061c9138045082a1ecc40386df0bc101166c28e270106326c2cb8401044211d431190b30bbe39443ff8801100e04542b687b10e5e012420b806d01961b1426a80450fce1cca27dc1bf09f61654584822120fe38ac3d781e70f6b026c6c247af8136361a398c6c719ea079c67946c783da07cc75d44fb8b2e1db48fd8772858b06fc1628ce70b2a089c584822109f51afe1108ebf1b1638b4018919a858b06fc2ca860b044e061c5848221041609ec13e8279058a13ee2458bfd03e63614713802d2335122e1108cf3198a3374215c03723350b162cb8401008e0b143ff8801100e0dcc2b687b10e5e4b5c2639441101a105c03680fd0d8e188c239851901961ccc39c87d9091610ac27d42c5808e165c20085e10bbe509c311880d0fda1ebc3da86bf06e61c7439892d700da03f4162833101960c2c89187368cdf1654113822d161218841108ec723e63b9401b866f037e07cc0fa81e719fa3bf47698ce704f6466c7174ce78b7211040148597284a1fdc31192c88cdf1884584866f1d8d1cb6110819e8b2b3b645848ebd0c4208842ca872d1dbe067c01d82f31ca919be110929f23e516565848ebd0c421cb483681bf0cde3b6c2cb859508722c2475e8621044238ac39694532896079c76f8edd19ee3b2c36e85b90bc24f7c6c488011caa00dc6734e2b8c422fc2337cb091d7a16ce1108a928b2b2c2475e92830c422c2475e8e2b0b2a19bc0df81f51dba16340f38ecb0b7233dc2208ed904421cb476f85b30dba00ec2f08d891daf2004673c7b1258d19be5848ebd04424f0c5848ebd0442083c85b41b3808e16e40e981b28b67416c72a459596123af4310822117ce00dc0cf822116123af43108be7006e3b5c5588edf0b2a38ac67b81bf19ce1d1c2d385b31dba3b6c220866f258e1ecc40390570acd4b1e0148441082e134c07980172165339e5848ebd1c5633dc72a8ce72507427c76d4ce7804a06fc1108b091d7a18845f3803719ce1ed43988ed9022a4b1c2208edd1a6b169c8504ce7804a08845848ebd0c422f9c01b8ab11dbe165469a844119ce3b72715cb091d7a1884110803125de3b742c692831dae2f9c3378ab11dbe4cd40df81e91d963b642dc86dd0bba1ffc1b994231c55) (ReplayFast.packedGroup 6 0x369c1118dc08b9b10a4206846b276e173424448d382fa461c8e583cd08ae515c3c785130ac6129c46989511342268c4d389a50de204ec2aa840d098a407a4a7c7cb08f1234e4698a3f145e28d451b8a3b0d8228e407e8067081a1314214924f276d234e4698b9b17a21b045de8bcb01fa0cc40338c9d2355234e09d88d317822e645dd8bb9238e1bc423592410e7d234e0718067275e2f2423a8bc2903704ec28e840d1035234639e88cf8f1a1652466c29d1e49231e3f084dc8f7f07ec3df8204914320dc3eb91de913f4484717405380a6043403a48518d521c12427c06715591eee0e18fbc8f47430c38447318a2a4aa232ec6cf0a01184e36791da8b2b03f415f90fc8a0314ac8ed435d81422c02188c4ad16d9049e05482a91aaa13dc4f841138f8a11f2035c113024e44b4511811300d61c5403992a3024e44b4188918716fa2644071809b01e235a2188c06b0e2a01cc9518113024e44b44c88e2716f21c4c280831106ba288a093c11300d61c4c38a80732546389c28087311332156c093859506220d7607d84f0827f03ec6aa411380d61c5409f81110cba01cc713831101f6044c32b87a3026a03843098126822704fc07d81130f76289c09a80e10c260d723ddc13f01f6044c25f835d0f4604d438ec0e10c27457c8628e2e827f044c035813f0c261c54713465d8226197489a86130ac519768c38113087201ac2b187130cba1e3c04d835d171610340338cc50066364a32ec06b094e461c21c86d70f461c74071812700ce34d420690e51c56339a309c06b132a1c4c25f89988a7f019c28d80fb0c261b7c4644113885201ac28d81130a7e12bc03384470f761f6432e80ab0c8612323d1c06b0e2628aa29fc13f0a7e026c2358113085201ac28d894f0e2a1c4c2ac93db00e6266487087c500d21f6418e911b271e0acc18880bd1b1514fe09f8992822701ac2058113230e349c98f84a701be14fc38a807325460c443d18775129d1e8e089918700d61c5403992a30622102c98f80df1a4e129c28d92448a7f102c089931f01be349c8c3813f094e10a4035851b0e2a01cc0be89931a5a2a92089c13f0226326c514413f80d644d40bf853e8227044c9108996822710a403587a311a6234438a86c100e60a942b1809b170a129c03391bf18e636345b68cc523562d74554813f022600bc6b447a380ce01ac3d184a70ac61c5415247a380d611d607185570a3611d43ef86df0db2045c86a93d088eb1ef43e185e30e52343a093c7a300d7049c0358b89024e01ac23a817b133605f40398717172a44b45c080670a3a28b42ac84b50136213c8708b8f097e4e5c66a80331c2d213e0938475013601ac0bd899b02fa01cc38b8b95225a2e04033840b081a2e4c98f8cf3066a333223ac1272292049c03591871726266c28c84750e2e2e543c7855b171e2e045c48067100f15545c144758cba049c035899b230e2e4c23a8b951c4e156c5c084a7145a0a6469a8b8888eb049c035899b225a2e04093807300d62e248c38b930a32019c23a8503208e2dac516812700d604ec7164475824e01ac8c38b93081a15542b284bf21c22e3a090c6c907864632035c52b02424524a2b880708ea01ac19fc6b525b101ae0399199097e129c896884f063a01ac19f8a25144628a40328bfd0835213e295912d118a17dc35486eb0d9e2d5c5ad8b5916ba14744634807a33212fc253852b225a264c4c88851109e265466e912b132e1aa446644758a56515c039832b0242026c8a49199100e1ad407884751ae5201e89686e5118a1a3418e807d27c601946944121a1da01cc38b9149233228ac035882d0242201a416c6b5256e1b94229882c900f43b4039809b2292197415b829701e235ba093c807024e227c72a8aaa913f049c295912d15462a94450889f233244ac66e84a7097e1aa45548aa7119b103428a91f8824f14ac0938b7b0bce44b446788cd16f244ac66e86b3219a0d043548b850c4e14543848381144a04d440f4b7b824e39545c34aad866a2082280c5011b21049e093811108ae0a045564501a25a12fc5bd44f18ab204d423584ad1f1a2a849d984f10eae1c343f44127824e44b48cc84a7097614046824775826a408c8af45018e2e0ecc5c6917d01521ccc3ba8500955b06041ed82a4824f049c4c88a230ab246642538e5516fe12fc5bd80a928724254399912f25460f9c0394127896a2ab404d8e53026a39545c881271b0e01ca093c3db1d7605fc98e9091024e364c25f840d17153aee4ca84bf1a4e0a948484e558e2e34125c8c999026a4e449028b909ca7289c4a7845702fe01cc38b8a2b1c7b12fc8cc4aada2361f6c3af8aad1a0b34140394aad81520ecc90086430cb9201e55688071726461c69384a71c7a2e5489684bf17022e3c5c4911b01521f6c3af8e53133605fc5168073026a0ecc0af4e5380ce2db45164e3d900e2e4c693871700e64c744cd8a2d01f604d40708b891aaa457c5c7874d097644845c08e2f8a3a449a403cb89100e2e54269871700e64a8c152855b1702266c516840d0a3204d440dc0e31035201e71783b3225a2e045168557100e266c296855d1712129c25f840d171e4e4c8be87c49c5f28b403981351c5a4a8c4cd4e2d8a32038c8968b81275e2e22403c55701c60ecc82983e5100d232605484af085203ec4649108824f)) (q (ReplayFast.packedGroup 6 0x2ac4514345880a003420380150a5224fc2608aa280c70d1438a806305a613241a2456d815215b2264d12d0e2e2522263c405001a007c07684e480c70d1416982c70f86018c1ffc7151135018e4618715001a006c04b813b070a10a420283ff002a211449e846b0952156490890950de21d2445c8aa50fb21e849bb817b0912131c2648c8b190a190431f807710de028c2cb806318cd26de318806a9187188409d838511861c5449e48c388d612a4426c55922b51f0e1a282d30e2a24ca208c8c310990d1616982c7080a00342be8575002a24a420888c1146a26dc48a80790c06176c03490f51a9e1f0c39484050846461c98f817b01be21841a28116954701d422f4a359152104446082c7110a24641888069122a26de89689b68a6b147c1a2853494571b048c649f1a63e48d498b4411882226de49282d310871c4c4944411858e221409d86f1127e24542148885108610141ff800d0036246404b846b095a15644db931f01be457c3a487d926ee1e8424486410c7e131c2648c85014602942078410936f24642ac846b1242108c26289a1a3ea4f6a49fc405080e14a426093e0925b019c496852f122924b6202840700be019c9fe891491bb02ac9f448c380ce0194461448d81521bc4258848c911f23747f982db05ca507a2c3c06b26164ac227ac9a11b550ede7f083b71e6a3d021dbcfe105da3d021d2c405127d0b4e1d282c705a613d41db8a3511510ede97e88e7069210140ac813d01520edc3af92b7110a1fb449086ef098a155c2a3846b123113d695182d38a560e9427a82d310ce161ca2b88b28b0f0b1c27a83a505a6161c447846b069213142aa845702fa21c409d80e322be1d2455487a0923b1b24388488f8a56515c425458789ea0e94169852b28ae22b2169c8a90692219c4908861110a038c29589a511ce007c2c382d3001a03bc00d8097057e35c227ac2c709ea101495b813d02b20d243f686ef0e8220ec48e85590df520ee09e85550df51d06235813d154e21aa37dc0fb26f513d620292b7027a0b1c006801f0036005443292bd01f62a8444687570aae1d2a246c75f10761d6c3eb8639077e13d424643a5880a1d0455189f1027a0e9437d8855256e28ac43580f721de0e0c3ab90c921ba212237dc3a5154627c41638405001a007c00d801525fa4adc87188f3070a155c84a88ee874b0b1c55189f105fe04f41ed8349080a003400f801b002a223c95b83d3074a02a449d8941257a24ac28a89b6874b0d2400a801b0166007c0a483a5058e13342be86570df602a431c8e4e911f24b438b8897111e0e142ab9094925b04f41a49041125a2aa637787ec925b250409e87570eb624b43eb911a954f49043ab91e095471d041638717146a2a8a552c46b0ab2484404b874918e61e82551c86d1282219c424886510c621ac1c2813b242210343a787cb27b528d60bd845693e30b1c4f88a238e2e22da4f8c405128222b445588710ab20e1409d81530e9e1f2c9ed840d127f4adc4594741858e1d0449f488f880a4adc4a24741822214ac4d288670e8227c45118717112e223c0304a238e2e25124f8c52b134a03f438b80608e830444433852b134a25044a18741125e2fc4475474193e203f4195874093e323cc40d88ee8e8304ec1c2800d003e006c00a8741257a484486291089287003400f801b002a438c448888d111203f419585192212019c20687430f824eda4a0c4c10be924fe088893587b61e42496c40512564adc2359241125d2476202800d003e006c00a92b7112123c603385cc911f0cac3a04867880a003400f80ed263d203e37b880e858f0b1c48e88670e2e2502433c2c7123a219c38a894290cf44b4496888f10ce1014006801b002a4adc49f8935012e01dc20688af80ce334a447c2c7123a10144f888af111e1c544a192fd256e23c47f3893e93e314b40818d1313e223c43678943058e1c5448e49f182f614b408182ff08ae1b52407c14321750b1e511880f058e04441cb86f7080a00342c3801f0aea1c1c076931f0d7524260be93ea858f1014006801f058e27c449f42c7803e161c16882c7121123767f9931305b20b8c7a542c7901e134c16389430d56003400f8575111e03cc07383891d363a9c75782d70736428c73b480f901e23c451a810510ce43b445790c7127e223c2ab9229078e237251ac80f11e228ae367852b1a25289e0fb942e901f203c511d2a310cd203e863893f111e155c29582ff28ae22bc4079228934b1b3c4d249f1a63e4c7407649a58216344a4d1c13522da47f2407c3c511e118962a585108b3318242cc8625101e4b0a4d0cdd9044637124cdc6151aa526666d38dc1045637ea4cbc38b02a526560f593c28c5318bc31448d38d0a0ae2097c55b132a234c0978713177d2656469845728b22f02469c99511a604bc4cb92a313522f1c40d8a3c932f234c4ca845725461c4c4d58bc9103628fa4cad187025e2f3c389845717a1234e1e5812f175215842958713175504be1e583cd02fa472c8c388d3172e2e845d18ba7025e267407e8067132e14ac5d583311329265e5d19187174e15548e58ba1081a14542b284bf21c22e92097cba3230e2e9c2aa91cb1742103428a8103287a14b425f812f174a017c8704995932a047628a811d20d526560718a309327020c855926691a74a8c46949919baa) (ReplayFast.packedGroup 6 0x214c0338015001a01dc00d854901621fb446c817d11c215d447185fd0baa340241dc7ed254623623f6c71711c11f9e15080ca8e4f020c24b87268f87155c91444458aaa1112042c51d01091e6e1dc879a87570c941d544db8a32136a3ddc521267504be0be812e868714641a14475881211d22a4d31100c5126e2a4849a88e309349784093812611c230fc0930c3d1e4614b828f00e51c360318b0e836f2a6c0db464b8aaa462a23ad3ed00c50d9619b93ca858f2bfc47c41d9a17e48420eacda904c601aa0e8c05125b5036e1b280db212507067a286d91e95056e0e0815b284207240e88f2c838307040ec81d503ba3da20e0cf0b1e12078c787415b8382071c3dd40b39ae6360c16d8d70815b15cc8bc4085895e4912031c08500c602cc89686f70c9602b4163815b110a22341cb92a3222e12b438488670d52188498a415b92ce01ac89683a5123224ac0ad92a30a7e21921d2c0a908d615642569439212a1ccc3e293bf225d05562b1855d0a5a0602059c64b016602b405dc713124902ce03183970dee02140aa92a30e0e219c43688970d5248c44a24063815a018c05d83a5016602140568063058e4a8c48284af0a7e21621d2c063121e055638980ac810b018c0428155074a192c480817d0ab6003442c801b08ea241a325c715015913263558d82874b203c0424155810a02b436b8103074a14b40aa43a580c602b495180bb8e2a2402042c0ad074a22a419b8063114a2114163800d0036005405d8085099235721d2c3a51166117e9518866874b22b443882c70f860e9445580b3001a006c04b84d30b06007c2be92a3109603bc325883a874b01c407192a3109502ce2948405001a101c00a91cb127e130422f817f00e902b605687e701661c3403188a5115a21c49518845222e0e9442581330d522c2a386c7e700c602b445280b31152288c43888a9128222b4006801b012e1c3445588c50d520e94422896700d614540998391103d1c364558405001a005444e807900d2334c20683a482b712b4257892a815b02b438680b30a561574253886312421fb43f382c7015221143c8813325fa239c07f815b1231218e86380b28e1b0b1c95188670e1a21ac07d889309e224e2386c0b30a56157425392a3058e218c4248519015222343868639112e250447888888e1b0b1c23580fb0fda4ecc099884482b711ac0ad87570eb649043eb870d24ad218e2ab80b3254614ac2ae84a70fda0b1c054886308d650e484a87330f8a032c23e8621046621be9f9806a90c7219450392308fdb02b43f38063058e2404440813525462164433890b0aae1fb437786fb120d02b605980ad0fce4bf449a48458812133498040ad81660b1c006801f0036005405688450e2e23da422c8ef128223ac1d980a922361f6c3af887d02bf04d40af42d392ce01aa056c0b3015a21e420292b71fce237a056c2c7015a0f6c00a857d00361f9c05d82c70b0619541eb82d286f30f14364837923fd1f9e42280b300c60b1c43788a302f61f9c40788588fcf219c29589a50fce218c44b47e78a562694006801f10ce03bc202801b0fce0184479894101c6025c477925511d51f9e3f3880f121d1f9e07e832b0d92219c006801b002a250404b80770fce445449747e781fa0cac36484c50a3225dc39e87e70852203c48248a38e2e2112437c4570165218e4a08942908b02cc295945700c6203c480483b81c636023e1c64311451d062e887de899302a426446d5873e47f22a8c0ad22d10d1607190d682ab263436a412781f604d490440b380c62444163800d00360554437889b016624a41a289490962154449e8097024e22e487988fd065636322a8c15501660604031880f12210d16437800d003600541a28097126601dc0338cc5101e060223ac097108902ce00a801b08ea02cc031940b122111d61638063122211d40aa886f113605cc45c80fb026a056c3ad87d70aa20d1449e911b126515464a48d55127911d605080a9117205ce0a1817285a7190c1e18e4e82ab055445c82c70152005400d80b311c60b4c0bf892911360a5c09a8ff70eb61ce4897893c85a7238c16380a90b0615f432a8e3082ab018c488801b002a02d498c4063858e0b4c23a81551292018c2a888b90c72160c2be864b28ae05f42948933230e251c2028f05081a24f22a8c06305a611d40aa8949058e4a8c437848d1441055623a806305a60b1c0aa92a310de1bc4510875b0fae219c89687c312790556031847505a622e4951847505a6018c37882c7001a007c437889b02761d0447e817d21ce03b42a880e1158a2354956893d08d615640aa874918de1e823a0c2d308ea19e444d44758e82018c16982c725461c4c4368897080a003400f886701de25145b988b702fa158c2ad84a726e224c40718e5f1cc2110423a474180c64a8c3a08063058e0d1441d884910962194431813b0ab205f423591870de221ac262840d134120ee1a2800d0036025c3a08063058e20ec422817d10e222ac40d886711652116006801500ee101400f801b230e03bc4228889112210340338cfe908b2114875892e908b038c6b4483b911a22b4495817d00ce12bc8c3847512711d061a482c702b20d1443387ed0dde1d04422883b112624bc0338310908b22345b989388f8720ec88d892e8e831d0443245979f363dfc1178f1a8993))) (q (q (ReplayFast.packedGroup 6 0x40c411382191f4925461f78b6d04e60e6c516839706360b6c17882f31d2a3ce45558a930e8e4d7c81e93c3150a3fac2d38b071fde07a47f68a73044e08642208d2084e70e6c035839704e6254419e8995a54625524a8c273072e1c4c52d92a302fa44b44aa89f714a603ec884873d20f646a4518427387de0c6c1f983970736242c1398fb112a2281c806900705ce0b9475289951e91281e387900505ce0b9436c8e9f1e86265480049519fb21c3c7ef4273872e0e6c1f7819707e60cf450386db1f6a390c7f8827312a1281e19e83ef072e0e6c16b82db05b21b7c5038f5b077a25469518950940f0c6c97a81eb043240f475a490b940e242c5bb86db25212dde111822716ee0b6c1a89031121e43dc7ad4b779fb61b6c79f8b7383d6426a485c90b0db63e3a485c2d705b60b64790890b0e8e4d7c36f85a71f4d281e9478b6b1f323e1c50382e705ca39f44ca8f1496db43a4a234b6b8446089c94b835125351b9e45d8b770dcd1a8e28486a296bb085c00b94490b0208625adc2cd0596160400b821c8927124c7ee82e520152d668498017042d2d5e0c98f9705de0b5c58783e31e252d268458217043202449308b478996154a589cb1305de39ec1158e8c96273efc7bc4b1181b6154a587ce811cf608c47334aff9d0e3a8c1138e7c955b0fcc1cb839b01ca0cf44788e870e061dac75182311cd92aae2698aa9a54603c2553c0c3017a358a551ce11046236aa3bbcd270a42132c086807720ba115498f83d191ee0f44924463d8b964b8217bc63d16190b8655182e107920fb415682f585be0bd43bb8e6500124aea17ac2df19de33ec2b9936105ed0b8655183ed055a069616f81a505ee0f8c17a41a5834a0b7e16f82e11dda2a9c17482ed1d824ee477842e185ae0b6c16a82d91e023b149dc8e5c85bf3bcc7758cf505be0b8472d93b91df52a9e7758eed05d639623bbce65266e0bd2025c279041a1ddc02542f585ea3bcc76282ef1cb90bd65538ec305ea396a553c2e905d6394217bd125154e0bdc1768ec2954f3bec1748ec88ea31d440a641a5834a39948498009266d069601d935d0ae60692552cff91e9a2a9417882ef20260f8c7544aa59ff23d3416b8fe295470e6c1fb4a9d953a2c4a546c6c90eb2448c2ca4785951a1e1458841d983b247fa351c2cd28561a8c8ab4a35912637821c1c38f070629720a3c21b0c3e08640a38552944704d41964a079f321b647ca498d931a281c7da82d71e65281e17882db1e4526866e982db1bc926367e18f2505ca3eaa4a4d1d50dc920ae98b882b2719251e1c780e7128743744a0d06920d5111e28e8719224246ec223493f811a02d2499c59303be40da497c56f25d51a9e35786a68047008c6cc42558b5a09543a3492b8f320d6a490c08f26ba0eda488c74909de3c0a487cdef1c2a0d446e8490b9d663a0c1a88e9a920f00148da4535814e14d235fc0e106721afa482c1b5064523f607380e1139923de00391a28eab038403387548d6f14942d286b70dc523ce0728a6491e30cf407286ab1d4d238647088ba8b4b16942d1910e91df0bbc79c48eb827615649bb874915f9239e19e811a91c7002403c43bb87761262470c5a30dd5237e0bd8af891b7096c46cd23b00d520061ab88010f3913462688b468a1314cc45d45078a0e142418f4785878a2a2a2c7c5a5287d06be13881ae84db073446c41fd84da3ffa0adc1fd02b60c72180c5b70b1e078c36e8784835f072418085bb035d0aae0f182aa918709ac9694253995e236c4618ca111be324c63b803704a62ac41798cb291b7230c65084cb09a24f1c65888db195d237e26584d1278d236e1758c9291b316e4a1141cb84e2072a46ac4fd2439230e4618cae84b3096404d41ed83da4b7a461c2ef192631dc45cc035285922de22a80328097012c14281ac915b13f42a948ab8b764b3c454d3c50c89228e44988a31afd22961128e089147088411387471ad922766f08dbd045a375a449c8791b66088c6e64879844e08c46d04871a13e4ee48874865855e4d5c10044958b6e009c0ef844324ca40da249c2f116910d862b785710c990c2600a801b0161022e1048dc680df05a41f883d50dee12540b483f10612022c0c0944f097e0ae41eb831907aa141c15b84930aa64abc1b0806f0402093c384449582d20fc41eb816907e2022c0c0944f061212fc15c852d056e125489e810522ca4c8c689851107aa133c82493f290c7145489b485398021c9457c4499896e2f9a184c16907e2055214dc5050932154a045c3f102d2022c3468154811f0a6c04783091cde0bc475743b7876e3d047f0408b87e20adc045839910c5208e008801701610ede7eb83b68247168c35d408f85360c2417482ed1ced022e1f882b903f205a40c0852d011604b42848055255e02c4047885281170fc40b490330246022c047942d10a5048e1f881690302048c431852d1046513a425d2ed00d9208e058805900220adc81980f3285a41cc90f884b0aba124c25d836f012e208a431c3f102d20f52429c5530dee0f52425c6cf07ad0dbe1b8836e83a307b40e84845a656376a3f6cc031b1517f62fe87ed107738f403147ed8fda17f4471883b0e2a236241dc063097e05f423a47ed80c61e3c2fec01b002a152405887ed11b205f422b8063080e10242c1857d0c9a127425d88db1076) (ReplayFast.packedGroup 6 0xe6c3808a9f02f2490a03dc0db16da2ddc1cb807b195a134416d8ca480f71c045b680db07e60fbc1cb839b153e05e427a83bf077a036c0bc870107360e5c54f8b6d16ee0fcc387807b1b4505e6380839b252501ee6d08db71b6a0d4493f86db20ca01ec0bc80f127f62c6a03dc1e3039207846d88d9f198e42bc028802f00f61b9a0bcc1790d462a625bbc3f307de0e5c5bb8f43194e1c3c5898b499692369a589c70116252dde1f983ef072e2ddc4c68cb71f724d743528b1316f722046ea4b7784622d6c249c3970de61c049ae849296b72d6c589870496b722e463f4b1387e60e5c1cd8a9f25262642451c701153d0656092802f01d9036e1cd806b1146065438186ff07e60fbc1cb839b1626036c4a44b139146065438186ff07e60e5c1cd8b12962313445884b13a64a260e43c82ef260e31fc6ea836716f521e63878db318ea368c6da836710f1036e47784f509a2036a451c1950e060fbc1cb839b1146260c49588ee93070e6c035839b072e065438188a307e6260c16b82ef145a2c3c043929d012a0024849870f1d3128b610382231625036e06d934a93070e6c1cb81950e06228c1f9870f1256260c16c8f13253a3cf24c1ce6b1cea0d4494e8b0e9257424c04ec01700120272451c3f307de2524451806b0e1e2d22451c06b11034c1c94e8b7e832b1bc41f983ef072e0e6c1c0888f057a22040358195130628b449588a30e1e2d2417d8523253a3a925a4cf251e923d1c1138b5a925704ec17882f31cd239cc0a6822712561d22516c8cd1b4e0bec9924983910206541cd806b072e223c26883f30e021b644668a9f1321233617882f31ad51b661cd809a8a470bec74382231cf906561cd806b07e60e5c0ca8fc3119a3d2a0cac39b072e0fbc1f9819500d6223c0e08f5b1cee1c3c07380e11ec22d241f98f33072e36dc291829d16821a8c4c141c185de3a3c11882231b063adc84b8e82832b065445186db26d5065636b8195063a1c3c36c81c10dbe28b47b08f5d215e2d267c2929d1b6d28b61778eb51d723a3c85782311d6d07060e08fc3119b08c41118dff2016425c7cc46d98dae1b6c36c81c105f63a847528e87215e08c475141c18dae07020cac33b0dae01ac387819491030fcc1f783970736220403588cd145a228c1df870f169206560ca81c183823c947a490af1e8e089c6d38b5ba53a3c525a4c17d13dd28b619e833b25462532466ca19119a06541df8e711eb60bcc4514a1d8ae215cc503d1830439220691982cb841e0e5ca1582cb0a561b9a165c397041e0b2c004801707362d6c38f906528560fcc1f78881140e0ca452e8a2d0772025427a4a0791460ee450f80951321228e8028e9f05f63d0a440c397041e0b2c004801707362d6c38f83f307de290450e8a4f013a13d44c883bf067a27d40bc8952841f083c44088a3077a0ee451748a391461c0c37f83f307de0e6c4a4806b140e32ec5a492351705281e1cd83ef07e6228c38189490dfe0e5c5038b7704622e166548b4896ef0e5c1f783f30736228c3818949140e2e0416b8f58940f48d455890a5000e281c7f782d91d61281e11382171b8925265bb806a9147220410783f307de0e5c1cd88a312920ee45034b819e7237ac11882231fde425c7c54a0787de0afc7ec8ff100d60bc41798f391d2a40f412a8fef044e37ac1238f8a92930e6c1cb83ef07e6083c44088a3143a281c4a4900516d63f6417382e51f263a7c7a1903d048e37ca4a4c3ef10fa21ec5c08ff105e20bcc36d8f391d2a293c81e8747278615cc4a44b8190fa21ec1f782db05ae0b647ad8eb3207a1d1c9e185730b4e252481786df149d228e4518995140f0efc0be89f4932b281c7dc48a387720afc7d74881841e0e5c5208881064e2652440c39b072e287c1f983ef11463f64440870316ef2de48528df291030fbc43f8881200a0b9c1728e9f1e8640f49e187470ae6169c4a490010db22972451c397041e09ce52083c31461083e1f983ef072e0e6c1398703041e228c5be8a31078e05f44fb48a387360e5c1078a1f04e61c0c1f983ef16ee48d455885b1214a001c5188217170227dc1e38b8311460b646f54b839d160b647d74b8182f2042c4aa9447067a29725bbc39b072e083c50f83ef0a0e09cc38186ff07e62d245bb92b917020b5c3878fb306ce3c4a5c0c3f3073639a49498da296ef0a3c5184b4991de2e0479492931545083e1f782730e061bfc1f9839707362d241078b6d16ee2de45c0820f16f2141c7948aa3252623ba5c0cb8105ae3eba5c0c23105ae3fba466ca19140a06540bc8963067223325bfd14316f71c3c7a4823120112db61cd806a96930c6c5bd8b6d16ee2df403586df16922dfc7e78f7d1f9a08ac0f58f2896ff2dfc8528b811eb2088c7d14b81844e498a5bfc89303d6383a5bbc17d16ed2df67dc900300d6089c6f992f31f252dee18d83db0d6a511c3678503020a042c37582a501e207ac5bb88ef16f33ee480182311e852dde1de83bf13e523be5bb88ef1d292dde16b82d91ce12db65168a3f04120ef45a48f8b1f260b5c16c8f1912a348d473f427387e60fbc1cb839b16da09cc4a88a2d14ba28fc1de828f1f7125461f78b6d04e60e5c52e8951077a28fa4a8c3ef07e62544503cfd105b63eba4a8c3ef16da09cc1cd8a2d072e25447f882d705b23d6c759935f207a)) (q (ReplayFast.packedGroup 6 0x360c11390f71d6d070603d83f307de0e5c1cd8205063a07ec0e082670482096416c90a51bd50c761f983ef0ed60b9412cc205048209647d282f31cfd096612c826685cb1d1c2b9935c84b309041798fd11c2a089c87b903084834a645be41fb83f63e2c16d82d912a23e92102c219042e15c485341fb96fa204c7c94193943a0904851403b83f60e5c01d8205077e4a8c0be896a807701ec1f98397073604440c98259246a4fc401d825511ee1b9404a8fd317ba0cf497f4259872e064c16580e1073601ec38f83f3046e0a3c5cb42379d0e3a146b782db214a3a3a0c9c2cb070203840a6874f0efe04440fd839b072e01ec38f819307e60fbc12c82e51d0a0d4411b42e587360e5c1f783f300f61c7c165811104b203840fd82fb06a20b9487b8d7085f70e5c1cd809b016631c46b6870f0dfe0d9c6c042e586a2089c74b4259a46a00ec12a88f7012a3f4c48792ff05b626846df82271bd907ee165839b072e01ec38f83f307de0e040fd86f102760964070814d0e921e641ac8267038348d412a8995044e0702133ce8b1aee089c87b8eb084b30b2c1cd807b07de2a4c95189f101e226d4073809b1aed08c6714910e83f707ec102d2a3135907ee070814d0e9241ec926817d157507067f7900305b640c20cac1c116e60c6c3b5819483831b3c37286eb0ed6140ca2341958d9e43a419141798c1e19ec82840db946a368c1158dbc80f70e6c035826707e608c403d80db032a264479281790a45065606d807b04620fcc17882f31cd205e46d140db80f608c43808703072e036c26883f31f863ccc35181c080f708c4381826707e60e5c03d8223032a3e640e081792471065603d82310e021c0c17d82f116b60c7203dc23104b20e5c06d83f30462134413389910e0636dc466906500f6035c0ca81fb062a081417f935d0da21a6c2bd86db037e0f6c17283470f2a1fe455586ad0b3636b401e844d01e647b485e90f085cb044493880f084630e5c06d826707e60e6c36c88930462124c172835b05e624ac7c242e587c60b92249cf15044e3d1a1adcb0f044e39ca172d35d0d4a1c12118c223260e08c41788b571f51036e13380db07e60fbc1cd8b6d06b6124c27a82e50dfe4c2443c835104a63c5416c9293161d0b964c68f8505b60b945b58f1489eb0fbc1f980db04ce2db41ad84930e0605e44474493932213d416b82db06a23c44790870311250d6e5b6826707e63c4c381888f02f249fc6df4267873601ac1cb839b1026085c0438091000e506c845870504ce50b42a9426787e6099c99240db87360e5c06d8a1f041e4a8c4aa835b14ba0cf4389817d14b627dc8968a531192295c9cb8a5901e22ab21adc0db072e25541cd8a1f0502296407880e50be5099e1f9879d11262d6479d82311b4e0b646d240db81b6037c5b6826707e60fbc1cb839b271a1bfc381849313060d6a06dc17d072e0e0406d92a312da04d40a6874920f646744ce40db82fa099c1cb838102220a0406d8ad3026a03ec0a687490e9a41ec8908aa11c5e308482e8c1681b70cf45b6826709960fcc1f783970736036c5bb8b130dfe0f8c3a888790e1e2d22133c39b00d60e5c451826701ce2522133caa9118e1b9c451839704ce252695189c084cf145c13348c791464a8c46346e787e60fbc1cb8e7112921b9c3878e74929339b41cd87031cee026c46648c7872e17cc4e248a38222038407880da84cf0fcc1cb839b07020c745168b0f2116099c44089490dfe2c42133c55704620534751874d05e2231a06dc3f301b6099a18ec3f3072e0e6c18e42678be60fcc1f78397073639a47368e7119220cf43878e750dce1c0454f8e6704ce2eaa373c8a31cd117ce1f983ef072e1b9c7348e710e1e39d42f988a39ad639cc94e82271ccd17ce03d839b0e061b9446285f310151b9e1f980db872e0e6c06d831d8e061c0444784d1153e0c741118948863b39f41788e8281b70fcc1cb839b145a2c3c06d8b5d111d036e1f983ef072e0e6c37f875116b20b5c06d407b954601ec1cb838114164a8c4be831d05022c9c0be928d151d0c761cb807b1546282c1c0839b063a4a8c4be80e107e60fbc0788b2511462c745bf8b2711e20cf43818e9f0dce39b2451caa300f60e5c5928a0b07360c7495180f112fa03841f983ef064e2c1474f8e6d192e148c45186e696ff05343a687e106861aa49194aa387362a8c36cc3f3072e1b643ce4b7b8a662de635488ba95470a7403549499d0e0bc474748819102252474382e31f55252617782d71d09220679292b91cd11e766d18dd505ae0bc41778dd31bca0f8c6b74179917205e2249c52125010d6e5518dd881b73c4c06d870f17023eba06dc0db04623fd465e836681b732d41b38fb280f71bc41f9839707360e0406d80df16da01ec38183e3041e124c3a882d71e26081c1ad475187e60fbc373894886b704ec1ad87510f391b9e5bd8881046237ea249c39b072e0fbc1f98b6d00f61bfc38180db07c621e424986e7112622e49494879970a2de2373c3f30e1e3ec4655929310f1124e7948ca31e461c3c1a88f3106ce3c42123c0071eed01ee24980db16da2ddc1f9839700f61c1437986f526ba1b9c16d8f13048e3692373cf85048e36da249c0db16da2ddc17884930d4622e464746a38d461c12249c3f3072e1bcc249935d04622632351c3f3072e) (q (ReplayFast.packedGroup 6 0x44b4463808507762b3c4668c128777021409f912d118e1bec572806707762be422b803b10e10eee37886c111922ad209fc13f077627045678c23183e4174609866d174d0eee042874b12e227a41dd89a68e9704fc04285590efe115c3a5803b20ba2274572806710e303c41c480e10ff333ac8d68d748eff1fe482e8871010a1dfc6278a21096a019c3ad8739018e029c5e7477f8e261dfa479c71318a11fe63fc8c60827f021447989c1159e04fc61148fd8e263092479c8f312e220244f448f3918e0214378838911e52336054831109f6446c9b483810fb6482c3af94068df7156437d84fb0dde0e2c562806a8e971d2c578412f82fa11ac46687a10e1e190c0978c9e91e748443a4855908d61bec2569377109a196c57b48cd895a4dda464c3bd2319231e09a813b159d03d619c80f4824f2b0c5cd812717f522961c58e049147153438348a1810a22762ac874b94421d2c3ab488f814202ac097923c90f30e4c3ca487195ee1c4c57c4863a44627aa404c48d23c11fe63898c5e858f2d2c32180ab058d1e760708e2e8f2b05348a780ce8eff31443368bd08ea31c4c542456d864215b400881ba8e8f04ec4cb471f876a479a2b6c5330bce47742b64701956a18ec57b46ff875a0ec45cd456d83764b8400294448a83129403142a58726054a042c70113ba15b457582a518b244b4623854118b6466425f8a7718aa0384042453f895e14fa2a0c70113ba15b457582a518b244b46238a7701f6150436cc75922420cf48844541826a46745e242a58ada2bac38089dd054a311c53b866d17890a9638089dd0ada2bac37f8c3501f624e449b852920ba156c2ae8a7718aa129c09a80a9154218e44c7848d27661ccc3898c1b0a821f9c62d83ef222e0de415286af17ea4d6c9f790488adb1c7c62d852b28ae30d436c871f18b614aca2b8c350ada2fd4364870113ba29dc8cc912d097e311c20a8c548e3f1c7c38a8c348e3f1c4c62c912d188e1b040be940b0ac61e3c60d84a718aa10a45e28b4b0c8602aca144701a2924a8c5758c350dff1c5c62c871518b629dc09a83b30ada2fd407f9199225a12fc6238c552436190c5e2456d8ada45244ee871518b6466453b84a701c21c5c62c912d0cba311c59c86e785460a6a2b6caeb076629dc09a871518b646641c7856d0db31c5c62c456d8cba12fc59c8c5506660a8c2b6466d8972029c9ee8437a0fa465218cce1f1b6208d47034317862e0c6421b45058126154a094c30d10e24cdc9e641038a5a05ec08181288537019c19a90a9019d016602c85050aa60a6c33646d591fa23cc4ab45f3a19a44aa2cbc1352409088e2cb85f30452088a2f9c5f31e9d1b4631692b7223e00f48bd88308d5b4ce4558870a8d4b34ac1148d1e8d4735bc66581151ba91a6e37b837e8be7165c1128f2a84473e6c1118fc48a47101c204849d00c513d603582339e4e13d4291822504663c7a291cf2f045a3c4227acf27247e08d47c14227844e01aa274c087212e187438444d78dee506a10ec087043912ce249849c894323144f744939072187c24f444d96d2068a1f7c39723910d9e07d83430fba0fd483d86d486b71554431431da6ca26f2182c3d907e90bee409941b0e110b9637986b10e0d0b6e235813b0de21e82165c9e118b629ec577834321a24932133cde51c1a08946e8424184ce09047434267a68a090613382eb0481099e74482d51d0909662a69285068109566e982d91add090616c8fac844f227411388a51b9a089e11982271b8508de1378f628463002c00e80f2841f228438842078a66179c86684a122ad081607380e1138107062938194832712cc206847a82df01f472b8cf901c64da206dc89301b502ce10b8197012205ba01dd2a3007501ee01892ef15621b9201dc20507360f6c152803b00f60ee40e0407b87360fbc1f9807b00760e5c17f871f05960f6c10282a501e2064c4e080e701663a7c74a82db1d6642946bb40b380760bfc1658205072e0e6c1f783f300f61c7c1ed82a501e2064c4e080e701660bea0c9c2ff064e038474f8e910e1e0c147528e791012064a102c39b00f607ee54989f0832b2a4c118403b873600ec035419395fe43dc6b9409d806207a40cf403b80f60e5c1cd803b032a02743b59235214a08140c9409d832a07041cd839700f62a4c1f9809d26be43dc99c84e9001200c4102819305a236f412a8d6c832737046b682d91b7d02760ca839b072e01ec1f9809d013608146df92ff05b6374204ec19305ca027497f8dd105e635b20cac1fb01be081c0e0839b072e0fbc03d819515260fcc11b870321ee4ce4274800900620964147825505a2083c18d80e7048109666ea82f31bc9095614782a104aa0bcc6fa8ccd09ae1c3c0618bcf1bfa19f46fb42558b0215ec66d870f0186389470e867d0c9908de103807b07e60e5c1cd82370ed6027497f82f31bca089c711423787360fcc04d823684832f444858ba6846f081c97f82d91bda089c6e941fb840e070403d83f307360904059923504aa026c97f89a1044e37b416d8e22816701ec1f9839b046e089c0598ea31d2e35fc16d90a503f502ce38190f7016509061cd839707de01ec0ca83f30ed60b9404e8241267200c40fd8d731ade330c14782a10e1e1b6c0618d8117a619f46bd42419ade089c6bf409da14202749e441fb9d1e) (ReplayFast.packedGroup 6 0x1342de8139026e1c44001905f0c7e100a183c717060e0ccc8cc83e10762039c1c784e300c214243548699052e2bb42158af3029a12ec3a68cfd15cd1e063218e4087c31e0455b4333926a0c1e38b852b0aae134c1ed914901e2039c1f0886307620e3c18380610d9e042c14b886913861bc497d874921921e643d2813107d60af419983210dd626140f593f7110121a61c7833510d50c1e1d8830710d2270a431c9a91752146443187d125510f8638b914901ce134c078852b0dee016403083ad07c20e3c434832520ea0fac3d290c9229a277a1f0c81f135101660a186cf02160f3c58080590a2232641f08c9690e32c0402c8510903f1bdc6ab881f0d525172435c31107d521a619a838f01c60ec4364834501fa1cf439f91210f1a20bc86487a7061e451492d9400806b4ed401a829089c7138c7f387b315a1138e25385570dee039c1c78fe710a60e649f9870715da1884354908d029a2b9c3a784bb0f96138c5794853871e01ac3df829f10a5218e3d980e713860d141c7928a90a743243d2882888db11b4261478187660e3c3c04829875a500240fc0e3068a43143df47d18d5222ec03047819fce1e0434c47cd8a22172ca2147bf895605323c8c5d123791e065bd8060868b14641a2477f81fa0cac4144307857e0c1a3bec42909521f42183c13b064a0e3c18347518a2a4eba3a5c2a913111d1e14b829f16a11c7e47c91630be51c762ab897721aa136a089c4ad02251c060168fe9012d13d612e84f48df704ec4a34699826a4374488881e8c0b017c3df45d381be433a29cd0c92422277a1d7c40d1c050e464a389b086b3155c4d68bd5081a136a062c60513d60d645e880c515f20ebc05988cb0a26174a062c60501660a741ac853913d62f444b3912d17261e4462883910a3a019c2b28c011602028406280e128b514e61ac829d0c0a27ac612838502762f448968c51052e019c29c46058e2a0d622f9c067095e03321acc0b31766310c4e6829d06b244b44b38c2d00ce17cc39b91210daa44a22f9c07311ea12d4042435981662ecc60583bd071202cc360912d185a273403386f10276021490884b50e921d3c3cc882f0e720d64388826b019d174e19a93bc8acb03f419583ad0ba514e604284b5019e453c90844f1815623e20a9c13b070a054a188d14b02990a7614e83110e2a3192255c39100d512660c0855a87f7484404243118e2e0a7217bc29905ed0a760598c410e26310a148c017012d08e609a91ff233a2e6a104d27504b905c688d91b323c102ce95180b282df0e2c3118209052208e43be87810f321f3429c871e816705bca0580b302de05f40b891cb14de021452c86f114760ef422b878f150a28ac53e4171816605bc0be8a8308ae1d420b7c0b312be021450080fb02de44b453784b502e229644b38a29147646a483e88fa82e302cc500816f010a44b453784b512be019c37d8a3a82df02cc4af8a0101f602145418a3b02de46a4537875b20ba1f5c2558a7c82df021425b80b312be03ec9ee81098e6641ec8d440b38166502c084816f016602140b882b30562026c37b8397225a1c244eb936900fa1a2c50d4171821225c404280b302de04d4896896700d6275c04d84b5119a278c25f8ddd051e269a093c4ad1c9904260b780b3024e050c1e5817d02e605c48e585030212159425f83fb24ce442c15993691989049e0b780b3010a1bdc1cb912d12ce1c2404d812705661a2c33f936900fa33642b183f10e1e3342093c6f7072e1c24313896700d644b414e920b16060e7c27881270a0217dc29591990d9a50c425f818b00c617ca093c6f70e12189c383896700d644b409384bf0aba13f427f8147247641dc34d854f093e40cc99c412789320c4447a87330e6e41ec89081270b5e214a278c06709e22b9406f80fb13450a769b4807d19960a3c14e8b1889e3017c03386a3051e2ef2188cab506222f2a24cc4ad096a312a21bc005220905be059940b010a05bc4b889e9134e0f061e38498822715642359439022505be05986f7072e1c24310808502de2bdc5e780fb014e46a4278875b18be1ce482e9277189d05be2ac84b702de2ad43808299161a2bc482e8ae501c2019c1ddc0cf0e6a43243e38b6f22bd05be25b8559026a03ec0b792031796417438e8bbc82df029c21b9340827f0f0424c412f8e66031a059c085027e05f42b1855b094e0eec3c780b31382304c60f846b0c0a2e9a059c085027e0eec0be878f0ab6115c05989d713d6278c37886c11192269a059c13b010a04fc1dd817d0f1e156c2ac80b318961bc4097874924221d1c8af838100d6037c9b382b102de2ef414a8b34816705f43c794570a0602143788699179602cc1cd933e8d3305f40978733111e2932302c0ab149a458c88c43bb827e05f422b83bb11fa308a1ddc13f02fa115c2ad83bb10c6515c28180670d3202cc1cd93670c0a01f4680874b18ca17645a0474b8e262cfa059c06b013602cc1048d888d332f3c3898bd0877723cc627413f810a231c09f912d077621a443589c112e2275c25a88cd13c612fc34c878e8777021409f912d118e0eec5678c13096a019c5d380a70cda46721ddc3bb010a04fc89688a1116222cc5788ae5097e1e3c25a869980761d2c9238631056209648c886988e9701ac04d88a48df74574053866d8eb61ce406343bb827e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe02c800302720a740628bd1225a14b42ae856118a2129c25f88df010a31849fc8297091504e609c815f0a4201643a58359071e0164183871701c227b21acc71717a50c1e02c871718ba27b42198c630aba41742538c5300ce1e520afc059225a4e5c183835902be03844d5435981c2279a183c30700b20d62183c5210aba129c9cb912d00b20c1c4d58bc100ce05343a6912107070cd408b430780b20a5c0af89e7189a315c033915082bf0a5c02c84330c8602ac4f0871f189104e68a4815f00b21d2c02c83070e2e0164a08813882bf016489693972292057c1acc381070612ac37b924682bf01641838359026a4fe40af87570eb643243eb9211179231242018c5686b301641ac44038c8613c21fdc6d327ad0cfe235833e8313101c204854080b3000c02c83fb031208e635a84d4831324d429582390c26500c97e9173225a179c2f7840303120e0425584e38682491a0c4c135010a484427d874f0e72466425f8b3d0312312a11cc085080604d411c875721920e3c9084403810a2ad42198e3d15e10fee1fd939105020fee02c800307f61c5c09a9199094e441c5e743fb8e2e2bda1f3d2b7080a33721f0c3e327590cfe2549118851b4d749f2420586ee494c1be405980060cfc02c4153a2b2452443383e680b346642539149051a01641f0912d0cba02149b48559040a054c3a78739019e0a5c1518b1887c30e3c20a83e10b4a0cd41f587170f4a308c864813b07f50f861d884e280b30a34085852b07b61bdc201805912ce197404d82b527c631e202cc6f722920a34078852b09da0162146d149051a0f8414691490b3510561548297179d0a368cc9149082a259c25f808500d60a7c14689a70856278a146c6ff00d612ac070833510a60a345cd4415871e10542d2c71713d110560708717179e018414b88290f4a0214864914c840b27046098b25040a1b9a1f0c0850ab2466425f912d071e10541d386f102a61d243cc83e122e226d21f0c13b21a62fbc07083e0882b27045ec8c13082a307a2cdc71713d2308c2b6c67900c113b638b80e113d1014e265805289c70e9c5d344158d92105226ad12d0a5620ac2d286e4890f156404244038286100a242c13b0d7d100e367887087cf4f3c1c2d1590d6a132c0a186f7009a1c1c382839921861b4420c4141893e018a026c6f7090d000e026800307b605040aa84a7097e02dc20182db07aa0c1c242838527f2441c9be8bcd07ce13ea242c30715de2f2462b93f9052e190c71f86851c9d100e0a083db009a000c0aa84bf094e259c3a38307070a04d49fc937c870b000c0a083db009a055425f835995722bbc2198af482830f6c026800302aa129c3a58717060e04e65e98afb014e04d49be404d880604e48a48003225a01344e289db0df62782026c00301c601340338141070a0f9420d8c1c809b038c00183590aae305c5e08297066a01320a0c0e30006019c09b8c1d066a2d5209cd1490806000c4b3912d09561d1c04d814113b604e44f0414192ce12ac37b912d0006155c26983db01c605343a690c90fc21e941a184db0d52102c0a0870501e2211434590ad0cfe35ec6be8d81087a1c3c69283ea8807000c8a4871717a631744f6843318c6213c82e8c528723145425485cc86c718c492382af24e50d661d883a717550c4625a8d34851b0c44146430787620ecc55c42db826a04ec5694003860e000c16d853306b204d41d980e7071e3f9c34c90dd0d521d2428490df20f61f648fe80f7225a466425f8063068a1b2c1b18391128e4a1c5f6439197ae47845f94363a25a1bdc382814b11d204dc47643598aae134c26280e7071e44b48cc84bf072214243548359080604ec37883a7221a4aa43a484eb09da14543ec882f0f422b845718c15090a1c421acd19922e61a1ca0184bf00c6081c37a87090d1a19744b3835906c601ac04d8413a64e036a1c8d12d071e039c1c88967080604ec3d98ac1128e2afa201cacd026e2b2a1c8c38f01ce214c5608137157d0d7e15e93ac86b314cc2f381050d9e15b218fc35f06c60c7a16dc9350007452400141ab855e01aa0c4c2a302a1032e0d58f6c80070c1c2ab84c50a5644b48cc84bf0006032c0c486cf02160e3c1a286a906b2039c0a681370e9226f416d89d486b326fc39889d2831344b40c4838f06b2039c3d9813713790d664d6813b072106264df87b31365032e8cc84a7225a259c03581891602028414f80cb0e6a432407387be831312ac1ac8139031226c21acc9b30313039c4294003860e466425f852b01c6062400186cf02160d14354840306850d1603190df0dc617bc34387050a960d04009870c80070c1c0719199097e44b41a2800306b2100e3f2875328190d66071835920d648ac2358bec80070e3c001434581c6466425f84a70a5644b42ab834517ae2fac09d838507c3019c19a8b62868b03f45f88c1109aa30620c4c0e32332129c89684d30dee259c0a1809b01e206241e78b0118e235dc98d870f1b010626035809b09561bdc071855703120534638874d0e9e154c3f087cb08d20cce1a191d708f90626071881f053e1e540338bea82a312d403480ce8273039c09bc941029901361c28810800714640718557098a355c07e834506561b241d6877f0e3a1cf439f87290f7210042cd84130f1a20bc864830b061e06240a891450d3a) (ReplayFast.packedGroup 6 0x19c410899d272e298c1638a3287a302841ce438f8da244b452f429b8276479214bc15f01420e045308c0702761c4c61b912d1852019c14b939718660b1c5d74297933a121c071881d0db62d8a0cac0672711057e38a800301420e0452e896314f60e9c378871711d244b45398335109e2a149cb8a8102be0a5c51f415f80062dc427c918d147d02e62659271271a1c14004862b07a102860af80b913a230e4534855907020e6403980e1029a1d3c3e580a1186244b482e88e9274230fa050c0e1029a1d3c39c874d224214740338e2f24d6262c5ce80fb01422fa458089be8173057c1c0829b1392255c38989cf225a1bdc1cc8073013650744ce84cb0a4202e40ca939706a620ac4e581430e060da4449842b133d0a6e0af83810536106c36887130a3e26d40708b9d251a05340338add0e921d3461787d9224241744c588e7187a018427b838f16011b463898a668837057c1c0839900e60a6c04d86f7225a106ca0e899d0996148405c8195272e0d4c353882b02861c0c1b489951126019c615842b1759106e8968a5f067a019c3688a63272e267436a841a8da3297c033839900e6026c37b851f090214fc40389f9133a050c265852101720654353836910561c0c4ca429b94c227543898b9d186e019c8968c2882bf1c5c0af80030e2a258c4748a81097e349c514800314f644b44278a7282bf1c5c00187e7095e0e64035829f0e2a258c53d8067066a213c0af829b150a1b4439b45f38e722c0405085f28fcf000c4f58003225a23822a8c403236615423c0c29f14fe02a405b89370ca20adc3c04537815204d429b87e6945b04f45284a2b8e26280a514c0c51509205e8bf88169443444c8cf4a1f8e2630c24c7c98f0e1e45f23a0c13b0a2a4aa486e86a90e9a1b8c38c8740943b1c4c4e14a1b8076461a505c5d919e127ce0558bb693df1c5c47449eb8e2a29ca163c6c1058d27a69e98a6693c703f428c80e319ee053208cc51901c60462445c9170006222a4eecadb000628024ebcad5000627ea4eac33d1871274e19e8c3e93830cf44e749bf867a2b7a4dac33d188926ce09a8ac893630ca44fa49ad94ba0efc502410f877e0ef4559405580aa043a4d3cadb077e302a361cad923fe2f8a282c6c322ed0da61b4850493430304660499d818a15024cbcc31096a30e24caccc719ae08ac6644991947e190c540498d80ca01a44ed496d966e261a485c90b12d9262607b91b0930704ec42642e39a1a33ac1718d3292fb00c4318933892ef19d436f88e892e3311456e9043181925b680d8d410882405247ece0711fa38120a0c407081205020a3c615028d135635784d492d716a488849518c62026a4a4c45b00f9171601b809683d707ac22d8031265d0176387900e80b7171496e805d00b5251e0ee8ffa91bf237c6eb4941844201ea132c2651bad23a64748003188924fe13c806f201d24e6807806f1dfd24de51e8003176924d611082b684f709bc860826c846f08dc13d49338b621c2a495c00312c117fe5988003142d016e02d85fe9223070c7fd490587e20b8202bc057127d23f647e8904921f1b7c0d0490b91fa405c482c4431a7d23f621e843f1a850b6647c8f3705b239ba47cc2d705de3a4a2c3c2610b0d04a6290812884d34dd4385426591f2333a10cc221043108de11b8e3704ca38ca11bc269046d23e60618e048b7f16fc2d3860291eb00c497b48f390d227ca465c08d119523b653082a3142123a653388e18e2a2a1a46fc8df199d089e12f822691bf02f46af463d8a561baa000d09900010406080863c919b0a5451e48cb82d24ea2464c5b70b763dc2463c0c3203922a62dd88a92599051e40986f7028d22ee30d823d241d2286027807883e3116c450405180a207c445948a18d022282459c02d25cd22c613285b90bbe1fc410848ab8b5a093c698423b847620e20e3c1c7114b15a43b08182914316fc0fb90d88b5716ac8b7489d929a019c507488f94e2019c4b0464f892e193a15dc22105750e8e0558a628743223c1d18a31074228ba447ca5114660ed45214845908a0ea61d883a714610e8e1d183a91481220631c863b147121c64e3806912fd21ae43580a725c921ae56c80ab156521a605380a914711166072851908b1218e30a934d013e087a429c3b3077e2942422ca33077a294240fc0a914c5204623587e88e97019c28e871922421d2a3f4c7e90eae1f4c8e947bf9ea60b5c7f2453b81ae14ea3ddcc2f081a30da3dcc03b08ad1ece277815c86170b9c179830a8867132c2194151854e05423d2c06700ca2ca23bfcc3f0c724dda3bac63b0c722ec23a5d1a11c5d1d1e055833e8e631b4c482471f833601aa38ed2ab1c0d1c364188262890f155c2434103897e0552019c0331612040a37fc39927e64eec82440038e2a000a37dd1c3263d1b9e3e5847a8da34e1422346a799e61eea34ec52124d2025c47b93828d3312b43ba46618072025a2f7c1c52899173636788e08957198425545bd895a50e22d2c0271265166e36586a689b7155c26d454181662992279c039207513c62698d9489db14645a644d5a4961c2a255c28325c501262a7804889171484131825d010e47c2219c08923e10a26241828911550e3e0508c1486b31c5c4f64307a7f22ae40558af482bf019c25780ce827313cc8f240dda2c6293202cc0e901b9)) (q (ReplayFast.packedGroup 6 0x1c40509199009a044405c871714fe12ec4478a7102a6296c19a884f074e2a0c35a91591056037c35b81170d7a1b3c39e88cf00c102e608880710142466429583810902018c2618717112a054c1ce8a5b041e2a0c95b86b5160e02e422990630dc5083e1d383350a3203945ed8a17163e0da403041538e2e115c08881810732054c04d806b01e22a0c14f80e5056e35ba038c0710142466425f912d08ae013410789570f5a297c5318239223615043e987d506b2178c8918a4306b641ac36483c501fe0c2a107c0710142466425f84a7009a0e04151820f229208e41a289ff14fa0ecc1c8806b0732295c1d58a4922e6142432e85d10d521ebc509439193fe0a7c17993e711f623ca179c7350e72178c3d482f2868b0e440358399068a28040b88a5887230d1450083b3071f02a48be873327cd0d162aa840d0a2a201c9c991f900d21f14354898f0941083e1519199097e115c0c0895d068a25541ce83a70de218c4107894d00d20d74140895e841f14ac30985f7055e254c34886c90c6e083a1aec515100d0bce1ad906b05e60faa1a2c2a3233212fc4ae84a70a560e041cc815300d6257c14f8555081a1454403906700d21f3c4a687ab0c2620a44a942a3a33212fc89684a712b229b48a4939108d627ec53783b3015213142aa917d0e664f9c035839914a61bc409e87e880e3028422b81110302466425f912d0cae129c02686d705461c6c52f8a63107a147403387f5068a0e741108281085211ac08885410daa2d9403888150c950d160a988070a810a8e050845702220604026838106ba0d1414080670a3a0a8c1d0884f14b2292c3648595241a467a151d199097e19744278a7d14b2285419a83a70de20a8c5b884f9231a28ea1a2c0a1009a115c088818106ba44b45298345050229ba1a2c335074e44b428c855501ca0d1452283698d92234486b43458a32466425f912d0a561b3c085865d068a0c74354811721aa13721aed199097e0e041cc81530286026c035829f06d2147403381950aca1ccc3ec835d109e29f21aec807067e0d745254369822203c437b84bf225a0e0453783350a3203946b78c710d160da43828d7f1ada1aa4115878a86b345cc28485d10d521112196d1ef104a1b9218ec11100ca2272026c0a1009a4664253852b14c2256c38b9391229229e404289fd225a12fc5358a750a2a02a44c78733240e284430991dd148e1af429e404d822202848cc84a708ae14ac1c08a6103021c5c53c912d097e29ac53a851d00ce0cd4026839d14aa18c41d386f1063a045c06f80e522b2021218eca610e7a1d0c890882f0f821e9c3ef83eb0ba20a2c47686910c2618dc48e8a46809b0cd453580670a3a0e041cc804d144a021414f80e50aca045c52385f30e850bf609a894283b3134c00186d482bf0d644e840a18142286c0af407f8a3e038419e807e82bf028495180a102be076405980f1073600ec04d80e71ad107669518a7b073600ec2b1809b0166258c078855b01ca29cc033840d198622dc6bc415f81424a8c050838102be0e5c1cd803b0ac2158c078809b00d602cc2ad8513094e155435581d905fa44fc19687e30a8604ec3e5831d08f10bf64ac840d211a47e4311895d0f1e25820ecc33d01ca35ca0afc381010a507405083970076158c52a855b14d61c4c53c84bf14ea0b1c51b40a1870202840af81d9187229a48a48adf09f630fc08188e9052f0f045db41d982be27bc0af80a1000607645429149140a0ecc53d912d272e29cc540911b01521f6c3af8991240107660019149140a0ecc296855d094e29ec4f78a050a5a44b40818a73150210a4054917d272a0e443ee80ff00be41ac2e98a4e82bf1c54050852d070245240af871303b20a5c17e84fb026a48443a4907b233a0e3c5da4125824a4cea1c7d39717610bf61c0855d0e2604e42538ad515ba4e5c56c846b08520bf43ec886b09110bf63a487c5029a4e149ed429781421c540af81d90e26452456b8c37026a44b49cb8c29186615445d741d98a5a1574253856114c21eb41c786d1272e298c4c7911b0e661f6c3af91e114a20e6403988fb1465057e050852d0aba129c2b091490e2a0e040af81d9052e13ec09a92110e9a1f8489f829d020630ea14bd41d13b907660428a2315ad057e53085410f5a0e3c36886ab06b6040c3ee898f14c504e689684bb15ba13ec61e40a5898212ec4f440a3826a0762050c15f0146028460786f113a230e41c08a690ab204ec90887490e9a1d4c05289971862206c033899d0d4e1a740708c670e96151c2058473262e1c0c66b40a594d21564052899d1a4e129c26084bb0efe23a2052c559098a479482e8c3e8147057c050813912ae26ec378813b13921c4c4e7912d138e12d44ab855910b6217c1c092110e921d3c3ec87cb052e26749cb89cb20ce4ddc19f80a50146479431f8641081e4ec214bc9570702507209cc29702be02841c083d10442106ca0e899d1a4e129c17e86a70d3a166409d92110e9a1c6489081390f12287c2ea8067089203844734789936a1d54617413982764e5c37892110e9a44843a485590272019c63391e513a62e7209cc5591856038409c88e68b33301419e875485fb349c253912d20ba156438989b5181a30f40708afd173a1bc42358b5f11d61d3403289830d521e242cc82fc88372944368838f067a) (ReplayFast.packedGroup 6 0x4fe4c2896512f225ec09f898088270194063400f8036003c00380170259103e389897287d70c242a4421385924d42096d3bb042500461f19093002204b21f0c0fb0f390f462ed85d68023004447141a5a6ce06921e2c39300d50ed6153829916290ea62be85830c9a148a104c20904c5032e1da80ca873b0acc5ff4269a1ee09a21c8c6cd23010e1619c806519d101ee46285f7056650c42d890a300f600140de930e8703262c0304369a13e1c3213bc277018d0d8e317930285370a6414d41258a4e04921afc4ad071d09ee0e6827a85af259c16b433186621412174c2e911f10d6600183a8868b07a447a4333809a491a18fc6f30b350c76026905885fb219410142f3809a138a16bc04d06c50afe3669154854748ec9a48da885370a9c4bc428d80c2471c622410f874e043a138c92b139d08e67b68f0d03b634620a6c97100c104e625b84ad14fd04c600280312112080a05cc0ab095a0cc42d7873d0e861e343ec87390a0a495c13880cc81431df43e2404d809a1ee405040a58fc6150c4a74073863a22740348958809b0294050845703024e44050804d014a04e414684570302000c1c080b90d9e142408280730d5205344ee8c0b134e04d437892110e921e641af8130829b000c073814d026e1d2456a8c0520f604d41df87b3255102e605c80e70006053409b82390e922d9c56a407380060e64039809b0dee115c0c086cf22e614240828703063e0a6c15b934f15ba30bc2cb8c4085374664280868d08250a3622b818100060e0456b8c29272204d404290dd260a1d24354907b0a1247fc5f04139814a013405084992722000c896905d051a0e6414d848700c612648cc84a70a560e0409c82a30172039c1a28ad901462f8a151c6cf22e614240828b1f08b6113c4b784d111724ee463f8c7b05ae31d214dcad7180e30dc4048c32851b0e048cc84a7225a41740018073051a026c24384990272188c14d80b901ce05343a4874f20f61f2c9bf846b0d850a6e8cc86cf22e614240828703191a113a146c00315ae30dc29b8c32814b0284026914905460a048a49199094e000c2958381057e0a34052829b139a310461680e100ce1e5414fc29917650a6e0ec8003026e271c60285190cf24aa45bc8bde814b452414680f1090e4664253800307021bdc1cc8143013601cc14d8c41014a0a7a14dc00303b204dc0a68c71185e1d3c2a986230f964e9a146c4872332129c1c084bf051a0bf40ec84c5000604dc179814d18563014377829b0e910bf61c086f705e50a3614f865d05190bce00181d9026e05344e38c2b0e9a1d3c23587e10f960cca15fc0f12332129c001852b070227240428c29041e146403382bf186e0bcc0398399180e19e49548b7917c10bce1508794857f000c4e48c2900ce083c0429199094e14ac1c084bf18660afc1cc8c070cf21d043678be0857f000c4e48c2900ce026c15f8cc30cba01f215fc003139202146148be100ce278a151d14901420a0415f804d01424524078848720ba44b48cc84a700060bcc4e68c411876038431c82a318161bc447542f3a0ba018c89691492332129c001852b070207640a687490e9a1d3c3ec91210fc21f2c40c82f305fa0c2c1a289cb17c614644c54345829a1d3c3e5874d0fc21d243ec84c5000611ac9ed847d0816188431c867310821e5421384eb00be118c26e85f10bd61aa438286ef0682479409d88fe8617000c4e7856d18190bf60ec80030d9e042c58f82fd0616272c604848516590c2e235847d0c7219cc420842709d6189440b42fd8006273c606848516610bce8a480030dee0e640a1809b00e631c42a9846926fe11f44e7862110a20d0a15fc04d01424524078848720ba44b40018381186e27246198639041e0a8c603813b0cf21afc5f08b1f16550a8e1cc809b0ca2360214fc00317ca273461683270ea90a3600189cd26d22cbc19c8b9c8473000c55e82fd17bd02e600189dd010a028c5f240a580d6195c29586cf056e0a8432b934f18f2430c3744071881a03946bc404d814246642538457009a14ac1c080b9014a45249c887ad0a8213142aa80710732294442986f1027a204453184bb14be08e452182bf100108e68b985090d9e04142e886a90d5e1b1c02f828d025901c605c80a1014a4e442a084570f5a01c45339199094e013404d806b0c4608e452186c9078a03fc14f8a5f032642343e287c90f1a1f84185906a853f0a848cc84a709760a8c40f854526f908e69c885412332129c8b985090d9e04143548703211a32342278a5e814b01c405c8a67014246640268957053e2944378820f0472290c1d086c901fa16543c99123216220d47178711014a297a11cc20f12ae466429586cf05e6297c033823885e7129c25d8b1f14c628340328339022e1d0c39c88dd14650a8e3119199094e12ec0528a630e2211ac41987c726fe11ec2aa840b256e150214fc4570302299c441888507320e140a1809b00d603c410786231afe31c4861896b0c6908e614086eb0f221502107c0df22b21b5205cc07101424664253804d0a5602e438b896122924e445018a83076613142aa820f14b61bc409e83ab00c245cc28486cf020a1744354881114fe12ec53886c700be0f84096420f80e201340509391150645245019199094e0e041cc806b053e1e0425d8a7105e6054e47d8a3c8173))) (q (q (ReplayFast.packedGroup 6 0x47c1e484652776003c1bb852126b611fc029903302522a6419c8826825304a419c8b4316760f0458d41298252029c1e38e468253209c58d411f81aa0fbc11f86f7055a034c1cd811e8237043406680d507de08fc31586330562502c1f586f7055a4a8c069839b02524eec007837722c20df49ad86a108fe11940999049000a349c3bb842f20e603dc18a903301c20cf408d873f2192457c101846300ca338469c82851a29080e3898bc68253241406a410d819a03541f7824f047e18ac31982b128160fac37b82ad2546034c1cd826f088a103c19d811f0792084c9dd800f06ee1bfc232935b08fe1484693810d085e41cc18a81291e8634e40e2823882531c4c99640cda816035415682b12546113c27c8129140a2a1c51f8a7b096e0332094c0d505620ab422792a309f2019419c83ef047e18ac319940b07d61bdc1a480d3073608841ed8a2b0a3e047c1e4800f06ee11941be847f0a42349c099810d094e415469b8d23019a0e543cf820c823f45841f882f481ab4a8c06986a907360ff41fa817d073e047c10182cb01aa08dc12b812905fa0f6212bc2db04ad08de06a912d07360ff40be8203023e0b2c16d83f5073e4a8c06986a912ea27144ed838921fe4c144dc80b305fa04a206ac39b25460ff40be811f04060b2c19380e107c22ae457d8ad30c760a641c48cb91d123f2c47b890701aa185c32685c9043e02c411b43e181c20e6c1fe817d05b60fd41cf924d0eae1d64864912107c2457c60e8c5d1892123482e8c56864f080c08f839b07fa05f4951826e8597080c08f839b07ea0e7c1fe817d2546034c581896704de03841658ab915f62b1c14c83271d0e15146ea88f709be47c2165c0e116a649343ac912113460f845e48bf918ba312405383270532417405b8e3a84df26ac4f089ed078225d212bc0b316160b2a101c11f07360fd41fe817d01a61aa410183d904de0ccc37986f50c62034c354811f04060e6c1fa92a304ad09be951839b07fa05f41fa839f023e034c354820306520fac20b840f0a3e038419e8713116a2b4455b838925523a747db80b311ee241c14a82e50d7202c454b85471c8a06d41378f6a882f0e6c1fa839f254604d403f8713138626a41c4915d0a721d5a194d2a30652103c389856d15a10ca6951807f245a410c50e420387360fd41fe817d25462c0c4b383ef0c420e7c101840f0a3e038419e871300c22bb44c58b050ab21cfc05990c90f8e349c0a784a716dd080e09a807f0d8248b407f8329207e1c4c3ac89df224614d4051411f87360fd41cf83fd02fa4a8c06986a90992047c52e8a0512c61d142808757149e178c51f8163150e44b417e8a7314f604a429b4163827a058c2468a7320ba2a0208fc4c907360fd495180d3023e18c419986f50de6080c12bc2fd260604a48e74203823e13241cd83f5073e0ff40be80d30d521b0489692a30406252c4fa89f7136227ec92884170b29080e89692a3040629044a98a450e8a494436c4203a25a4a8c821895514a62dd429f80b3272e295a08fc4c907360fd41cf83fd02fa4a8c06986a90932095c2438431145604f422780fb0a3e0cf43a284ed07d61d6405987eb22420b9435c811f00be50d42a381b50406174427544c987360fd41cf83fd02fa4a8c06986a91606259c2648a4f150e28fc5028a7b12c60c9c31d8299014e12dc7dd853d1c751326360843124a20cf428284c90eb228ac39287131479132628f87eb2242448c3709147023e0cc42e89217089d095e24c825712c61404527425789f61412069c39b0e0e1bcc88b870b01a6093c49040d387361c1c379911725461c2c319863107fa0fd4244817d07b20fac9ad854704ae349c21780d284af0e6c1fe817d222e4a8c3858631016603c4047825709a2039c26483891ae913262648c2715a62eac1e08c1c8993039c26444d181e213444b18a87147e039414c8d6e89a323c421842f38bce12fc03182f28627064418984d1057e151a02ac54d0c4a12944118054860b0e6c18241efa32207ba18bc54b243e0d0202dc3f5020e0ab402d84d10a0d0bf63188333225a122416b819b0e16152c37981990d7614844339397062e0bcc9aa86a70bd20bf22a3c34124dd151605980f125290c362938d1b061a4cdc022453da27a3f0229bc35b016514d692f89a28a530fd411f82048a4b03f49b942cd859a50ac843445d8bda4fd2197c407080a1172069d271271a034c83940cb865e032a1c8c52f0721144e366852f27dd0a9e153806085c30b841fe43638c56412488f93fe833715c40cd83628a0b1c4c0304501940a26b454691d089f7410c51544998932297227cc43112c513ae36086e0898f132c29286b5256e456417284c70e1649b49e7803d209220c4069839089c7039c1c4928919d6077c75543d18d8219bc0df83d0894306fc03e8d07086201940728cf089170b6c4e280e101ea1cfc864915f183904a689686310252122a243c43109321c4c24344998e26296a244c0190016025c9a34487940614d451e4485890a0ef4517448587860ee45184123854e2332056c0ad02450da601e836888cb18cc11f86bb05920dda231c0e102361cf439f907b2192457c8d48a94889f28643898a16888b261c389898488631c4c4b0442f885e10c426141098a521192066c0fb00ca0a5405381090199106e14d82951351) (ReplayFast.packedGroup 6 0x160c007801b0436003404a806b0aea036c03d811b0566068c08383f3004501ee03d868b0cfe148a03dc583001e006c10d80eb001a15f42ba90a3024617dc03d8b1f2399048e2fe80eb00c600342be801500ea06ec6888129097a1a1c0914129802a15f40dd800d01d601d429185f502f2048e0f2841081b7160c007801b0436003404a806b01d615f42ba8015079a06f406d811f028217d40b48077261e068c091867f0fd9048e007811b07da041a08fc67d0d0a046a06dc3cb001e003400d809500d603ac0318409099a15d400a852303121ed40b68077261e068c08f83ed2326036a08fc01b05461a2c083411b801e01ac00685752146036a086c2b307d503ae22b817b01d5041e2c1801b0436161a075c0630812160c203801b0afa00540588475094a12fc32640e9981630142068c0681b303f49094089800629d202ccc0f0006297202ac92300062252022c8bf000621ca008c0110996149c082939e8023149c082857b01b203a4008810701d603a495180d9061a0114369857f0afa0154082852709961bdc02c810d06d60ae431882610a22022485c410d8dee1b4c2be812d086a1442083c0452546036415a40eba546036402282b501d2036429381050af60e64008d35d002244ca074c6d3020a149c26585cb0641036602286d30af604140da8731064203641f88cef0255036602280d9055e041429384cb07f6149c261855c81b307040da8045056e17a41008527024a1582043c393070e0e345284045809a1b4c2bd857900aa041429384cb010e07042e5832306424e7c90f851102b610d4022836b140d01162bf857d0a4e132c91d82330b56011427286fd01d222f2043c0550996149c08286d30a2210d406c857f0afa15e4075826304ba021c01080591f8d03ae2658527020a1b4c2e5857b061a0c84075810726ba1bdc2194107820a132c293939f00aa4d4a075c527020a132c2e586d306421cc406c857b0af2097c1b5908481b3149c265810500aa036418681b5273e487c9a99333230d036602a81050a4e132c06c824901d601149cf938681d7036402a81050a4e132c37e8089273e40d49a940d980aa096c07586fd01b103ae0828527099644cc022939f06d1036629384cb020a0fec04986d30afe15f49cf85110aa64d4c21a809107f10156082805481ab003c04d40cd9ab208d46b240cb9b0a08d46cc40558a4e0152056c08d0c3e41bc2a9405ba542363a02ac0eb2739014e2428272801f014c1cd800f0c621c2c35982b1091214ac1799198801f014c876800e80834afc17482eb05aa39aa007d2a30736014c26380b301e2115c8cc852b07d6010400780550d9e48cc2e686eb0d521abc02d83f10626032c22e8241129202b4066851906ce4aa454740cd85362612056c0e7070a106a02ac00f00824a8c1cd8053098e02cc078852b059a0f640738aaf1d523a5416a8e9e801f0fac951839b00a6131c07891990a56115c37b911707de1abc359862b001e0fbc02991170d661abc35486f700820fac951839b098e02cc07884570a5614a41f884890a8e041c06c855701ce090402a813f06ce2a5c14c8a8a80ab0a9c8b3841a80830fac951839b00a6131c078852b08ae010402a86cf2466173437586af00b60c4c1f88241015a1174065c4890a8d02b60918a170532282202ac04107d64a8c1cd8053098e03c429583d9060a0b34156831f019a1acc02a81b90a8e211c43d887f10ee032c439405587b21b3428986eb00fa1dbc0f785c3015a0154384824f257e3d5438788ee815b0f6405b80f9015a2a7450b8b171c9d02b61ec8aaf1c6a33940e78e4680830fac951839b00a6131c07891990a56115c37b911707de1abc359862b01aa003e3678b0307921bac1568251049e02b4007858f129201040a281b681ab0fbc3158053222e1acc35786a90dee0fac951839b098e02cc078852b08ae14a41f884890a8e041c88f85130dd6174406c80d50246090206cc52b01b20b3c15f41078d5e1bdc22e9049219a1fec10a837f044e097495d8199052103e64798869015627fa06aca11113a1b1c50740d381f22c2a066c70b0e0e093c3798920815b08fc1f8837c80a70e6c0838053015a0e6c06980d505620ab4066810d254606941f8811b15722b4c54c83bd07120ce47fc411b81c203ec08d8a9d13462cea08dc3390236122a029c39b00a6041e0be82e080a74a8c06a82b1019a0e6c06982ad021a0fac056828b01c20cf408f84cb230e148469382e50d720fc4253812902c62a6c2a386d300b6041c02987cd04062a7454783891ff1080e0328d3d070a181c270850c82c72abc1944129867a038428f807f22a62a743a180650e72033a08fc33d01c202cc078913f15123a743f283890e52463c54740ad8736034c06a82b1055a033408692a3015a27b44e289ab0c761e6c4dc890904dd02b606a82ad05624a8c222839b01a60334086833b023e05f48c3855b016603c4056807d09c60f4208fc0d5055a0ac4951844506760e6c06980cd021a103c0d283f10e26270c08dc389077e3fe2086d2a30932113c27c810d150e28fc08d817d230e156c05980f100fa03941c2411b877a281409e816323390436951844f021a05f48c3855b016603c491b84a0821b121c22740cd81aa0ab415892a301a60e6c37b940b07de0fac319862b047e0944066810d0236)) (q (ReplayFast.packedGroup 6 0x30dc3dd8751096a1d2c2a187c908f104e602a809b027200f6290804d22b21ad495b82e502a601d4385803d0dea20c409e8418827330dc0a9914904e223a428f804d05ca349c25385210996299c02a8163185e12ec61e846b0ab2452402681b903760c2c1c086f702861cfc2a987c7027106ee085939e83730134077811b027e1c24035862121860e4c099884c82c723a48a4827108721a743538162836f04fc0354163938244c20a9c04d1ea21ae498b413988d215348b5409b9506000c620408b809a1ad495b8f51105501c68a48a02802b003c035804d002a026c951808b0272363c0be807101c23ff46ba874d01e2448469380f5152e20b46f8833d15f501c609c80152546022c007809b009a01ac6c7817d254603849468ffd1aea1d24078907b232a0a04038905d20f104e600a800f0789022e007809b00d6005402689df011602cc09c897302fa43b4a05855b02c627649b1838b075d04e64ef800f00d604d41d289e520ba48144ec408ba30e349c0be84a712e604d4045907b233a26a2045c00f00d61ccc47d89a880e303ec07083931ffa4a343a6889f18a5005604592a321da46644b08a03094e29e4038905d14fe00544c78a5b0fba445ca0786a908b202ca038c00f013629e44b08a7105020cb405980f100e1022e007806b14f2022c50181b720ba29fc09c898f0e66054a0dbc00f013629e49518961150e01344478a71096a06dc353833d199906de007809b07b626749b18555081a37d436f86db0895022e007809b00d629e495183db009a05f4a0591870ab612644ce8a7126c6103451e82fb011506d6319813c834b0eb492e419fa25a18d20c4cdd3044a36fa0b7c16f02f3332c1128cc882df1a8c1128dc1022a35b20b6c98d12d9058e50e89c482b73fec36e90208297013400786c4828b204ca0d870480030dcc000400d801a0c5a0a0c00d26f104fe0068546827b00341b1412d801a0962095c00d040d04a6006911e82470034314411f801a052a08ec00d08cd046e0068340821b00348664107801a1862079c00d209103be006858a8043003401040eb8b5a24ca065ce051c3608d46d740bb844a342204cc2351b4d01fe56b800313f901ee0658d8e80eb0134383401d801a0e4486640198d16161a009c01301d601ec4538013003a002c03a817b01da220c026817b10ba03840c5800b0032064404b8d6b1ae20b746ba407b802603ac4418099009a16240c5800b0aee0644077892700fe217429683b700f6157435d8713263e248c260842080f703ac00980ef124e013403d818f0316002c00c82311a4e1c4c05d892281df01340c58191076e004c075809901de501407f88830d6a247c07389a3122d03be0098883003a002c076885d0f86456448f40eb80f6000c38a88990a561574001804d031e062c00580190e2e225405dc68b012e161a03ad187009a062c00e800b032203cc03a8f56813300340c78191009a0e7c1bb80130b12161400e800b003215dc04c88ff077206dc4724099831e0644026839f06ee000c1d3887e80f7013403b84890135010602082d880ef063c0c5934711b101d62c4857708ae1aea009c04d0026062c0c8807507e20edc2c4857708ae461c35d407580ea003c035818f03164d641194075801e01ac0c7818b1f02161c91d83f11a39004e007806b031e062c005819100260ddc03a807b225a4a8c481885700ee4f3c43f806707260b8a03dc18f0322003c035818b1f0201ec6f44075831e06441bb800f00d601d4952818f03220ddc48685850afe193446b80990c763e8204cc18f03220ddc4868585031a15fc32688d70c76404413c8f7480eb003c035818f031606441c3807500f63cdc1159359069901ee03a800f00d60e1c0c7819106ee062c1a88aa480eb003c0358387031e062c0c88f891f223c5a031c0a90cda4cf2011c00d031e489200fd1d9033e00dc113401b801a1c2c4b5852b0b810056007806b140603ec09e8a7f02722a843ad873902a5003600a800d00350056006801f002a02ea006c45f0019007e006939700c5006e011889b000624a2006c00d0046018c25f878f225a15742968015003626740be880f023a221448c89151036240200dc063097e11d200ac02300060ffa006c00d12761c4c011893c801b008c03a800d00f6000c421400d80c64174026800d0b06007c00d8575002a003c03592a30c6a0264311807701de1c243fd83ef020e18740d1811b021a05f487385fd0752340c42a84a7109205bc42c407580c61014006801b002a251482e8931081a225c0018925001e4a8c04c8077115e21b2011c83b004603ac03a811d90c2000c42440db887a353204ac0e5070501d6011807501c2225c03dc717110901d60758063080a003400f857d0aea005403d8075012a225c43a806510ce4e2c07788890c02282a04ac015001a03ac03d80750046000c4608065012901ee0758063001a005403d80770a5e17ec25d832e80f7008c03d8003125a025601180eb00c61014006801f10ce4e2c0778915084633b203dc02301d6018c202800d003e006c00a888500f60604433852b27162694448888910fa019c19580fd023a223203dc0eb00c61014006801f00360054433938b01de224444691751111008e01190ed07d5008e007800d0036025403184090b06101c10d802308ea0c2408f84a48047) (ReplayFast.packedGroup 6 0x1b7c167cdb10452372a127cdc10452369a10dcbf70e39085e007804d049e0fbc46a8146813f0acc0078bf7009a1a240a5870907de086c2c3409b842e086c04f809a858b185409540cd819a357a15ec2630e11007e00f88da84a3003c1f7825103a90a162bc828485271c1c167870a850b16041664193a0d646240c942698e2e016602c801c833706ac0cd40d98a3203620e6c3df04d10646009811a82570184007411783221a8407740a1839a22c204ac8810039022e256840d06ba02f4050906680b344b438a8003009a016469384bf012a022c44c8a8105ca054c166812b0022258c14280670006349c25f8a81094e0af408b80df263e102c22387d505250af6001873d0fb20a4e2018a3e825710a40018a7b149e0eb4364812b22920b14502412b80060a4c52789630d4e147403380fd18d62882045c08b00b102560458a7280b31c54001804d00b229cc443852b05b1016638a800300b229ec0429199097e29d4095895b00ce025439e87d9080628da095c04d00061c5453d83db11160b5c35986af059a15e409540598e2a000c1ed82dd150a213c4b182bd229228140818a8102e20d7c169805885bb004c295804d05b10b6e3f187cb081a15549c942d985ae1abc35985e705990b5e295804d00ea1c2c86f82cf8de6047a166c11f0597046c38442bf95d212a457a42bd80060ec451f42b79856019c4e542b59856000c53642b18d4a342a157c3a3146501ce138800300e50ab601b803104c90a9e618800314e50a461138207247509ce2f2939912d109c63d28870815b02b41264221897e0882126c4bf020608860078217232e09320d3c221034e0a441398cde815b12fc2ae878f09fa13fc8d380ad093e153410b8212815b059405682d328650886110827085472ca425a8b2a8537465c251429185222a9c0d3429380060c945274291954e2682146c1b903821a8a142c003066e0cd44b1428192d64aca139c0c11995088605f822084e3358c0618d5a84df16342dc81d30bbd08865538ddc827b050c381869b06fa0f3c95d406b827a01aa0cfc221033d0876110821c828b08840a242638442135a00fc221003d02b611080ac8337066c0354209841201aa007c00f00d5051e110814684c3088426a41fb844207ea12fc2d700d5097611084e684b70884226425984421ab212bc2210925094611084e8849f088417d424d844212ca125c221125d092611089f084870884852424184422dca04ec221013908fe11082928247048c035423d8442426a11cc221133508de11086c48467088440541b1844206c2118c22128a508ae11090a084370884a0d41978442065a10bc2210c3d08561108ab084270ccc035420d84424ce2103c22126bd080e110881283df088497441c184424bba0dec221107106ee110919a8373088491a41b5844246120d4c2211aa5069611090b28347088484741998442420a0b1c2210ed50586110906e829b18ac0354141833201aa09fc221214504e6125806a824b090c0354119849a01aa082c23d00d503fe11081a281e7088415a409b8442085a030c22104350156319806a803b0054006c01d001a30dc00e815902aa129c0068a67026a01342ac80f30d52015404d84c500c2188438486ef102230f425d9205185d01862538113211a2c8c61e405582b2299c09a86a90232055402a804d0d6a054c07f87090c420184089938081ff1bdc08d8011029901860ac8a67026a1aa408c9135024a055426186b511d2054c29684a700aa013431086fd086630bc28d86c10d6a132c082839300d605040088061274647fc07f8ccd18fa1d5c3ac87b70f8e10ec23d410581464aac0308e07020a0fec826411984e20604585811881e705640aa8a67009a01d438586f70c4230340898c3d097630bc07982710302206c08cd187013503ce53380f311d201d437b8c0d009a1c2c379854b0a5a05344908389020a43dc2d6936f24f903ce02a8071809a006a006c15900aa000c38a88e908ae00f40c0809b14f24664253852b000601340388a71081a03cc030810522e614242d186a9001a0d6c38487e30c421b9a079c40d0aaa000c1d58a5b0dee1c1c38486a90c420d6c3ee87e320f61f2c87d854308ed01c68cc84a70766000c02684bb14fe11ac054838f00d601c4891811900c21b2407f8325208a06949e0830f272a296c15e875b0352109c9f9831f0fae03cc92b86cd0bd6173a08cd1730a12144c2d186af027d01c605487590faa3be40b0401d80aa013408c80030e2a23a403891990a5600f413884a7013604e482e8a7914fe1554235833501ca058c3e4847d0c421c24385854b0dea1aa44c4801c82c7146400191210372435c50b8b1f00c104e602a81190e2a23a401e809b000601c4138813914e104f637986fd036904e64278a7882332b7409c8119009a299c8a4827102c6038c2ab814f027a1d320b1c4d3026604ec60686f70e0e1c2435485a906861f94394828d079e0dea09eca6711d21f8489f4119823245244e741198a56299c09c8557098a1464071813d185e30dc82e8c3d095a11ac0b185fb163e018436480fd037644843f087b702321e1c26d41bb809a1d343e4915f08fa04ec31091c91819058e53385ff02c602ac5da41b98a3244843f085250fa213720b1c065095a104c39987370fb2448460a84f7023104f607185570872)))) (q (q (q (ReplayFast.packedGroup 6 0x30e2110c7130cae082c0af80e1040d085e10582070cae1c4c001815f03320a748c381811a4e054c106804d20ba287c41580670d3a1a9c6678cd919ae0e2424886fd181e050c5a341b38ab2000c235847d0f8a1f644f992568333000c32b80e30a32085c153905d187e066461c846b237206cc354813b00ea1bdc607421781c6000c0c98c38841b081c00187130c762eda105c713040e000c8a48adf052e30e2103c7170e2629a20d9c0e3098a15648af8b0b0e921aa48f286ef00e906c693086bb256648ba0d0c02710964b0a0c7c18b031e13d20cccc3f096223a207ec6a901fa48620c8c6a908b106262ac86990b7a037c3e286fa830b00dc0dd416f8d3e05bc0c8417982c21c220b7c0110d75052e61484ad18550516367863c82734aec02041319ee63e7c72481a1204103d67088e01046a36aa072c0e501e900a64cc8df925fe37ec0148ccd289605146e04029a5fe26640148db90127079c8d7872d0ade4be2014cdfb012600a4200858d133206142dc804704fe04e40d982ff1b8208b43058279041637c46f981990262379a049d2ff133237d46e08093028b08b46f841398ee61fc43b687b108822034311826e82630b04161905e8083010495f412f83f21baa089ca270dd502ce435800310d1008602780208163079c15c409f882a0a7c62040938b6604e2048c2531906089463c406381662734001895e80b707d43754049828a320a01dc34b031100160078093000a012433f867b029600ec098820c80770014024867f001e016c048803b00c60354049814b013e06fc33d824f026619f432b83db05fe1c6c41f88030f2e159c1a38439213e04fc103803102de23f2024c05b0076012203bc0310419012603b80b101aa018c0078091012604bc04f80050316012434b85e90c4e0a4c08b82d503110126002804900ee02c406a8063001e044c09781bf0cae024c1ed8687098204cc84f85b702f2067e6ed82251b8d05e62c881788227044c6e7417982f2177203bc0b101aa018c007812f037e001432b809307b6375c705804900ee1a1c2608133213e380c2c887fd02f320143f7871a80ef003c03b86968267372c1428e06825f052c0494113825e378a058c00505c6024a002c0930122016c00792b30466052c08985b3026622ac0fa8b450a1604fc002800702fa4664058846c8267003c04980910466007402692b300c603541fa8133033e375a089c09303160244007824b023608cc026806300b6035408985b302f1067e04f819f05da099a0cfc13318f2027c0dc825521860db40b14179801e0fc404f8075049206e483b801d04aa04ce3338dcf0cce04be1128e0a8227024c0c58091001e092c08d814b04660134031805b01aa00740be80750b660fd412481e703ea41dc1bb831b02262abc32f8e0e82272abc70940fb9c0209446ec40938122018c02d80d5001e024c1f983f10362096c38780a99c0237141148daa8127035402d80630076236a048c5a10b5a018c02d80d5001e00ec31681a3003a197c048825a80c7016c0be861500c6024c295818f05ae179c08640938c2a0a0400740638256003c0bc861500b605fc00786210b521bf4959819f0442085c049806312c6281453d8a8114e602a4256898f00ce04ba031c6a9001e018c57a8aef15d20afc2358559211a11f405987cf168e1d4c09982a480c704d407d89e11892315c03384af00c503ee09a86a9009a003c08989e7189a03ec1b3851d00ce02cc1c9831c84070c1c6b3870f1ac1051663c822f18e9016e007805b0c2a051495985a9222e080c007414580b6003c1268703072e0512126c05b261a0ff41fb932106d60b7a02dc05b001e0e7402680d5049a003a12dc25b1c15016e02683fd003a003c02d85ad0466052c06a81f51b36197c6cb405b809a003c06a805a84b7373c1148db481770ac411780bb1a1509461128dc4849b052c02d421b9b9608b470f4099813237c20d1c2cf1c0d05e688b82028137132c04d412b80921c4c00e409186c208ca03dc04d05790126024804d07fa003c5fb809102563674344807a82570244024804d07fa04ac3448d9c8257012402683fd0122003c5fb91cb05661b5c6ce93290b4e096c8f94091809201341fe82b302960124048410785c20b6207fc00f034610749cd841f0ae203fc003806081ff003c5fb85868123003c026856317ee024400cc01911b502462b0878f009a085c0498251058a1bf404888ac813f37046ea82251be1012604f812b009a0fd40be800f04360124126809304ba080c0488371115a1572024c21b013e003c5fb804d0092236c007824f00ef07041324049801e2fdc026809f11b6093c0e0812b0cf6086c69385ad07ea05f40bf8179009208940618dc88093013446d81c102f2427403b86d71b7a376c6ea8ddd087e1b6c1339077051a06241a780bf1ab6513c0249033271603fc4de85e9020d086e026809f07ea003c5fb812b097e1a1c10d824f8e3a2fdc1278dd5044a3702127c24f0dbe0a161128dde84372fdc049820306de31fc36f8c88825701340078bf7044e04ac348861b07de0862095c00f17ee01340ea85a702fa089c126809300ee0a142d3800f0256086412d80910bd2047204fc09f04350b8e159814a85c30c6436f8099813237ea16cd2ab0631093e36f8dca84370acc0078bf7009a052c10b821b049e) (ReplayFast.packedGroup 6 0x1efc17786ed1d5903de02685ef060624e207ac04d203a18dc81086590b261252036c04d1c12013480e80511f9203fc07b802b011a41c47b980471ea60714013927b203210fc7fd80f500da1cac1b98287201e06d43df40f7809a3d4c01590711ee607140138f9f0b0e020c07b827d259a1dc4397860d008e01b425784b9115103fe02680511f9218dc002868f1269014602688c680570134724802b1f92014405e8d4481ef3fec07ac04d022a0694756409b809a16940c1902109e64062028c04d01aa00ac92c84f48057013406a8e491ea6026c6a2802d01e204147cf90810ef21d9439080f5203a03dc7b980512662408422a8ffb0b2640640ee802b206d03de0268911259d03d602680f11c9203540828f9f21021dec3f982830c1a026c6a284830956408407a86570c8a07b42dd8f7281eb199400e40f197ee035204dc04d01aa39247a98bf7009a04147cf90810ef21d942d290210136060c075d01909e602fc80e409b809a026a06ac04d1c11026e0ed8ffa813307847fd4091809a3bfa047c0030a1d021e026808e80d70134385406188724402010c02d0106008200fca6114d213642a0401b809a05148c8806a8013002403d80090c2a0b74140400997ee0b740048015800a24d2004c04d08ae14ac00288db044e0a444a082590012005437b8075027a006c86781808037005402682270dee236c12c800900ea04f400282dd04c20f5c1024015809a001416e800d0016236c4a08457010e00541d080fb07a605a446f4015809a236c12c800905ba09841688005001a002c0038091044e007c29580130d9e006c0a280eb108a090486180fb064205ac0a44005800a005406a800f03f601341f7809b0b0d00560308099002a003c09f8007000a03360268178813300540078061235e08ac066809881d711740864099802a003c009804d000a1c2c04c81b10a561172066c04d056600141134061801e2fdc0304099809a0b2a030c00f009a001403d8586802b01340758005009a46440078bf700c205fc0be85710ade003c02681d50b0e0c641f881a9002a03d404c8107019a02b4159865504e6080c19c80f10f0901862b7800f00c216d45fb9187001e01340ea8319002a472c15980fe80c3461c2b8856f001e013406a8587063206a4066812b002a02b410c806102e6005c1238307009a03c409c4015809a161c00a90b50cbe19ac71040f18a56173206fc68b1a4d036e7028e1b045a3722069c0d31a9640a4220902c81a7034c6a484432055034e21f80da814b3f2481086632049028e051813b1365028e51689f8813f2a140018c42810b30e40018a7a80e712b40c44071933e0ef44dd4063809a090c11340118d721ac400880ee80b709c438a816c806f14cc22e400b8332057c005803700b6037c07391490a560134001865715b6018c1508393010a2fdc0518dd717ca0aec367812f219d018e0018c2d002601c435980630eb61ce4042815100d62cba031c00322922b6c09a919d1765016e01b91490016057c8cc819900c601cc04291490006155c28a805b0dee01d435484dd0bc62b5c5a78bae80b714542ab8013009a027c3a687e100b6137204fc5572292000c04f92fb1591027e2ab8135029d01c6009807080e7057c0cc9199001600dc8a480031852018e253800300c6275c1e08bac80c7000c02a8adb07822eca02ac5590ea241ac20680a4806f002c0af81990006068c01b805500c6271c3a88137032604ec1c9862110de26ea02ac003006e15640af81990346002c8cc84a7009a195c02a86f70e1201d431086a900e630b4033809f077501ce28c80d280ab00dc001815f0332068c07880130016013402a8c2d180a1464954805b8d52006a02ac00300ce016c60583890ff100de0af80370332068c078800b010a000c6148003139214542ab80132332129c295804d0006195c03380730226301c37b886f00ea2ebc0a680550d520a6408681290e4610bc07b851118d23254097807c8227155c09d838925522d8c1788e6e80e70a8443c405b862219cc0c94037809a01cc11b8259033a00dc0af8199034603c400984570a5606041508c711aea35bc043805b0dee050c3d1812880e70664005815f034603c408981cd00fa01cc66141a38006083a089c0130e3e01ae295804d08ba006c35781b68017057c0058bf70a560134009811300ea01ac385411380261abc3598513036d002e0af81990016195c0d181130316013438585ad0365044e295804d03de081c3668113286d081e02681ef0d661abc0c581b712822d120f7c6b30d5e062c2fd85eb047a06da0d1c04d02be195c0d185f10bf617ac00981b302361abc0868709036e18540f788da8347057c289852b009a004c37586e50d961acc08681b702361c2430a860f0345002e026909d084a001c01c800b0e12161c37a86f7043d002e32b804d1ea2109400581b30d5e00e48cc8453213a144c0db80ef046618540d1c25b0cbe068a0d9c52b009a01d4385811b049601aa0ccc15f0cae004c01e415f840e1c4c00180cf8cae0664338866b0ce6082c0af81b3187e417450f8067019e1cdc38c91210892088471741b38e26195c105815f040e000c02681990c421c2437b8c0f0dde19c432d88eb1871066610387130006066410b8c3e8333082c10386570e26000c0af8199053a349c253820d0366)) (q (ReplayFast.packedGroup 6 0x284001897f0a5a04045988b2b01762ca42ae9149097e2a4459683a502e20b4c59040bb800a028400181010175041600585fe8203001400580a0817744b459840a1800a09a450640918142024422180bb009903fe04e821d008503ee08d8074809b01344854019809a006207bc04d04b503d6026813281e301340c740bb809a02ea024c04d0091036e02680da81d701340d840d7809a0b3206ac04d04b1034602680fa8197013406540c3809a06da060c04d033502fe02688a2817b013413240a9809a02a205ac04d11bd02c602682e4814b013411340a1809a088a04ec04d03a9026e02693d8813301349dd4041809a0102048c04d1e39020e02692b4810301348c84079809a236a036c04d190101760268e0680af01347014051809a1c22025c04d1a8d011e02685868087013427a4031809a0df2017c04d1a8100b60268d16805701341bf4027809a338a012c01d0012057a006c15f0019008e0268cce804310dc844400f809a36ea000c04d0042003c7e48001204a008c6a280bd1c92382424b899280470134010800f1f92000481280d5005a008c24b84bb1c922fdc380820903e207a47fd90211ee60fa433b827a804701340108023001e3f24261845b204219dc00e4023809a03540168021001e3f2400090250cae1a04260902117ee49e438082091c9207a47b98ffb07d209ea010c04d001e3f2480e8e090182392406180d6801f00140268e09009a02440108d4517ee01340078f731ff6073c0238001204a22ec7cf81191ea6008c81080251c9201bc8078279060606b43b6876303063d7c17787bf20323ab4270853a804b013445280ea804701340e985a50ec20dcc2b487f7127e3922010c04d0122003c00090250042195c341804d004a40847fd86df004500960f9802e804701348108ffb1ee600b4000902511763e7c7a98593026201bc0dd8025201d00860268091001e3dcc49a804d0002409445d8f9f0232008480e804d1ea63fec0138023201d009e026806f057239240fc90210b2619d44874025809a3fec011c02500463922012c04d1ea63fec0e1830300963d7c17787bf06920f8c7564021809a04647a98001204a22ec7cf80211c9200940138fe90cc2406448888a4804f013422d84552042071c80c4025809a3d4c0df85691ff61d847af82ef03063ab480c845506a90086027849724cd003e026800501e2003c7048eff009a04147cf8001204a07446a2868501624fdc81088d3037e01340009025004239240218f530b2600940c08111004e0682012c04d1ff61b7c0009025004239240bd8025004f10e4220901906c245ba012c04d00863d4c2d287690fe21d9c3978761004e164c7fd80250bc23ab42b5818701a234ea010c04d0b921c9c3278586801f01340788005000240940e88d450b92407405f8e4906ea41c40ab81ab20423fec0a28976800301740268fc90002008480e802b01820ab470481bb1c9100060268e09009a008480e802b02323f2400080c11c910006026802b02323f240928f9f04d61834010901d0cd2015c31b80311a8a014481086930b6e003c0f48ffb1ee6000410887830ffe1fcc155904f066e12bc2b3400f801e17fa028c02b004207dc0284031809a00ac08c8030804301340108d4500ba00c67e48e09017a392404185c500550086002804d005601747e480570c6e01b47cf822704d601e404180211ee616ec04081f7204202947fd86612032164401880010f061ffc15583370bb900c6026802b00ba01b41138079006206ea040c04d00423dcc03c804f00ba3f240368f9f0c1a089c01580310c6e2284459843908aa408405290190b2206140504021809a00ac0c5805d00da089c03c8021006232fc0f48345265e14c40804079809a01740368f9f005600c47e480571c92020403c8f7303d24cbc0f5843908aa408480c859125a21ffc84c809d118501e60268e491f923e7c3068057005616eca118c6d0ee607043f890211ff60c04031902680db0134015806d024a3822036c04d005600c402e8fc9038240842db806d03d23fec7b980791c92026481383010ffe0dcc0fe81af201e3f941b58196813300ac018821480f30134015826d0ee61fc41808215204d01b6026805d1f9208fc01581c116c10176026802b00ba3e74704405d809a015c0158f9f00ba07cc0fa81e71ff635148108f731192011c13e806d259a1dc43b9872f0fe201e480c859108821784012815b1d5a06e481340798b6600aa02ec04d00ba00aa036c04d005604647044057809a00ac02b81bf00bb00bc7044057809a3f240df80571a8a3fec0f181c920424b7c7b94057809a02647e44051805600c4731804f00f214c4228943a805f00140798118805701347a9802b005e015c0df80511a8a013c02e81d50b0e0014046806d0169017602681bf1166251c8104051809a077c0eb81c500a1015e026805d00ae3dcc01581d501ea2fdc04d40f5809a035e93c8d4480af013402e8fc9005613d404888cb201e09d40178057000a199c25f89368137013402e81d51f9200bc7a981cb1aa2026a02ec04d1dfe0134015806f00b901b625f82b880a33f2481090711ee500be026802b00a235147fd8023809a013c7a987bf05de004c756802f01ae008c010858680a301340158f5300a23f2403680f520e23dcc7fd85bb01ee167c2ce9019204e) (ReplayFast.packedGroup 6 0xbc95986110b6601d4124800901d500be01180bd0d0e03d4260802e809708e405a402d81be4e6a013c027008a06ac1008bf7005a0174896802f80be427c2208056805b2fdc01140278cae1a2434686830002007c033802d009600bc3048289004e264c01140678d121a346938045035607d42fc806b00be47bc5fb80cb087e015a026c461009a017a02dc44100bd012603c8049028d010e03380e2807303a400189fe806b12d4015ca790006041a010c95b0006038a00fc01f20ba017a00fc439015a00ac00f80210086011c5fb8082805702b425f8d27003e008402384bf0056478c01c842d021100c6034805e80574e2c02f801f0042010c02384bf2332022c2ae878f00a2021427f852d0dee127c24e803517ee01bc341825f01a6016c022811f0bb603140958cf0803f007c0c58021097e01ac10985b10259007e018802b004212fc0c2801f01e607cc7ea84bf004200ac0188185003e03cc0f9919900be427c026868f003e08ec06d8029043612d41f286df0221007e34981bd01490016002801e801b0014006408f800a023a012c0050049028e00280a280170014005405b800a016a099c00502bd02ce00280b282630014157412f800a0ada03fc00500fd043e002810e825700140ec4129800a1dd2091c00510d5047e0028844823b00141a94119800a05d208bc005123503ce00280f2822b001415c4113800a30ca088c0051871042e0028be0820f001461b4105800a298a081c005187504060028c3c81ef00145d840ef800a272a074c00515b1039e0028be281c700144e440d1800a26ba067c00514a102fe0028c068173001452140af800a2982054c00512ad026e00283d4813300145cf4091800a2eba043c005176501f60028a3280e300144fc404f800a2af2020c005156500ee00283d6806312fc010855d09fe022c24f402b897e4664896802b006211bc01d81f703ea17140d3403b8b4e180c2df85c3094500c625f9197093d00ae25f802b0aba14b42b186830c92191c2d38021000a126c0c58181015e059408e92cb0b8a0292015c0ad005644b42d384bf2332008405281f50c06022c942402b897e008423886948043001425f80210cf6158c14d803102d2349c1ea8e3d136e1bdc2ae823909fe12742a7802b013500c625f80210cf6417414d85a10aba13fc29691a70062013c03e91a50bd207dc0438117008100c6010867b097e157427f849d0a9e153427e803b017200c201dc4bf0042157427e867b09fe12742a6886320ba349c344803b136e2fdc05e403b800a4e6c4db80bf17ee067c03c80d107ba03a40b1803a8043001425f80a91faa017c693939b009a008433f829b2582158c03780d30aba46640aa84ff0a5a059424e854d006221141ac80c500e20154603838b136d008600280a9019e026425f86971faa349c9cd855d09fa13fc07180910172039c1ea83d700420b249a140e7812212fc2b18099015205a487b81a68043001425f86970ac6055437c84bf02d2059c01081a6812312fc0548fd51a4e4e6c34b855d09fe02444db402180562c04010409184ae0242067c18d0316033a071c6490c1e03ba04cc4bf0d2e192430780a91faa349c9cd805f01a6038c2ae919909fe14b4073809901df048c07782570b5a0242073c005097e02a47ea805f1a4e21141ac80c500e2015448b811e81c712fc34b85630aba13fc28180e301ce05dc24f40e7899e16242b986490936059408d855280ab12d402a40e3800a040a015c005005600c416483d6819f07940ff8044815325444db897d015219fc03c8049017102a625f878f05361a5c960806f01ee1c3c05440b9828e26da041c1ab0e01006600c808281431ad403a40918122118402f409f800a295c0018c0881171534028408584d2001404280cf11d102160028a69010a2b7c0508154810b0014045817b13a244b40028a69010a2edc02f899700aa027c69384bf0172035e05580dd0e8d022e0029187013e022c05c855f010a017c27884bf0019022e042800514d2461c04f8557176e0bdc47491cb00be022c21540b9800a2a040018c3e810b001404240a1800a30e42ac84bf098230fc02f80730142310a058d12d00bd029e37b8050814316f420687c5272501a6034804480bf09a40028a5f00be30b40058c2f01420a9c00285170d565074954839305a63012050c00514be002c16e8c2e80bf001429084cb01422b54080891300be042c0a980b1014e1ad4006939701ae30a407186d3243e10ac839828b051e171c4db8690814f054c415405f800a028456a9149000a04045ef83c30d92244c4e380a707ce4e5c61482a701c6052c0a980b1015610ac05c86430eba035c145805f0f4a0cc42f49214814f0014489803d0019028600280e7014e30b49c880a081cf00140538c2d02b20d4a053c00502b2297c0058c2f020630a407180e70d31028608080a714be04d40ac919d0eb61f5c00681550206129c61480a101c504060028bac81c7001415a40bb8bb212e483040a18c86495a022c0050142041400280a10006038c596810101762ca4088807d0f4a0114595835d165e0f9c599869d06ca3332071c0050142000c05d8107165204040898115272e2cac597805581c6015208ac0050142000c0838101022201f43d285ff05720ed46974113800a028425f8104820f00141514101800a))) (q (q (ReplayFast.packedGroup 5 0x360018009229200340058100801b000c097805f01de044c02a81030d4e1a74011808f07260b4a004c027001a00640228009225a02ac14a802080330014013801500320074169912d136e084c0d580c104be01ac07886f3023605042f4816f0d761a749aa8691014a23dc329401b8026006a013c009002a02ac00c801d0cba011414a90f9004312b4018805f0192458c19f401985ee0026004800b0055002600a800300320014169912d0012452405f805f0fb6010c16384af0e762374042865d0089006603f81350aa202c200ac0190a5a436c0108481005202dc019802700fe00b400a84c10242017a019c021005200cc321801506f100d6260805e8067008401481350156000c085855908d6190c00a848f22d100b601d80ab004e01fc1e181268053002c00e40218016007405880030016007400f8113096a006421c802102f604644c99187020600cc8fb40218006002c00e801f01ce0f0c00a80b7024600e401d813527aa0de46b0937d0eb609ac5fb843705160a5439c8e39008a031c09286048033002c001801d003e006401080e70226005436483c3225a017c28e80290206349c253812f13161cf43a1882f0e721c4413b81948053000c00f805502250086005801d0006008408586c9078600543218711106e1f5c00440218032002c00e80d701610066005801d003e000c068802101de005409080b0802b1bbc007c005042500268968046800f015c00e400597ee00640028077001d00165fb8015000a012404e400580120014122805102c2001c06a4009802a2fdc06a803f049202942d6800525661bd403a800924c1001600a80050052014403586f50dee087403180fe8053001400cc01500f60292002c005001f00545fb8048800b003c1c68393225a007c00481fb00be0414057800505b6150200acbf7002a03cc00c81f303ea00d4026802901b644b4016804a8053013400a80f3003207cc00781f50d1600a410d86df00120212026c01504c601343458050809b00d4079801903e607d42d9804a8033005401a801904c62fdc028868b009900665fb8018809b321c0a34035809a017c25784b5097200d400f808902250136253911c8097385c66a8e1908c2016a023c40300bd00be25d805e804f27d4001804e804b28e400180f6801f2fdc012800f004e01ec0234027809600bc34586890099003e017823100ce003c011802f00ba074c0134067812600ba025cbf7005e03cc0df804b00ce012c03d4067808e079c013c0270029015e04a80030251012e0258015005d012e01780df225a4e6a017cbf7016a00bc052808d019900be05a802f047201e2017c5ad0096) (ReplayFast.packedGroup 4 0x7c01880dd067d00ae3e985e306b61aa401540078cae001a01ec65702290076058801c805700ac00e40278692028a00dc01b004e0072012c349004900ee053801a80731bdc00d4035806a0072000c001026100a600080f8804b0004029402180021eb200fc0010209005e00080b8802300042a0400f800202a2005c00100f90026000807080070004154829900f900060018031005200242ac80390a42007c0588021004e003c2ae801b0dde129c09d8389242200043a4874d001601b43d091e508e60044070874a801700e429080b124d2025c00b803a801300e4290800b003a007c2b0817b0012000c0128073008100ee01c852124da03b4030931e807300a400480030162009c00d813b007248140434039800600c2019c01f0039009600480248063024400480ae803709a406780091462000c04c4005800a006a016c3e7007900ae010806a804f00141694023800a0532010c005136d00662f5805e802b17c402f401181de000c4ae400d800a030a004c00b00420034004801d003e00e40018117022600641a4809b021e0054002912d042626dc02f86f500d602cc05b801123de040c2068e4a80430064004801d003e003401c8003021e03bc3e1811d020500660048029000a007c169809e801b003400f8028801b0034005912d0039)) (q (ReplayFast.packedGroup 3 0xd6c01e802f0001001e00a8013001a00b40088555000e005c00c803901fa01d200cc013001a00b40088007002e1b240128595241a0362003c0150a560014367804500ca0ce407288210e7e001c2f181910dc5002600d8008802b09a4018400988ae0212000c001003a00a405b8e40800f002400a801901f500060038000807b00f400040038006000201ac0bb000100ce246800080572d3c000401da5aa000200dc7130001003609980008013020435780190019000602c80330002007402c803f001e00ac0048033003e00c40b8801a805700cc02c801f00620564010943d230e00d4008802b067d00fe00e803300b2) (q (ReplayFast.packedGroup 2 0x342ae800b000a00bc3de8035008900463ab800b802a178c89c80010012001c00780210006007c0bd8027021e14b400986f1001a1574016802f002241ac1ad82e705f20d5a001c03323c1000600a8039000e003c009800b0a5a000c2b0800d0aba00ec03a80a12292008401186a9002200ac08685e3006e) (ReplayFast.packedGroup 1 0x269000e003c000852d001205ec010810f004e000c00f8011238a057400b84ef09ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29537 : (runProg 6 (evenMask 217) (s29537,get4 s29537 0) p29537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h8 h16 h26 h63 h64 h72 h78 h87 h90 h92 h102 h112 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29537 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R Z7743 u92 92),(R u1 Z8 1)⟩,⟨(R Z1039 u92 92),(R Z5067 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5695,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2677,(R Z7001 u6 6),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z206 1),(R Z4148 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1163,(R Z5175 u78 78),Z1163,Z1163⟩,⟨Z1996,(R Z6065 u6 6),Z1996,Z1996⟩,⟨Z2872,Z7223,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z542 107),Z4516,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1362,Z5316,Z1362,Z1362⟩,⟨(R u107 Z2229 107),(R Z6774 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3193 126),(R Z7368 u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4944 u102 102),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1519,Z5478,Z1519,Z1519⟩,⟨(R u113 Z2515 113),(R Z6914 u6 6),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3533,Z7573,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7787,(R u65 Z34 65)⟩,⟨Z1095,(R Z5092 u78 78),Z1095,Z1095⟩,⟨(R Z1780 u102 102),Z5735,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2734,(R Z7031 u6 6),Z2734,Z2734⟩⟩,⟨⟨Z300,Z4196,Z300,Z300⟩,⟨(R u8 Z1217 8),Z5212,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2046 u111 111),Z6298,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2928 113),(R Z7252 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4568,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1410 u92 92),Z5363,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6807,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3322,Z7421,Z3322,Z3322⟩⟩,⟨⟨(R Z931 u90 90),(R Z4970 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1573,(R Z5533 u87 87),Z1573,Z1573⟩,⟨(R u113 Z2549 113),(R Z6933 u6 6),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,Z7602,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3890,Z87,Z87⟩,⟨Z1126,(R Z5127 u78 78),Z1126,Z1126⟩,⟨Z1853,Z5775,Z1853,Z1853⟩,⟨(R u63 Z2804 63),Z7115,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u8 Z363 8),Z4276,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1257 26),(R Z5250 u102 102),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u112 Z2092 112),(R Z6713 u6 6),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7296 u16 16),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u109 Z659 109),Z4660,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1431,Z5405,Z1431,Z1431⟩,⟨(R u45 Z2309 45),Z6850,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3434,(R Z7444 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z990,Z5006,Z990,Z990⟩,⟨Z1589,(R Z5556 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2603 113),(R (R Z6961 u6 6) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3656,(R Z7649 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4084,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1146,(R (R Z5149 u78 78) u102 102),Z1146,Z1146⟩,⟨Z1886,Z5840,Z1886,Z1886⟩,⟨Z2846,(R Z7183 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u26 Z471 26),(R Z4408 u87 87),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1314 26),(R Z5277 u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,(R Z6738 u92 92),Z2201,Z2201⟩,⟨Z3076,(R Z7332 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4917 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1495,Z5455,Z1495,Z1495⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z6893 u6 6),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3488,Z7486,Z3488,Z3488⟩⟩,⟨⟨Z1006,(R Z5033 u102 102),Z1006,Z1006⟩,⟨(R u64 Z1632 64),(R Z5664 u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2652,(R Z6978 u6 6),Z2652,Z2652⟩,⟨Z3710,(R Z7695 u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R Z7763 u92 92),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5074 u78 78) u87 87),Z1044,Z1044⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5710,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2682 49),(R Z7005 u6 6),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4156 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5193,Z1167,Z1167⟩,⟨(R Z2018 u47 47),(R Z6082 u6 6),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2879,Z7229,Z2879,Z2879⟩⟩,⟨⟨(R u107 Z556 107),Z4528,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1382,Z5320,Z1382,Z1382⟩,⟨(R u107 Z2234 107),Z6780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z7399,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4952 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1525 26),(R Z5485 u102 102),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2519 113),(R (R Z6919 u6 6) u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,Z7579,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7797,(R u1 Z39 1)⟩,⟨Z1100,(R Z5096 u78 78),Z1100,Z1100⟩,⟨(R u43 Z1789 43),(R Z5753 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2764,(R Z7054 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z309 8),Z4216,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1221 8),Z5216,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2050,Z6318,Z2050,Z2050⟩,⟨Z2946,Z7257,Z2946,Z2946⟩⟩,⟨⟨Z613,Z4580,Z613,Z613⟩,⟨(R u26 Z1417 26),Z5373,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6819 u92 92),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3339,Z7426,Z3339,Z3339⟩⟩,⟨⟨Z936,(R Z4975 u87 87),Z936,Z936⟩,⟨Z1577,(R Z5538 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2553 113),(R Z6937 u6 6),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3617,Z7628,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4052 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,(R Z5131 u78 78),Z1131,Z1131⟩,⟨Z1862,(R Z5793 u102 102),Z1862,Z1862⟩,⟨Z2819,Z7141,Z2819,Z2819⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4331,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1293,Z5258,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6718 u6 6),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7305 u16 16),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z665 u78 78),Z4712,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1466,(R (R Z5423 u87 87) u102 102),Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z6856,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R Z7450 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z994,(R Z5013 u102 102),Z994,Z994⟩,⟨Z1599,(R (R Z5563 u87 87) u102 102),Z1599,Z1599⟩,⟨(R u113 Z2614 113),(R Z6965 u6 6),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3674,Z7656,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4098,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1151,(R Z5154 u78 78),Z1151,Z1151⟩,⟨Z1890,Z5962,Z1890,Z1890⟩,⟨Z2850,Z7190,Z2850,Z2850⟩⟩,⟨⟨Z489,Z4478,Z489,Z489⟩,⟨(R u26 Z1318 26),Z5282,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2206 u110 110),(R Z6754 u92 92),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3102 u92 92),(R Z7341 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z758,(R Z4923 u87 87),Z758,Z758⟩,⟨Z1501,Z5460,Z1501,Z1501⟩,⟨(R u49 Z2495 49),(R (R Z6901 u6 6) u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,Z7507,Z3496,Z3496⟩⟩,⟨⟨Z1018,Z5043,Z1018,Z1018⟩,⟨(R u64 Z1643 64),Z5669,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2661,(R Z6983 u6 6),Z2661,Z2661⟩,⟨Z3719,Z7703,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,Z7773,(R u65 Z25 65)⟩,⟨Z1065,(R (R Z5080 u78 78) u102 102),Z1065,Z1065⟩,⟨Z1744,(R Z5717 u102 102),Z1744,Z1744⟩,⟨(R u113 Z2712 113),(R Z7012 u6 6),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4166 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1205,Z5198,Z1205,Z1205⟩,⟨Z2025,Z6174,Z2025,Z2025⟩,⟨(R Z2888 u128 128),(R Z7238 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z565,Z4544,Z565,Z565⟩,⟨Z1397,(R Z5328 u87 87),Z1397,Z1397⟩,⟨(R (R u107 Z2241 107) u111 111),Z6793,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7411,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4957,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1533,Z5495,Z1533,Z1533⟩,⟨(R u49 Z2525 49),(R (R Z6924 u6 6) u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,(R Z7588 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7813,(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5104 u78 78) u87 87),Z1108,Z1108⟩,⟨(R u107 Z1827 107),Z5758,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u126 Z2775 126),(R Z7065 u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4230,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1242,(R Z5224 u87 87),Z1242,Z1242⟩,⟨(R u8 Z2059 8),Z6414,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u126 Z2978 126),Z7268,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z617 u92 92),Z4608,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1423,Z5378,Z1423,Z1423⟩,⟨(R u107 Z2277 107),Z6824,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3359,Z7431,Z3359,Z3359⟩⟩,⟨⟨Z959,Z4993,Z959,Z959⟩,⟨(R u63 Z1581 63),(R Z5544 u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2557 113),(R Z6941 u6 6),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,Z7639,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,(R Z5138 u78 78),Z1137,Z1137⟩,⟨Z1873,Z5804,Z1873,Z1873⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7173 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z406,Z4346,Z406,Z406⟩,⟨(R Z1305 u90 90),Z5264,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6723 u6 6),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),(R (R Z7310 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4907 u78 78) u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1477,(R Z5428 u87 87),Z1477,Z1477⟩,⟨(R u109 Z2327 109),Z6869,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3456,Z7456,Z3456,Z3456⟩⟩,⟨⟨Z998,Z5018,Z998,Z998⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5574 u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2628,(R Z6969 u6 6),Z2628,Z2628⟩,⟨Z3680,Z7665,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z183,(R Z4124 u78 78),Z183,Z183⟩,⟨Z1155,(R Z5161 u78 78),Z1155,Z1155⟩,⟨(R Z1939 u102 102),(R Z6034 u6 6),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u64 Z2854 64),Z7194,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4488,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1322 26),Z5292,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2216 43),Z6759,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7351 u16 16),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z773 u111 111),Z4931,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1507,Z5466,Z1507,Z1507⟩,⟨(R u113 Z2507 113),(R Z6906 u6 6),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z7534,Z3505,Z3505⟩⟩,⟨⟨Z1025,(R Z5058 u78 78),Z1025,Z1025⟩,⟨Z1659,Z5676,Z1659,Z1659⟩,⟨Z2668,(R (R Z6992 u6 6) u92 92),Z2668,Z2668⟩,⟨Z3735,Z7710,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,Z7778,(R u65 Z29 65)⟩,⟨(R Z1090 u87 87),(R Z5085 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1771,(R Z5725 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2719 113),(R Z7022 u6 6),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4178 u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u8 Z1211 8),Z5205,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2035,Z6202,Z2035,Z2035⟩,⟨(R Z2892 u128 128),Z7245,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4560 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1404,(R Z5334 u87 87),Z1404,Z1404⟩,⟨(R u43 Z2246 43),Z6798,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3282 64),Z7415,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z921,Z4962,Z921,Z921⟩,⟨(R u126 Z1554 126),(R Z5523 u87 87),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2529 49),(R (R Z6928 u6 6) u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7595 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u6 6),(R (R Z5108 u78 78) u87 87),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1837,(R Z5765 u102 102),Z1837,Z1837⟩,⟨(R u63 Z2795 63),Z7099,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4244,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5232 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2068 8),Z6458,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u126 Z2989 126),Z7290,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4628 u102 102),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u26 Z1427 26),(R Z5391 u102 102),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2300 45),(R Z6840 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3395,Z7436,Z3395,Z3395⟩⟩,⟨⟨(R Z984 u87 87),Z4999,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u63 Z1585 63),(R (R Z5551 u87 87) u102 102),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2579 49),(R (R Z6949 u6 6) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3651,(R Z7644 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,(R Z5142 u78 78),Z1141,Z1141⟩,⟨Z1880,(R Z5824 u102 102),Z1880,Z1880⟩,⟨Z2841,(R Z7177 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),(R Z4384 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1310 26),Z5270,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2176,(R Z6728 u6 6),Z2176,Z2176⟩,⟨(R u64 Z3063 64),(R (R Z7322 u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z724,(R Z4912 u78 78),Z724,Z724⟩,⟨Z1490,(R Z5446 u102 102),Z1490,Z1490⟩,⟨(R u45 Z2338 45),(R Z6886 u6 6),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,Z7464,Z3463,Z3463⟩⟩,⟨⟨Z1002,Z5025,Z1002,Z1002⟩,⟨(R (R Z1624 u87 87) u127 127),Z5657,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨Z2647,(R Z6974 u6 6),Z2647,Z2647⟩,⟨Z3686,(R Z7689 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4136 u78 78) u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1159,(R (R Z5168 u78 78) u102 102),Z1159,Z1159⟩,⟨(R Z1965 u6 6),(R Z6054 u6 6),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2863,(R Z7205 u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u43 Z516 43),Z4499,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u26 Z1326 26),Z5300,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2224 43),(R Z6767 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),(R (R Z7358 u16 16) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z809,(R Z4938 u87 87),Z809,Z809⟩,⟨Z1514,(R Z5473 u102 102),Z1514,Z1514⟩,⟨(R u113 Z2511 113),(R Z6910 u6 6),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3521,(R Z7568 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z1034,(R Z5063 u78 78),Z1034,Z1034⟩,⟨(R Z1675 u128 128),(R Z5684 u102 102),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2673,(R (R Z6996 u6 6) u92 92),Z2673,Z2673⟩,⟨Z3765,(R Z7733 u92 92),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R Z7744 u92 92),(R u1 Z18 1)⟩,⟨(R Z1040 u92 92),(R Z5069 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5702,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2678,(R Z7002 u6 6),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z221 65),(R Z4150 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R Z5179 u78 78),Z1164,Z1164⟩,⟨Z2006,(R Z6066 u6 6),Z2006,Z2006⟩,⟨Z2873,Z7225,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z545 107),Z4518,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1365,Z5317,Z1365,Z1365⟩,⟨(R u107 Z2230 107),(R Z6775 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3202 126),(R Z7377 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4946,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1520 26),(R Z5481 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2516 113),(R Z6915 u6 6),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3545,Z7574,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7788,Z35⟩,⟨Z1096,(R Z5093 u78 78),Z1096,Z1096⟩,⟨Z1781,Z5739,Z1781,Z1781⟩,⟨Z2750,(R Z7032 u6 6),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z304 8),(R Z4200 u87 87),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u8 Z1218 8),Z5213,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2047 u111 111),Z6302,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2934 113),(R Z7253 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z592,Z4574,Z592,Z592⟩,⟨(R Z1411 u92 92),Z5364,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2270 107),(R Z6808 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3325,Z7423,Z3325,Z3325⟩⟩,⟨⟨Z932,(R (R Z4971 u87 87) u102 102),Z932,Z932⟩,⟨Z1574,(R (R Z5534 u87 87) u102 102),Z1574,Z1574⟩,⟨(R u113 Z2550 113),(R Z6934 u6 6),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,Z7608,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3934,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R Z5128 u78 78),Z1127,Z1127⟩,⟨Z1856,Z5776,Z1856,Z1856⟩,⟨(R u63 Z2807 63),Z7126,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u8 Z372 8),Z4280,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1258 26),Z5252,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6714 u6 6),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R u43 Z3009 43),(R (R Z7297 u16 16) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z660 109),Z4664,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1432,Z5412,Z1432,Z1432⟩,⟨(R u45 Z2310 45),Z6851,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3436,(R Z7445 u92 92),Z3436,Z3436⟩⟩,⟨⟨Z991,Z5008,Z991,Z991⟩,⟨(R u63 Z1590 63),(R (R Z5559 u87 87) u102 102),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2604 113),(R Z6962 u6 6),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3660,(R Z7650 u92 92),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4088,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1147,(R Z5150 u78 78),Z1147,Z1147⟩,⟨Z1887,Z5847,Z1887,Z1887⟩,⟨Z2847,(R Z7184 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z472,(R Z4412 u87 87),Z472,Z472⟩,⟨(R u26 Z1315 26),Z5278,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2202 u110 110),Z6739,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3099 u128 128),(R (R Z7333 u16 16) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4918 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1497,(R Z5456 u102 102),Z1497,Z1497⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z6895 u6 6),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,⟨Z3489,Z7492,Z3489,Z3489⟩⟩,⟨⟨Z1007,Z5036,Z1007,Z1007⟩,⟨Z1636,Z5665,Z1636,Z1636⟩,⟨Z2653,(R Z6979 u6 6),Z2653,Z2653⟩,⟨Z3712,Z7697,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R Z7764 u92 92),(R u65 Z22 65)⟩,⟨Z1045,(R Z5077 u78 78),Z1045,Z1045⟩,⟨Z1731,Z5711,Z1731,Z1731⟩,⟨(R u49 Z2688 49),(R Z7006 u6 6),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4158 u78 78) u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,(R Z5194 u87 87),Z1201,Z1201⟩,⟨(R Z2020 u47 47),(R Z6085 u6 6),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2882,Z7230,Z2882,Z2882⟩⟩,⟨⟨(R u107 Z557 107),Z4532,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1383,Z5321,Z1383,Z1383⟩,⟨(R u107 Z2238 107),Z6781,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7401 u92 92),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1527,Z5488,Z1527,Z1527⟩,⟨(R u113 Z2521 113),(R (R Z6920 u6 6) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3570,Z7580,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,Z7798,(R u1 Z45 1)⟩,⟨Z1102,(R Z5098 u78 78),Z1102,Z1102⟩,⟨Z1807,Z5754,Z1807,Z1807⟩,⟨(R u126 Z2769 126),(R Z7055 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u8 Z310 8),Z4220,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1223,Z5218,Z1223,Z1223⟩,⟨Z2052,Z6338,Z2052,Z2052⟩,⟨(R u26 Z2962 26),Z7260,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4592 u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1419,(R Z5374 u102 102),Z1419,Z1419⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6820,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3351,Z7428,Z3351,Z3351⟩⟩,⟨⟨Z941,(R Z4976 u87 87),Z941,Z941⟩,⟨Z1578,(R Z5539 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2554 113),(R Z6938 u6 6),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,(R Z7633 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,(R Z5132 u78 78),Z1132,Z1132⟩,⟨Z1863,Z5796,Z1863,Z1863⟩,⟨(R Z2834 u127 127),Z7145,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4332,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R Z1301 u90 90),Z5259,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6719 u6 6),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7307 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z677,(R Z4904 u78 78),Z677,Z677⟩,⟨Z1467,(R Z5424 u87 87),Z1467,Z1467⟩,⟨(R u109 Z2323 109),Z6857,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R Z7451 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z995,Z5014,Z995,Z995⟩,⟨Z1601,(R Z5566 u87 87),Z1601,Z1601⟩,⟨(R u113 Z2616 113),(R Z6966 u6 6),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3675,Z7657,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,⟨Z1152,(R (R Z5157 u78 78) u102 102),Z1152,Z1152⟩,⟨(R u45 Z1892 45),(R Z5989 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u64 Z2851 64),Z7191,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z500,Z4480,Z500,Z500⟩,⟨(R u26 Z1319 26),(R Z5286 u102 102),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2212 43),Z6755,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7343 u16 16) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z762,Z4925,Z762,Z762⟩,⟨Z1503,Z5461,Z1503,Z1503⟩,⟨(R u49 Z2497 49),(R Z6902 u6 6),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,(R Z7522 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1019,Z5044,Z1019,Z1019⟩,⟨(R Z1646 u16 16),(R Z5672 u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2662,(R Z6984 u6 6),Z2662,Z2662⟩,⟨Z3721,Z7705,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7774,(R u65 Z26 65)⟩,⟨Z1076,(R Z5081 u78 78),Z1076,Z1076⟩,⟨Z1749,Z5719,Z1749,Z1749⟩,⟨(R u113 Z2713 113),(R Z7013 u6 6),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4168 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1206,Z5199,Z1206,Z1206⟩,⟨Z2026,Z6182,Z2026,Z2026⟩,⟨Z2889,Z7239,Z2889,Z2889⟩⟩,⟨⟨Z568,Z4554,Z568,Z568⟩,⟨Z1398,(R Z5329 u87 87),Z1398,Z1398⟩,⟨Z2242,Z6794,Z2242,Z2242⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7412,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z883,(R Z4958 u102 102),Z883,Z883⟩,⟨(R u26 Z1536 26),Z5496,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u49 Z2526 49),(R (R Z6925 u6 6) u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3578,(R Z7589 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7844,(R u65 Z65 65)⟩,⟨Z1110,(R (R Z5105 u78 78) u87 87),Z1110,Z1110⟩,⟨(R u107 Z1828 107),(R Z5761 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u126 Z2778 126),Z7086,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z348 u72 72),Z4232,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1245,(R Z5225 u87 87),Z1245,Z1245⟩,⟨Z2061,Z6442,Z2061,Z2061⟩,⟨(R u126 Z2983 126),Z7270,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z618,Z4612,Z618,Z618⟩,⟨(R u26 Z1424 26),Z5379,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2278 107),Z6830,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3392,Z7432,Z3392,Z3392⟩⟩,⟨⟨Z960,(R Z4994 u102 102),Z960,Z960⟩,⟨(R u63 Z1582 63),(R Z5545 u87 87),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2558 113),(R Z6942 u6 6),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,Z7640,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4068 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R Z5139 u78 78),Z1138,Z1138⟩,⟨Z1875,Z5811,Z1875,Z1875⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7174 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1306,Z5265,Z1306,Z1306⟩,⟨Z2155,(R Z6724 u6 6),Z2155,Z2155⟩,⟨(R u107 Z3045 107),(R Z7311 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R Z4909 u78 78),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1487,Z5443,Z1487,Z1487⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6870,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3458,Z7457,Z3458,Z3458⟩⟩,⟨⟨Z999,(R Z5021 u102 102),Z999,Z999⟩,⟨(R Z1621 u127 127),(R Z5581 u87 87),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2644,(R Z6971 u6 6),Z2644,Z2644⟩,⟨Z3682,Z7680,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z187,(R Z4126 u78 78),Z187,Z187⟩,⟨Z1156,(R Z5162 u78 78),Z1156,Z1156⟩,⟨Z1949,(R (R Z6037 u6 6) u16 16),Z1949,Z1949⟩,⟨(R u64 Z2855 64),Z7198,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4492,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1323 26),Z5294,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2218 43),(R Z6764 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7353 u16 16) u92 92),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z774 u111 111),Z4933,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1509,Z5467,Z1509,Z1509⟩,⟨(R u113 Z2508 113),(R (R Z6907 u6 6) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7535,Z3506,Z3506⟩⟩,⟨⟨Z1027,(R (R Z5059 u78 78) u87 87),Z1027,Z1027⟩,⟨Z1665,(R Z5680 u102 102),Z1665,Z1665⟩,⟨Z2669,(R (R Z6993 u6 6) u92 92),Z2669,Z2669⟩,⟨Z3741,Z7725,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,Z7782,(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),(R (R Z5088 u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1772,(R Z5726 u102 102),Z1772,Z1772⟩,⟨(R u113 Z2720 113),(R Z7023 u6 6),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4180 u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1212,(R Z5208 u87 87),Z1212,Z1212⟩,⟨Z2038,(R Z6233 u16 16),Z2038,Z2038⟩,⟨Z2893,Z7246,Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),Z4562,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1407 u92 92),(R Z5337 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2250 43),Z6800,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R (R Z3290 u48 48) u62 62) 64),Z7417,(R u64 (R (R Z3290 u48 48) u62 62) 64),(R u64 (R (R Z3290 u48 48) u62 62) 64)⟩⟩,⟨⟨Z922,Z4963,Z922,Z922⟩,⟨(R u126 Z1560 126),(R Z5526 u87 87),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2530 49),(R (R Z6929 u6 6) u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,Z7599,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,(R (R Z5109 u78 78) u87 87),Z1122,Z1122⟩,⟨Z1841,Z5768,Z1841,Z1841⟩,⟨(R u63 Z2796 63),(R Z7108 u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z352 u87 87),Z4254,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1253 u72 72),Z5247,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u112 Z2080 112),Z6462,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z2996 u90 90),(R Z7293 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4636 u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u26 Z1428 26),(R Z5394 u102 102),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2301 45),(R Z6842 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3399,Z7440,Z3399,Z3399⟩⟩,⟨⟨(R Z985 u87 87),Z5002,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1586,(R Z5552 u87 87),Z1586,Z1586⟩,⟨(R u49 Z2588 49),(R Z6950 u6 6),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3652,(R Z7646 u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,(R Z5144 u78 78),Z1142,Z1142⟩,⟨Z1882,(R Z5825 u102 102),Z1882,Z1882⟩,⟨(R u64 Z2842 64),(R (R Z7178 u16 16) u92 92),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4388 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1311 26),Z5271,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2177,(R Z6729 u6 6),Z2177,Z2177⟩,⟨(R u64 Z3065 64),(R Z7325 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4913 u78 78) u102 102),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1491,Z5447,Z1491,Z1491⟩,⟨(R u112 Z2479 112),(R Z6889 u6 6),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3464,Z7466,Z3464,Z3464⟩⟩,⟨⟨Z1003,Z5026,Z1003,Z1003⟩,⟨Z1625,Z5659,Z1625,Z1625⟩,⟨Z2648,(R Z6975 u6 6),Z2648,Z2648⟩,⟨Z3688,(R Z7692 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z191,(R Z4142 u78 78),Z191,Z191⟩,⟨Z1160,(R (R Z5169 u78 78) u102 102),Z1160,Z1160⟩,⟨(R Z1966 u6 6),(R Z6058 u6 6),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2867,Z7215,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z519 43),Z4500,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1327 26),Z5307,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z6769 u16 16) u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u109 Z3151 109),(R (R Z7360 u16 16) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u112 Z810 112),Z4940,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1515,Z5474,Z1515,Z1515⟩,⟨(R u113 Z2512 113),(R Z6911 u6 6),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3525,Z7569,Z3525,Z3525⟩⟩,⟨⟨(R Z1036 u92 92),(R Z5064 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5687,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2674,(R (R Z6997 u6 6) u92 92),Z2674,Z2674⟩,⟨Z3773,(R Z7737 u92 92),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R Z7746 u92 92),(R u65 Z19 65)⟩,⟨(R Z1041 u92 92),(R Z5070 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5708,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2679,(R Z7003 u6 6),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z225 65),(R Z4152 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,(R Z5180 u78 78),Z1165,Z1165⟩,⟨Z2012,(R Z6073 u6 6),Z2012,Z2012⟩,⟨Z2876,Z7227,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z548 107),Z4520,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1371,Z5318,Z1371,Z1371⟩,⟨(R u107 Z2232 107),(R Z6777 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R Z7380 u16 16),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4948,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1522,(R Z5482 u102 102),Z1522,Z1522⟩,⟨(R u113 Z2517 113),(R (R Z6917 u6 6) u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3546,Z7576,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7791,(R u1 Z37 1)⟩,⟨Z1097,(R (R Z5094 u78 78) u102 102),Z1097,Z1097⟩,⟨(R Z1782 u102 102),Z5740,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2756 u62 62),(R Z7034 u6 6),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u8 Z307 8),Z4212,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1219,(R Z5214 u102 102),Z1219,Z1219⟩,⟨(R Z2048 u111 111),Z6306,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2937 113),(R Z7254 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z602,Z4576,Z602,Z602⟩,⟨(R u26 Z1414 26),Z5367,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2271 107),Z6810,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3327,(R Z7424 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z933 u90 90),(R Z4972 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1575,(R Z5535 u87 87),Z1575,Z1575⟩,⟨(R u113 Z2551 113),(R Z6935 u6 6),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3615,Z7610,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3962,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1128,(R Z5129 u78 78),Z1128,Z1128⟩,⟨Z1858,Z5783,Z1858,Z1858⟩,⟨Z2810,(R Z7128 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4329,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1270,Z5254,Z1270,Z1270⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6715 u6 6) u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7298 u16 16),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u109 Z663 109),Z4680,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1433,(R Z5419 u87 87),Z1433,Z1433⟩,⟨(R u45 Z2311 45),Z6852,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3437,(R Z7448 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z992,Z5009,Z992,Z992⟩,⟨(R u63 Z1591 63),(R (R Z5560 u87 87) u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2605 113),(R Z6963 u6 6),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3671,Z7654,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4092 u102 102),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1149,(R Z5151 u78 78),Z1149,Z1149⟩,⟨Z1888,Z5857,Z1888,Z1888⟩,⟨(R u64 Z2848 64),(R Z7186 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u26 Z475 26),Z4474,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1316 26),Z5279,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2203 u110 110),Z6740,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7334 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z752,Z4921,Z752,Z752⟩,⟨Z1498,Z5457,Z1498,Z1498⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z6897 u6 6),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨Z3491,(R Z7502 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z1008,Z5038,Z1008,Z1008⟩,⟨(R u64 Z1638 64),Z5666,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2654,(R Z6980 u6 6),Z2654,Z2654⟩,⟨Z3715,Z7701,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R Z7766 u92 92),(R u65 Z23 65)⟩,⟨Z1063,(R Z5078 u78 78),Z1063,Z1063⟩,⟨Z1742,Z5713,Z1742,Z1742⟩,⟨(R u49 Z2694 49),(R Z7007 u6 6),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4160 u78 78) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,Z5196,Z1203,Z1203⟩,⟨(R Z2021 u47 47),(R Z6086 u6 6),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2885,Z7234,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z558 107),Z4538,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1384,Z5323,Z1384,Z1384⟩,⟨(R u107 Z2239 107),Z6784,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u63 Z3213 63) 64),Z7403,(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4955,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1530 26),Z5490,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2523 49),(R (R (R Z6922 u6 6) u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,Z7584,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7803,(R u65 Z62 65)⟩,⟨Z1104,(R Z5099 u78 78),Z1104,Z1104⟩,⟨(R u107 Z1815 107),Z5755,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 Z2771 126),(R Z7056 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z320,(R Z4224 u102 102),Z320,Z320⟩,⟨Z1238,Z5219,Z1238,Z1238⟩,⟨(R u8 Z2053 8),Z6342,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2967 u62 62),Z7261,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R Z615 u92 92),Z4596,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1420,Z5375,Z1420,Z1420⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6821,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3352,Z7429,Z3352,Z3352⟩⟩,⟨⟨Z957,Z4991,Z957,Z957⟩,⟨(R u63 Z1579 63),(R Z5542 u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2555 113),(R Z6939 u6 6),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z7634,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,(R Z5134 u78 78),Z1133,Z1133⟩,⟨Z1866,Z5799,Z1866,Z1866⟩,⟨(R (R Z2835 u87 87) u127 127),Z7146,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4338 u102 102),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1302 u90 90),(R Z5260 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6721 u6 6) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3033 107),(R Z7308 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R Z4905 u78 78),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1468,(R Z5425 u87 87),Z1468,Z1468⟩,⟨(R u109 Z2325 109),Z6858,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,Z7453,Z3454,Z3454⟩⟩,⟨⟨Z996,Z5015,Z996,Z996⟩,⟨Z1604,(R Z5569 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2617 113),(R Z6967 u6 6),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3677,Z7662,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z165,Z4108,Z165,Z165⟩,⟨Z1153,(R Z5158 u78 78),Z1153,Z1153⟩,⟨(R u109 Z1930 109),Z6006,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2852,(R Z7192 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4482 u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1320 26),(R Z5288 u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2213 43),Z6757,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7344 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z764,Z4926,Z764,Z764⟩,⟨Z1504,Z5464,Z1504,Z1504⟩,⟨(R u49 Z2505 49),(R Z6904 u6 6),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R Z7523 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z1021,Z5051,Z1021,Z1021⟩,⟨Z1653,Z5673,Z1653,Z1653⟩,⟨Z2663,(R Z6988 u6 6),Z2663,Z2663⟩,⟨Z3724,Z7707,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,Z7776,(R u65 Z27 65)⟩,⟨Z1077,(R Z5082 u78 78),Z1077,Z1077⟩,⟨Z1754,Z5721,Z1754,Z1754⟩,⟨(R u113 Z2714 113),(R Z7014 u6 6),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4174 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u8 Z1207 8),(R Z5200 u102 102),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2029,Z6186,Z2029,Z2029⟩,⟨(R Z2890 u128 128),Z7240,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z579,Z4556,Z579,Z579⟩,⟨Z1400,(R Z5330 u87 87),Z1400,Z1400⟩,⟨(R u43 Z2244 43),(R Z6796 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z7413 u92 92),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u26 Z894 26),Z4959,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1543 u62 62),Z5503,(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u49 Z2527 49),(R (R Z6926 u6 6) u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3582,(R Z7592 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,(R (R Z5106 u78 78) u87 87),Z1113,Z1113⟩,⟨(R u107 Z1830 107),(R Z5762 u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2783 u102 102),Z7087,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4238,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5229 u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u8 Z2062 8),Z6450,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u126 Z2984 126),Z7285,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4624 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u26 Z1425 26),Z5384,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2298 45),Z6833,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3393,(R Z7434 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z971,Z4996,Z971,Z971⟩,⟨Z1583,(R Z5547 u87 87),Z1583,Z1583⟩,⟨Z2574,(R Z6943 u6 6),Z2574,Z2574⟩,⟨Z3641,Z7641,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R (R Z5140 u78 78) u102 102),Z1139,Z1139⟩,⟨Z1876,(R Z5817 u102 102),Z1876,Z1876⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7175 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1308 26),Z5268,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2170,(R Z6725 u6 6),Z2170,Z2170⟩,⟨(R Z3047 u127 127),(R Z7318 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4910 u78 78),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1488,Z5444,Z1488,Z1488⟩,⟨(R u45 Z2334 45),Z6872,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,Z7458,Z3460,Z3460⟩⟩,⟨⟨Z1000,Z5022,Z1000,Z1000⟩,⟨(R (R Z1622 u87 87) u127 127),Z5654,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨Z2645,(R (R Z6972 u6 6) u92 92),Z2645,Z2645⟩,⟨Z3683,Z7683,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4128 u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1157,(R (R Z5165 u78 78) u102 102),Z1157,Z1157⟩,⟨Z1955,(R Z6042 u6 6),Z1955,Z1955⟩,⟨(R u64 Z2857 64),Z7199,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4497,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1324 26),Z5295,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2222 43),(R Z6765 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7355 u16 16) u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z775 u111 111),Z4934,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1510,Z5469,Z1510,Z1510⟩,⟨(R u113 Z2509 113),(R Z6908 u6 6),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3517,Z7536,Z3517,Z3517⟩⟩,⟨⟨Z1028,(R Z5061 u78 78),Z1028,Z1028⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5681 u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2671,(R (R Z6994 u6 6) u92 92),Z2671,Z2671⟩,⟨Z3756,Z7727,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3843,Z7783,(R u65 Z31 65)⟩,⟨Z1093,(R Z5090 u78 78),Z1093,Z1093⟩,⟨(R Z1778 u102 102),(R Z5729 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2725 113),(R Z7025 u6 6),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4192,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u8 Z1213 8),Z5210,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2043 u111 111),(R (R Z6253 u16 16) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u49 Z2902 49),(R Z7248 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z589,Z4564,Z589,Z589⟩,⟨(R Z1408 u92 92),Z5352,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),Z6801,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3317,Z7418,Z3317,Z3317⟩⟩,⟨⟨Z925,(R Z4968 u87 87),Z925,Z925⟩,⟨(R (R Z1566 u78 78) u90 90),(R Z5528 u87 87),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u49 Z2531 49),(R (R Z6930 u6 6) u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,Z7600,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3888,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R (R Z5111 u78 78) u87 87),Z1124,Z1124⟩,⟨Z1849,Z5770,Z1849,Z1849⟩,⟨Z2797,Z7109,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z359 8),Z4256,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1254,Z5248,Z1254,Z1254⟩,⟨Z2081,Z6518,Z2081,Z2081⟩,⟨Z2999,(R Z7294 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z634 45),(R Z4640 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1429 26),Z5397,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2306 45),(R Z6843 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,Z7441,Z3432,Z3432⟩⟩,⟨⟨(R Z988 u87 87),Z5003,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u63 Z1587 63),(R Z5553 u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u49 Z2591 49),(R Z6959 u6 6),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3653,(R Z7647 u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,(R Z5145 u78 78),Z1143,Z1143⟩,⟨Z1884,(R Z5832 u102 102),Z1884,Z1884⟩,⟨Z2843,(R Z7179 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z455,(R Z4396 u87 87),Z455,Z455⟩,⟨(R u26 Z1312 26),Z5273,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2178,(R Z6732 u16 16),Z2178,Z2178⟩,⟨Z3067,(R Z7327 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4914 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1493,Z5448,Z1493,Z1493⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R Z6891 u6 6) u92 92),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,⟨Z3465,Z7481,Z3465,Z3465⟩⟩,⟨⟨Z1004,(R Z5030 u102 102),Z1004,Z1004⟩,⟨(R u64 Z1629 64),Z5660,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2650,(R Z6976 u6 6),Z2650,Z2650⟩,⟨Z3707,(R Z7693 u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4144 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1161,(R Z5172 u78 78),Z1161,Z1161⟩,⟨(R Z1967 u6 6),(R (R Z6061 u6 6) u92 92),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2869,(R Z7217 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z522 43),Z4504,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1333 26),(R Z5313 u87 87),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2226 107),(R Z6770 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3189 126),(R Z7365 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u112 Z813 112),Z4941,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1516,Z5475,Z1516,Z1516⟩,⟨(R u113 Z2513 113),(R Z6912 u6 6),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3527,Z7570,Z3527,Z3527⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z5065 u78 78) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5689,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2675,(R (R Z6998 u6 6) u92 92),Z2675,Z2675⟩,⟨Z3774,(R Z7738 u92 92),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R Z7760 u92 92),(R u65 Z20 65)⟩,⟨Z1042,(R Z5073 u78 78),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5709 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2680,(R Z7004 u6 6),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z226 65),(R Z4154 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1166,(R Z5187 u78 78),Z1166,Z1166⟩,⟨(R Z2017 u47 47),(R Z6078 u6 6),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2878,(R Z7228 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z554 107),(R Z4524 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1381,(R Z5319 u102 102),Z1381,Z1381⟩,⟨(R u107 Z2233 107),Z6779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z7390 u16 16),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4949,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1524 26),(R Z5484 u102 102),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2518 113),(R (R Z6918 u6 6) u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3550,(R Z7578 u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7792,(R u1 Z38 1)⟩,⟨Z1099,(R Z5095 u78 78),Z1099,Z1099⟩,⟨Z1784,Z5747,Z1784,Z1784⟩,⟨(R u126 Z2762 126),(R Z7053 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u8 Z308 8),Z4214,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1220 8),Z5215,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2049,(R Z6310 u92 92),Z2049,Z2049⟩,⟨Z2942,(R Z7255 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z612 u92 92),Z4578,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u26 Z1416 26),Z5370,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2272 107),Z6812,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,Z7425,Z3328,Z3328⟩⟩,⟨⟨(R Z934 u90 90),(R Z4973 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u63 Z1576 63),(R Z5536 u87 87),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2552 113),(R (R Z6936 u6 6) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3616,Z7625,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4050 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z5130 u78 78) u102 102),Z1129,Z1129⟩,⟨Z1859,(R Z5790 u102 102),Z1859,Z1859⟩,⟨Z2816,(R Z7129 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4330,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1292,Z5255,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6716 u6 6),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3015 43),(R Z7303 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4684,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1438,(R Z5422 u87 87),Z1438,Z1438⟩,⟨(R (R u45 Z2312 45) u47 47),Z6853,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3439,(R Z7449 u92 92),Z3439,Z3439⟩⟩,⟨⟨Z993,Z5012,Z993,Z993⟩,⟨(R u63 Z1592 63),(R (R Z5562 u87 87) u102 102),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2613 113),(R Z6964 u6 6),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3672,Z7655,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4096,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1150,(R Z5153 u78 78),Z1150,Z1150⟩,⟨Z1889,(R Z5953 u6 6),Z1889,Z1889⟩,⟨(R u64 Z2849 64),Z7189,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u26 Z478 26),Z4476,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1317 26),Z5281,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2204 u110 110),Z6742,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7338 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z753,Z4922,Z753,Z753⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6898 u6 6),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,Z7503,Z3495,Z3495⟩⟩,⟨⟨Z1016,Z5039,Z1016,Z1016⟩,⟨(R u64 Z1640 64),Z5668,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2659,(R (R Z6982 u6 6) u92 92),Z2659,Z2659⟩,⟨Z3716,Z7702,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,Z7772,(R u65 Z24 65)⟩,⟨Z1064,(R Z5079 u78 78),Z1064,Z1064⟩,⟨Z1743,Z5714,Z1743,Z1743⟩,⟨(R u113 Z2708 113),(R Z7011 u6 6),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4164 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1204 8),Z5197,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2022 u47 47),(R Z6094 u6 6),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2887 u128 128),Z7236,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z559,Z4540,Z559,Z559⟩,⟨Z1385,Z5324,Z1385,Z1385⟩,⟨(R u107 Z2240 107),Z6788,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7406,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4956,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1531 26),Z5491,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2524 49),(R (R Z6923 u6 6) u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,Z7586,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7810,(R u65 Z63 65)⟩,⟨Z1106,(R (R Z5103 u78 78) u87 87),Z1106,Z1106⟩,⟨(R u107 Z1818 107),Z5757,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2773,(R Z7059 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z341,Z4228,Z341,Z341⟩,⟨Z1240,(R Z5223 u87 87),Z1240,Z1240⟩,⟨(R u8 Z2056 8),(R Z6410 u92 92),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u126 Z2973 126),Z7263,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z616 u92 92),Z4600,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1421,Z5376,Z1421,Z1421⟩,⟨(R u107 Z2276 107),Z6823,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3357,Z7430,Z3357,Z3357⟩⟩,⟨⟨Z958,Z4992,Z958,Z958⟩,⟨Z1580,(R (R Z5543 u87 87) u102 102),Z1580,Z1580⟩,⟨(R u113 Z2556 113),(R Z6940 u6 6),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z7635,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,(R Z5135 u78 78),Z1134,Z1134⟩,⟨Z1869,Z5803,Z1869,Z1869⟩,⟨(R Z2836 u87 87),Z7149,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R Z4340 u102 102),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R Z1304 u90 90),Z5262,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6722 u6 6),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3035 107),(R Z7309 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z4906 u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1471,(R Z5427 u87 87),Z1471,Z1471⟩,⟨(R u109 Z2326 109),Z6864,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,Z7455,Z3455,Z3455⟩⟩,⟨⟨Z997,Z5017,Z997,Z997⟩,⟨Z1610,(R Z5573 u87 87),Z1610,Z1610⟩,⟨Z2626,(R Z6968 u6 6),Z2626,Z2626⟩,⟨Z3679,Z7663,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z175,Z4112,Z175,Z175⟩,⟨Z1154,(R Z5159 u78 78),Z1154,Z1154⟩,⟨(R u109 Z1931 109),(R Z6033 u6 6),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2853,Z7193,Z2853,Z2853⟩⟩,⟨⟨(R Z507 u78 78),(R Z4484 u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1321 26),(R Z5289 u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2214 43),Z6758,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R Z7348 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z772 u111 111),Z4930,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1506,(R Z5465 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2506 113),(R Z6905 u6 6),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R Z7526 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z1022,(R Z5057 u78 78),Z1022,Z1022⟩,⟨Z1654,Z5674,Z1654,Z1654⟩,⟨Z2665,(R Z6990 u6 6),Z2665,Z2665⟩,⟨Z3733,Z7708,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,Z7777,(R u65 Z28 65)⟩,⟨(R Z1089 u87 87),(R Z5084 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,Z5722,Z1755,Z1755⟩,⟨(R u113 Z2718 113),(R Z7016 u6 6),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4176 u78 78),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u8 Z1209 8),Z5204,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2032,(R Z6194 u92 92),Z2032,Z2032⟩,⟨(R Z2891 u128 128),Z7244,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4558 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1403,(R Z5333 u87 87),Z1403,Z1403⟩,⟨(R u43 Z2245 43),Z6797,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7414,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z906,Z4960,Z906,Z906⟩,⟨(R u126 Z1549 126),(R Z5521 u87 87),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u49 Z2528 49),(R (R Z6927 u6 6) u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3583,(R Z7593 u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1116 u6 6),(R (R (R Z5107 u78 78) u87 87) u102 102),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1833,(R Z5764 u102 102),Z1833,Z1833⟩,⟨Z2787,Z7098,Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4240,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5231 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2065 8),(R Z6454 u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2986,Z7288,Z2986,Z2986⟩⟩,⟨⟨(R u45 Z625 45),(R Z4626 u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u26 Z1426 26),Z5387,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2299 45),(R Z6839 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3394,Z7435,Z3394,Z3394⟩⟩,⟨⟨Z982,Z4998,Z982,Z982⟩,⟨Z1584,(R Z5548 u87 87),Z1584,Z1584⟩,⟨(R u49 Z2576 49),(R Z6944 u6 6),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3649,(R Z7643 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R Z5141 u78 78),Z1140,Z1140⟩,⟨Z1877,(R Z5820 u102 102),Z1877,Z1877⟩,⟨Z2840,(R Z7176 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R Z4378 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1309 26),(R Z5269 u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2175,(R Z6727 u6 6),Z2175,Z2175⟩,⟨Z3052,(R Z7320 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R Z4911 u78 78),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1489,Z5445,Z1489,Z1489⟩,⟨(R u45 Z2336 45),(R (R Z6885 u6 6) u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,Z7459,Z3462,Z3462⟩⟩,⟨⟨Z1001,Z5023,Z1001,Z1001⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5655 u102 102),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨Z2646,(R Z6973 u6 6),Z2646,Z2646⟩,⟨Z3684,(R Z7688 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4134 u78 78) u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,(R (R Z5166 u78 78) u102 102),Z1158,Z1158⟩,⟨Z1964,(R Z6050 u6 6),Z1964,Z1964⟩,⟨(R u64 Z2858 64),Z7200,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨(R u26 Z1325 26),Z5299,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2223 43),(R Z6766 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7357 u16 16) u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z776 u111 111),Z4937,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1513,Z5470,Z1513,Z1513⟩,⟨(R u113 Z2510 113),(R Z6909 u6 6),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3519,Z7567,Z3519,Z3519⟩⟩,⟨⟨Z1031,(R Z5062 u78 78),Z1031,Z1031⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5683 u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2672,(R (R Z6995 u6 6) u92 92),Z2672,Z2672⟩,⟨Z3763,Z7728,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,Z7784,(R u65 Z32 65)⟩,⟨(R Z1094 u87 87),(R Z5091 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1779 u102 102),Z5732,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2726 113),(R Z7027 u6 6),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4194,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u8 Z1215 8),Z5211,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2044 u111 111),(R Z6261 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2924 113),(R Z7249 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4566,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1409 u92 92),Z5359,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2252 43),Z6806,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3318,Z7419,Z3318,Z3318⟩⟩,⟨⟨(R Z930 u90 90),(R Z4969 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1572,(R Z5532 u87 87),Z1572,Z1572⟩,⟨(R u49 Z2532 49),(R Z6932 u6 6),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3598,Z7601,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3889,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R Z5112 u78 78) u87 87),Z1125,Z1125⟩,⟨Z1850,Z5771,Z1850,Z1850⟩,⟨(R u63 Z2801 63),Z7110,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u8 Z360 8),Z4274,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1255 26),Z5249,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u112 Z2083 112),Z6586,(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨(R u43 Z3002 43),(R Z7295 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4652,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1430,Z5404,Z1430,Z1430⟩,⟨(R u45 Z2308 45),Z6849,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3433,Z7442,Z3433,Z3433⟩⟩,⟨⟨Z989,(R Z5004 u102 102),Z989,Z989⟩,⟨(R u63 Z1588 63),(R Z5555 u87 87),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2602 113),(R Z6960 u6 6),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3654,(R Z7648 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,⟨Z1145,(R Z5148 u78 78),Z1145,Z1145⟩,⟨Z1885,Z5839,Z1885,Z1885⟩,⟨(R u64 Z2845 64),(R Z7181 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z459,(R Z4400 u87 87),Z459,Z459⟩,⟨(R u26 Z1313 26),Z5274,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2197,Z6736,Z2197,Z2197⟩,⟨(R u64 Z3070 64),(R Z7330 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4915 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1494,Z5454,Z1494,Z1494⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z6892 u6 6),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3467,Z7484,Z3467,Z3467⟩⟩,⟨⟨Z1005,(R Z5032 u102 102),Z1005,Z1005⟩,⟨Z1630,Z5663,Z1630,Z1630⟩,⟨Z2651,(R Z6977 u6 6),Z2651,Z2651⟩,⟨Z3708,(R Z7694 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4146 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1162,(R Z5174 u78 78),Z1162,Z1162⟩,⟨(R Z1969 u6 6),(R (R Z6062 u6 6) u92 92),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2870,Z7219,Z2870,Z2870⟩⟩,⟨⟨(R u43 Z531 43),Z4514,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,Z5315,Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R Z6772 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3191 126),(R Z7366 u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u112 Z822 112),Z4942,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1517,Z5477,Z1517,Z1517⟩,⟨(R u113 Z2514 113),(R Z6913 u6 6),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3531,Z7572,Z3531,Z3531⟩⟩,⟨⟨Z1038,(R Z5066 u78 78),Z1038,Z1038⟩,⟨Z1678,Z5694,Z1678,Z1678⟩,⟨Z2676,(R (R Z6999 u6 6) u92 92),Z2676,Z2676⟩,⟨Z3793,(R Z7739 u92 92),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29537 ok29537)
