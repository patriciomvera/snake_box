import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s38304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 846773498377895978) (lf 57349)) (node (lf 59927477723179) (lf 1135043458626453624) (lf 59927477723179) (lf 59927477723179)) (node (lf 7315529797) (lf 8855365002464456196160) (lf 7315529797) (lf 7315529797)) (node (lf 15906726059) (lf 107761535320076) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812045835) (lf 3375481) (lf 101167015591986) (lf 1812045835)) (node (lf 31339638579221) (lf 9150593946049359642640) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 950340894631034892) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 8560036929110215540756) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697043081) (lf 131954482479132) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 1144030862041055260) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 7231754255613330292744) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 114361021759568) (lf 17114783975) (lf 17114783975))) (node (node (lf 1556640) (lf 1080969471201927232) (lf 1556640) (lf 1556640)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 720654015100207116) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443678910) (lf 7010591500505180471332) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335443) (lf 3408207) (lf 114360618450986) (lf 1335443)) (node (lf 103915728511141) (lf 1143993478645252112) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 9298276011418640646208) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 936836692953399310) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559941) (lf 3359103) (lf 8560145035292481929272) (lf 15944059559941)) (node (lf 64325524299797) (lf 131948911853596) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 1062965520469164052) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 9002839851673342902292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 123158389325864) (lf 12013707411) (lf 12013707411)) (node (lf 137451705614506) (lf 1008900880973791272) (lf 137451705614506) (lf 137451705614506)) (node (lf 761885) (lf 1044923083607834632) (lf 761885) (lf 761885)) (node (lf 1121531563521933528) (lf 1098981673909780540) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351843) (lf 1080973874818842696) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 936836692819181580) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 8707800041680603316260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1044936280431722552) (lf 10000375941)) (node (lf 4228210727) (lf 9371720687753653223440) (lf 4228210727) (lf 4228210727)) (node (lf 7583965263) (lf 9150539936938691559502) (lf 7583965263) (lf 7583965263)) (node (lf 8523735147) (lf 936845489046421518) (lf 8523735147) (lf 8523735147))) (node (node (lf 1140973579) (lf 1008885487811190800) (lf 127555966140476) (lf 1140973579)) (node (lf 101716973625493) (lf 927840484519739420) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777875) (lf 116011228856382) (lf 1777875) (lf 1777875)) (node (lf 112434676543674628493180980) (lf 747687708834709540) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283269) (lf 1116999921515298860) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 1080969471201902632) (lf 12953559213) (lf 12953559213)) (node (lf 123709823844560) (lf 7231889363602151653384) (lf 123709823844560) (lf 123709823844560)) (node (lf 2089211) (lf 15973220462) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113556504708) (lf 1144027568137027662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 9150485879449511854132) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500754985) (lf 6936723446222775697420) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178789) (lf 882802295128490022) (lf 3178789) (lf 3178789)))) (node (node (node (lf 891803995215036551) (lf 3244397) (lf 1062957276011003972) (lf 891803995215036551)) (node (lf 132504104607889) (lf 7822320286348798918672) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 9298239993616737894484) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144045712696983758) (lf 801728704534691860) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389073414974177288) (lf 98966985670684) (lf 130855037943876) (lf 10035389073414974177288)) (node (lf 11437512784544570687510) (lf 954873077803057180) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16711885013) (lf 12617244732) (lf 16711885013) (lf 16711885013)) (node (lf 139104664330421) (lf 1044926383753330726) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118759605043336) (lf 900825483422728227) (lf 118759605043336) (lf 118759605043336)) (node (lf 1581121) (lf 1135039055815114792) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 6936804508817045258248) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703804) (lf 801737501701455908) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57727112224777) (lf 1135030259721961507) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 9371954894725486215220) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 1062946278478807052) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162419) (lf 8560136018197622521894) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 11812552746) (lf 1106053)) (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285802479684) (lf 8265096213702441074752) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15772246187) (lf 9002947933666353479692) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3473785) (lf 103366038880306) (lf 9597722763)) (node (lf 64325524299827) (lf 9298239956233342550032) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728707) (lf 950357387305697292) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 828759098391986196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 97317584773257) (lf 138551552344092) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819341483) (lf 1144037459110920220) (lf 12819341483) (lf 12819341483)) (node (lf 2056403) (lf 792711608869699592) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164312) (lf 134152231059572) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319057) (lf 1135012667535654947) (lf 1319057) (lf 1319057)) (node (lf 5704851525) (lf 8855337969871575646252) (lf 5704851525) (lf 5704851525)) (node (lf 7852564549) (lf 6936615359831718608908) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 101166076067876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 130853293113386) (lf 2483101701)) (node (lf 130304812916909) (lf 954842291477217296) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532717255) (lf 8265069196502723313736) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 8560027918612425900046) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3020038157) (lf 3473791) (lf 127555697705016) (lf 3020038157)) (node (lf 101716973740197) (lf 810742494416699420) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 116011094507580) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 8560136008302017871892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004465157) (lf 136350381572136) (lf 29139004465157) (lf 29139004465157)) (node (lf 68723839311925) (lf 1144008871808172072) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353237) (lf 792723703497785352) (lf 16980353237) (lf 16980353237)) (node (lf 1121531562716496056) (lf 1044942876427747396) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 1144024267454660680) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 9298276000423524368428) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1098966279404814348) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 8781695104366632828964) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 12349472824) (lf 13221666949)) (node (lf 7449600043) (lf 8855247882485865283600) (lf 7449600043) (lf 7449600043)) (node (lf 44535523123217) (lf 9150593980134220103758) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 6936804512115580141582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431691) (lf 1080971122617221136) (lf 134153036005436) (lf 113809185431691)) (node (lf 134702859460773) (lf 1116991671687872540) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023635) (lf 134154580000884) (lf 2023635) (lf 2023635)) (node (lf 136905641320629) (lf 828752502127525924) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805747849) (lf 864790095440904244) (lf 10805747849) (lf 10805747849)) (node (lf 16980091053) (lf 1135017065582231592) (lf 16980091053) (lf 16980091053)) (node (lf 123709555343520) (lf 828759097586679816) (lf 123709555343520) (lf 123709555343520)) (node (lf 68727329366077) (lf 6789149506826970382372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11208507526) (lf 1135023665269669972) (lf 11208507526) (lf 11208507526)) (node (lf 128106595147973) (lf 8265069185507607035956) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 91268860657676) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 1071953479478394918) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 1071971072335528016) (lf 79791760605864921497911300)) (node (lf 1080969475564863632) (lf 7822347307946563190800) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912858284177) (lf 9372081013107238862932) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 1098966279941685268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79724190736521) (lf 105557613084700) (lf 8781713142954398154832) (lf 79724190736521)) (node (lf 4362543157) (lf 1135017065582231580) (lf 4362543157) (lf 4362543157)) (node (lf 1843417) (lf 14161576004) (lf 1843417) (lf 1843417)) (node (lf 9298276040563618382004) (lf 96768433061930) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1270030489893355530) (lf 927847087293972544) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1441187619047702584) (lf 1144052852273938472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 103363220307976) (lf 1892515) (lf 1892515)) (node (lf 1139544861982818492) (lf 936845490522816548) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10920940896786378440712) (lf 1144037461594194016) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560226109437932765320) (lf 9298276004821570879540) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 97865930522636) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326259) (lf 8707745999584586399782) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 7674692304856976687146) (lf 1597573)) (node (lf 97318390292621) (lf 864770297587531792) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285399777292) (lf 9371900858127027437632) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8389533805) (lf 8781713105571002810380) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3219847) (lf 129754318340146) (lf 13624270987)) (node (lf 33538930286629) (lf 9372080975723843518480) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 950373879980359692) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 1062946279015677972) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6493974569610265067656) (lf 94568939094056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16845873323) (lf 1135043453861691420) (lf 16845873323) (lf 16845873323)) (node (lf 6510321749) (lf 792714907404632072) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 11946688562) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15101075617) (lf 1144019866924613667) (lf 15101075617) (lf 15101075617)) (node (lf 125908377215173) (lf 8265069181109560524844) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 738678309214519308) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 8707709969688055742500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 855781797546934322) (lf 4630618117)) (node (lf 130303739076749) (lf 1134986279256391696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416656582) (lf 8855392028460266979400) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135037413930598572) (lf 6936741461720796839950) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95117487743109) (lf 89619861569552) (lf 104466221613116) (lf 95117487743109)) (node (lf 103915996995733) (lf 954857684640038940) (lf 103915996995733) (lf 103915996995733)) (node (lf 974937) (lf 116010289233956) (lf 974937) (lf 974937)) (node (lf 68727597867061) (lf 107762072190996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371454885892) (lf 138549404860456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661785629) (lf 1080962874132037672) (lf 33538661785629) (lf 33538661785629)) (node (lf 1040479) (lf 90169080578056) (lf 1040479) (lf 1040479)) (node (lf 8523833459) (lf 1062963872007028816) (lf 8523833459) (lf 8523833459))) (node (node (lf 88255274414891845003001860) (lf 1008919572671742019) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 7600923348458071916596) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 792723703766220812) (lf 16577847527) (lf 16577847527)) (node (lf 3293461) (lf 129753378816036) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1044938479454978108) (lf 1006706695)) (node (lf 1360121175145234446) (lf 7379562399781945344016) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 6510223433) (lf 9298239990318203011150) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 8707908115977032499214) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13892706439) (lf 1144003925214478352) (lf 134153170223166) (lf 13892706439)) (node (lf 9002857885867424759956) (lf 927847081589604380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 14161428530) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028069) (lf 1071946882005975076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14564139157) (lf 1008905279020367907) (lf 14564139157) (lf 14564139157)) (node (lf 532543) (lf 1008922871206674472) (lf 532543) (lf 532543)) (node (lf 942183) (lf 936845488643768328) (lf 942183) (lf 942183)) (node (lf 14020088513050138345532) (lf 8781397866791225835556) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 126455045701766) (lf 1080987063388209187) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147913) (lf 8265096207105371308084) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 8560054939110678544396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162411) (lf 6936804525309719674918) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731907719) (lf 3482023) (lf 1071984266475061352) (lf 9731907719)) (node (lf 11289920812058490978322) (lf 9298086833846011674640) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132506252353737) (lf 9298276029010826690656) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171728) (lf 6789140490831622602772) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 88520417992841) (lf 113262784528412) (lf 9003074085033454960744) (lf 88520417992841)) (node (lf 8120705081) (lf 1080977167783411740) (lf 8120705081) (lf 8120705081)) (node (lf 761931) (lf 1099008065611399276) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 882798996190953514) (lf 2023543) (lf 2023543))) (node (node (lf 10478020865789331144716) (lf 954868679756505152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691421873) (lf 9297969755648862617644) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990851) (lf 8707908112678497615880) (lf 1990851) (lf 1990851)) (node (lf 14093884496544365527102) (lf 1098975077108449316) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15772000427) (lf 1117024662070427760) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 7674692288364302270476) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3506487) (lf 8781695105466144456742) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 107763548586026) (lf 1597575)) (node (lf 130303739125925) (lf 1008885487810871312) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 9371954901322555981888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630630956) (lf 792714907807285262) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 15944059559947) (lf 3441021) (lf 8560136028093227171896) (lf 15944059559947)) (node (lf 64325255864357) (lf 109955994943516) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 116010289053710) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 9002812830075578630164) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252833928) (lf 113262784528424) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104466222563498) (lf 864785690750451752) (lf 104466222563498) (lf 104466222563498)) (node (lf 761941) (lf 765699906710355976) (lf 761941) (lf 761941)) (node (lf 136905641238745) (lf 12349341752) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123708011454609) (lf 927851487487967304) (lf 123708011454609) (lf 123708011454609)) (node (lf 954873085387358340) (lf 9298113870836938735660) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 801728703997820940) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 7674728330355460833316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 11946819634) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 7822194185559232315408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 9371954905720602493000) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 69826572574823) (lf 801737500225060878) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 94567664820362) (lf 864780748316999696) (lf 8560226102284798001212) (lf 94567664820362)) (node (lf 134702322573461) (lf 1135001672419213340) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 116010289283114) (lf 974919) (lf 974919)) (node (lf 68727329300533) (lf 9003074038853966594068) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136283283) (lf 864785697394393132) (lf 117110136283283) (lf 117110136283283)) (node (lf 11658630518499183001628) (lf 900825483422728232) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1585320401457348696) (lf 6936723444023752441864) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 1071984265401319528) (lf 16980599019) (lf 16980599019))) (node (node (lf 810742502000967812) (lf 1135020364117164067) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 9150449850652492824628) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 8707601870102859120652) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 8560054953404329705510) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 1098982774495150142) (lf 13355786375)) (node (lf 11142328850567259275278) (lf 8855301925681393827856) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 6510223377) (lf 9150593983432754987092) (lf 6510223377) (lf 6510223377)) (node (lf 1144046262788374758) (lf 738678309751390228) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44531361898509) (lf 94560953065500) (lf 9003056050843736145988) (lf 44531361898509)) (node (lf 3825623079) (lf 1116998268757737500) (lf 3825623079) (lf 3825623079)) (node (lf 8120967257) (lf 1062965523153518652) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205941) (lf 828753601639153702) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14564139145) (lf 1116991674574110772) (lf 14564139145) (lf 14564139145)) (node (lf 1581247) (lf 1117015860944044072) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1098975075229401096) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 7674611236765148987428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57728185999399) (lf 1117015860944044067) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 9371900851529957670964) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 846773496364630028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 8781478932684030279718) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13490004101) (lf 3195253) (lf 15973351534) (lf 13490004101)) (node (lf 1089970077883973778) (lf 9150539902853831098384) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1080987069898670280) (lf 9372063014101892137072) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107217) (lf 9002749779680795328532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114909770817679) (lf 123156241842204) (lf 9003083094431732973676) (lf 114909770817679)) (node (lf 66524279119913) (lf 1008922871206674460) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007691) (lf 6051162634893771505672) (lf 1007691) (lf 1007691)) (node (lf 16712130803) (lf 1098971778305130538) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663780156267462668) (lf 1008911876090257472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288670369) (lf 7822284272944942678060) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 9003074032256896827400) (lf 1876069) (lf 1876069)) (node (lf 140204511772910) (lf 7674647265562168016932) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 33538124898341) (lf 1144046259834699888) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 9298059838636526469184) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 103363488743436) (lf 7449960491) (lf 7449960491)) (node (lf 3375425) (lf 130853024677926) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 1044931881982558250) (lf 90119)) (node (lf 59926403964941) (lf 1144050655733727352) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436383245) (lf 9150512907644345892928) (lf 5436383245) (lf 5436383245)) (node (lf 16846282987) (lf 8560226075896518934540) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 3408249) (lf 7674692309255023198258) (lf 2885787659)) (node (lf 64325255864371) (lf 9298167898639304491024) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080987069898621072) (lf 116009215295500) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057856689) (lf 91269397528596) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97317584773261) (lf 136350381572124) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711688377) (lf 1080987063388209180) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 8559919828922833928200) (lf 1810635) (lf 1810635)) (node (lf 1144050661371822310) (lf 127555161292904) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 12751995022) (lf 1080971125838446656) (lf 12751995022) (lf 12751995022)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 6051171644292049518604) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 8707691955289546227748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3440975) (lf 8707908131370195288106) (lf 1597587)) (node (lf 97318390243469) (lf 774698303698042896) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 9372062987713613070400) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 1062937482520002574) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140957189) (lf 3383707) (lf 104465953177656) (lf 1140957189)) (node (lf 64324987297813) (lf 136347495235612) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1098994317488193556) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))) (node (node (lf 115460667506835) (lf 131952334995496) (lf 115460667506835) (lf 115460667506835)) (node (lf 1548349) (lf 1080958476085461032) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 1098966279136378888) (lf 8389369885) (lf 8389369885)) (node (lf 1121531563521933496) (lf 12617777212) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368227) (lf 1117002671837872200) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 9371954890327439704108) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 1044923083876270092) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8781587017975575740452) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 1062950678941237304) (lf 11074117765)) (node (lf 2886000655) (lf 7084360451406527102992) (lf 2886000655) (lf 2886000655)) (node (lf 5436465169) (lf 9298113889528636407886) (lf 5436465169) (lf 5436465169)) (node (lf 8523735143) (lf 1044931880103510030) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973575) (lf 1008913528579162128) (lf 9003074060844199149628) (lf 1140973575)) (node (lf 134702591025317) (lf 954862082686615580) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777863) (lf 116011631509572) (lf 1777863) (lf 1777863)) (node (lf 112434676557187076642734132) (lf 765702107344224292) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 954862087049461892) (lf 1135001675037114412) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980123837) (lf 1116998268757737512) (lf 16980123837) (lf 16980123837)) (node (lf 1013430876934635680) (lf 8560054936911655288840) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 2056435) (lf 16375873652) (lf 2056435) (lf 2056435))) (node (node (lf 335911) (lf 1008922875703066708) (lf 335911) (lf 335911)) (node (lf 99135754527527676485877768) (lf 9298059832039456702516) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500738601) (lf 8560036924712169029644) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195173) (lf 936845490657034278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3342701) (lf 13154779204) (lf 1122313)) (node (lf 105564995944592) (lf 9150485859658302554128) (lf 105564995944592) (lf 105564995944592)) (node (lf 62128917192721) (lf 9372026969911710318676) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 828750302298963988) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851340) (lf 107214463729692) (lf 134153572876356) (lf 1225023080250851340)) (node (lf 11437512781245633052694) (lf 1008916274136809500) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1777877) (lf 950373883738456132) (lf 1777877) (lf 1777877)) (node (lf 134705544077493) (lf 1062940782262845478) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118759605141640) (lf 900825489529700416) (lf 118759605141640) (lf 118759605141640)) (node (lf 35738356260921) (lf 1144046255204073512) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925351) (lf 7231970428395444469768) (lf 1925351) (lf 1925351)) (node (lf 1139548161054572732) (lf 828759099465728036) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 57728185999369) (lf 1135030259721961539) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 9150666023434607001652) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 1071953477733564428) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227955) (lf 8707709970787567370278) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 97867943788586) (lf 1138821)) (node (lf 59927477723149) (lf 79167521783824) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249052440094292082700) (lf 8855392024062220468288) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 9224444023324234301610) (lf 114358605185036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3506553) (lf 107764085456946) (lf 11476770955)) (node (lf 29140480991253) (lf 9372026932528314974224) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 950360685840629772) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 846773496901500948) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114909770817673) (lf 139648916504604) (lf 114909770817673) (lf 114909770817673)) (node (lf 16845889725) (lf 1117024657037197340) (lf 16845889725) (lf 16845889725)) (node (lf 2056395) (lf 8707502788712033533960) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 1441952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1581217) (lf 1135012670153392192) (lf 1581217) (lf 1581217)) (node (lf 6778691653) (lf 9150485875051465343020) (lf 6778691653) (lf 6778691653)) (node (lf 7852564517) (lf 8559928838321111941132) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 7231970443788607258660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 134151828045866) (lf 4630585349)) (node (lf 130304007577741) (lf 1008885487810969616) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 8855365006862502707272) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167084) (lf 8707601871202370748430) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3020136461) (lf 3506559) (lf 9003074058645175894072) (lf 3020136461)) (node (lf 101716973740181) (lf 864785690750451740) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 116011631378500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415221) (lf 9002857866071852417044) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46731190509573) (lf 136347495456808) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738221912093) (lf 864790088797028392) (lf 35738221912093) (lf 35738221912093)) (node (lf 138553499295956) (lf 6936714436824497684488) (lf 138553499295956) (lf 138553499295956)) (node (lf 1121530463204868280) (lf 1062957274937262148) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 9372062976718496792620) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 10738565132) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 127554355527716) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 855787295105073212) (lf 13221798021)) (node (lf 7449436175) (lf 9150395787665754980368) (lf 7449436175) (lf 7449436175)) (node (lf 62128917192783) (lf 9298167932724164952142) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 103363622961166) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 8781532989073698357310) (lf 9731956871)) (node (lf 134702859460757) (lf 1135006070465789980) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 1728688) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 846766900637040676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416458901) (lf 878307492533633076) (lf 12416458901) (lf 12416458901)) (node (lf 139100905971885) (lf 954876376337989672) (lf 139100905971885) (lf 139100905971885)) (node (lf 843877) (lf 846773496096194568) (lf 843877) (lf 843877)) (node (lf 14020088513050675347548) (lf 6936723459416915230756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15436406946) (lf 1135023667417153620) (lf 15436406946) (lf 15436406946)) (node (lf 110514274869385) (lf 9150512901047276126260) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 792727002301153292) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 11812519974) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3408241) (lf 1098992670099800144) (lf 9740205152082650513412)) (node (lf 131954281685136) (lf 8265069165716397735952) (lf 131954281685136) (lf 131954281685136)) (node (lf 132506252353743) (lf 9150666047623862812768) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 10738630676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417992845) (lf 107215269134364) (lf 129756331606096) (lf 88520417992845)) (node (lf 3825639465) (lf 1144024264971190300) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 1062965524495695952) (lf 16711885001) (lf 16711885001)) (node (lf 9150688575524852891828) (lf 801734202898137130) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 33537051025429) (lf 927848738507571264) (lf 33537051025429) (lf 33537051025429)) (node (lf 175926223028284) (lf 7084360466799689891884) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 8707745983091911983112) (lf 1990891) (lf 1990891)) (node (lf 2089087) (lf 1044931881579905060) (lf 2089087) (lf 2089087))) (node (node (lf 1400875) (lf 1144037459110920259) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 9372062981116543303732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461640) (lf 6936804511016068513804) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522869) (lf 8560226090190170095654) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 8707709972986590625834) (lf 1138823)) (node (lf 130304007577771) (lf 900799095143366672) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802430476) (lf 8855446067257749012544) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 68727060930605) (lf 129751768203276) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3375485) (lf 130853829984306) (lf 13624500363)) (node (lf 33538930286613) (lf 94560953106460) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632900) (lf 1062965519932293132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 11812372500) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7674566190327676371080) (lf 107213926793256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819259563) (lf 1144050653250650140) (lf 12819259563) (lf 12819259563)) (node (lf 794717) (lf 81372987424776) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 846777895753318456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12953329809) (lf 1144019869408149568) (lf 12953329809) (lf 12953329809)) (node (lf 117111478853765) (lf 9298086849239174463532) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 747685508469276684) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 9002857874867945439268) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 936846590839750706) (lf 2483200005)) (node (lf 130304812884109) (lf 1143993478645350416) (lf 130304812884109) (lf 130304812884109)) (node (lf 936862535504150670) (lf 9298113886230101524552) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135039063399366828) (lf 7674611224670521081870) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 774698310208405636) (lf 79169333723152) (lf 7674728343549600366652) (lf 774698310208405636)) (node (lf 134702859460787) (lf 1008900880973791260) (lf 134702859460787) (lf 134702859460787)) (node (lf 729111) (lf 14161313828) (lf 729111) (lf 729111)) (node (lf 66528306045013) (lf 114359142055956) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981059645553156100) (lf 138546787147816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 68723570810925) (lf 1116991671687872552) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 6272640657369000624136) (lf 1843297) (lf 1843297)) (node (lf 8523833451) (lf 1071971071261786192) (lf 8523833451) (lf 8523833451))) (node (node (lf 88255274414894044026257412) (lf 1008919579315667022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 7822284277342989189172) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 6936714439023520940044) (lf 16040911047) (lf 16040911047)) (node (lf 3293467) (lf 130852890460196) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 1062952877964492860) (lf 2617319431)) (node (lf 1360147564766511142) (lf 7600923328666862616592) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 7583965257) (lf 9372026966613175435342) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 8781713106670514438158) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927820697673220230) (lf 1144021517400522768) (lf 8781587035567761784900) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 954868679756480540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 1062965522885083192) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028053) (lf 11007164452) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416458889) (lf 1008905279020490804) (lf 12416458889) (lf 12416458889)) (node (lf 8523358271) (lf 1117009263874179112) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 1044931879700856840) (lf 942187) (lf 942187)) (node (lf 14020088509751603462204) (lf 91270471270436) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 31338833174565) (lf 1080987066810892384) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013061) (lf 8855392017465150701620) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 8707628891700623392780) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244331) (lf 7010591501604692099110) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110510650499207) (lf 3506545) (lf 15570698344) (lf 110510650499207)) (node (lf 12148170899) (lf 9371873810140984098832) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 9372063005305799114848) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792662138960) (lf 6936714443421567451156) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 97316511015049) (lf 116559171977244) (lf 129757942218856) (lf 97316511015049)) (node (lf 8120639529) (lf 1117005965339246620) (lf 8120639529) (lf 8120639529)) (node (lf 1007709) (lf 15839420524) (lf 1007709) (lf 1007709)) (node (lf 8523817079) (lf 936842191719497770) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164980977407000588) (lf 954870336271843392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 9371756731943835041836) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990819) (lf 8781695088973470040072) (lf 1990819) (lf 1990819)) (node (lf 14093884494345342271550) (lf 11812503588) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15771984011) (lf 1135039058432458864) (lf 15771984011) (lf 15771984011)) (node (lf 647243) (lf 8265042170506912530496) (lf 647243) (lf 647243)) (node (lf 1925227) (lf 8560136003903971360780) (lf 1925227) (lf 1925227)) (node (lf 3178813) (lf 127554489745446) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 8560226092389193351210) (lf 1204363)) (node (lf 103915460059277) (lf 1080943082922541072) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 9150666030031676768320) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 8707529813608332689422) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957195) (lf 3473789) (lf 8707709980683172020280) (lf 1140957195)) (node (lf 64325255864341) (lf 113254932480028) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 116010289102868) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 97866467393556) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 123151745089571) (lf 3422724115) (lf 3422724115)) (node (lf 137451705696434) (lf 900814488306286632) (lf 137451705696434) (lf 137451705696434)) (node (lf 8389369941) (lf 96767761776648) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238713) (lf 882808891795603516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 303139) (lf 1008916274136809507) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 9371900847131911159852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 846764700271607820) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 8560172045895129923620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 846777896827060280) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 8264916043329066860560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 9372081006510169096264) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 828759097989333006) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 94567463469188) (lf 864770297789153296) (lf 8707800054874742849596) (lf 94567463469188)) (node (lf 103916265447589) (lf 1144008871808172060) (lf 103916265447589) (lf 103916265447589)) (node (lf 581655) (lf 14161362986) (lf 581655) (lf 581655)) (node (lf 68727329169461) (lf 129752305074196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925125) (lf 878307491996762156) (lf 12147925125) (lf 12147925125)) (node (lf 11658900736126696718380) (lf 927847081589604392) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1585320401457348688) (lf 8707610875103090622472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072827) (lf 15570567272) (lf 2072827) (lf 2072827))) (node (node (lf 1026919682631049378) (lf 1135020366734786638) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259970569) (lf 9298023803242437673012) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 90169349013516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 828759099599945766) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 12752126014) (lf 11208351879)) (node (lf 106114751766673) (lf 9150449830861283524624) (lf 106114751766673) (lf 106114751766673)) (node (lf 7583965201) (lf 9298167936022699835476) (lf 7583965201) (lf 7583965201)) (node (lf 1080995317913796814) (lf 747685509006147604) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898505) (lf 94568939094044) (lf 127556503011396) (lf 44531361898505)) (node (lf 4228325415) (lf 1135012667535654940) (lf 4228325415) (lf 4228325415)) (node (lf 8120901705) (lf 1098994320172548156) (lf 8120901705) (lf 8120901705)) (node (lf 136905641074869) (lf 846768000148668454) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 101165808386184) (lf 1116991671687995444) (lf 101165808386184) (lf 101165808386184)) (node (lf 17114341567) (lf 1135030259721961512) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 11812274184) (lf 1925349) (lf 1925349)) (node (lf 139104664395965) (lf 8560054952304818077732) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727112241161) (lf 1117015863829921888) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 8855446060660679245876) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 882802293383659532) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 101166210285606) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490069641) (lf 3277173) (lf 16376004724) (lf 13490069641)) (node (lf 1482805) (lf 9298113855443775946768) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 9372081028500401651824) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192107185) (lf 90169885884436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114910844559503) (lf 123151745310748) (lf 130857722298476) (lf 114910844559503)) (node (lf 66524816023593) (lf 1080980466318344220) (lf 66524816023593) (lf 66524816023593)) (node (lf 614427) (lf 6272523563778688778248) (lf 614427) (lf 614427)) (node (lf 17114800375) (lf 11409817642) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164998020038557708) (lf 1008913531800387648) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 129751499767816) (lf 7315726437) (lf 7315726437)) (node (lf 140204511772862) (lf 9002812838871671652388) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 24741897609229) (lf 1135043453861691427) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 9371846814931498893376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 104463000387596) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 134151559610406) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 1062946280492073002) (lf 155659)) (node (lf 33538124849165) (lf 1144050657881211000) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315529741) (lf 9298086860234290741312) (lf 7315529741) (lf 7315529741)) (node (lf 16040943819) (lf 8707800028486463782924) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3424633) (lf 8560136024794692288562) (lf 2885804043)) (node (lf 33538661834789) (lf 9371954874934276915216) (lf 33538661834789) (lf 33538661834789)) (node (lf 696403) (lf 950350790235832332) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 792727002838024212) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114909770817677) (lf 136352529055772) (lf 114909770817677) (lf 114909770817677)) (node (lf 136352328261812) (lf 1117015860944044060) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056413) (lf 8707493781512778776584) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 129754184548460) (lf 2039929) (lf 2039929))) (node (node (lf 12751995022) (lf 1116998271643877440) (lf 12751995022) (lf 12751995022)) (node (lf 1663171) (lf 7600959372857044434988) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 6272532573176966791180) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 8781478931584518651940) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 127554758180906) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 810727101253877776) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 9372081002112122585152) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 10738581518) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 3408255) (lf 107764488110136) (lf 24740957921293)) (node (lf 93091568025198314593222676) (lf 138546786926620) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 14161182740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867123) (lf 7010609506107596963860) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 131954482479144) (lf 1220629) (lf 1220629)) (node (lf 35738221977645) (lf 1116987273641295912) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101305045) (lf 10738532360) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521802424) (lf 12751994942) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1400995) (lf 1135017068199903304) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 9150666019036560490540) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 1062937482385784844) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 114360215797796) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 1071957878195994680) (lf 13221601413)) (node (lf 7449436199) (lf 7822230214356251344912) (lf 7449436199) (lf 7449436199)) (node (lf 53331750412361) (lf 9371900865823608832078) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735119) (lf 1071953477867782158) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301739535) (lf 1080943082922598416) (lf 129754989428796) (lf 5301739535)) (node (lf 134702591025301) (lf 1008905279020367900) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023641) (lf 129756533489772) (lf 2023641) (lf 2023641)) (node (lf 139104933028083) (lf 96768030408740) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 188435) (lf 1135014320024813612) (lf 188435) (lf 188435)) (node (lf 12685058221) (lf 1135012667535654952) (lf 12685058221) (lf 12685058221)) (node (lf 123709823844512) (lf 93467615510536) (lf 123709823844512) (lf 123709823844512)) (node (lf 2056427) (lf 6272640672762163413028) (lf 2056427) (lf 2056427))) (node (node (lf 319495) (lf 1008922877850550356) (lf 319495) (lf 319495)) (node (lf 99135754527527676485861384) (lf 9371846808334429126708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 8707610877302113878028) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 1044931881714122790) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3162479) (lf 1044949474571255888) (lf 40134926016521)) (node (lf 131954281685164) (lf 9298059812248247402512) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085573321) (lf 9298276022413756923988) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 846764700808478740) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851336) (lf 105557411520540) (lf 8707908152260916215888) (lf 1225023080250851336)) (node (lf 11437512784544570589206) (lf 1080973869248479260) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 15101272265) (lf 1062965523690389572) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513108) (lf 1071947981517602854) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946378259) (lf 900825483422752832) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047702584) (lf 1135043453861691432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 7674692286165279014920) (lf 1990887) (lf 1990887)) (node (lf 1139548160517701820) (lf 846773497975242788) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10920724715757726105608) (lf 1135030264486920288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8560262142083443769540) (lf 9298239976024551850036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 1098975075497836556) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277107) (lf 8781496947082539794470) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 101166478721066) (lf 1204357)) (node (lf 97318390292645) (lf 774698303697944592) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688330010636) (lf 9150539929242110165056) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3539321) (lf 114361155321906) (lf 13624254603)) (node (lf 64324987412517) (lf 9298275985030361579536) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 950362884863918092) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 855780696156258324) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114910844559497) (lf 139651063988252) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685041835) (lf 1135039055815114780) (lf 12685041835) (lf 12685041835)) (node (lf 137453719142602) (lf 720657313366704136) (lf 137453719142602) (lf 137453719142602)) (node (lf 13872496543863466033208) (lf 828760198708920370) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1843361) (lf 1135012667535679552) (lf 1843361) (lf 1843361)) (node (lf 5704818693) (lf 9298059827641410191404) (lf 5704818693) (lf 5704818693)) (node (lf 6778560549) (lf 720657313635139596) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 7674692301558441803812) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 828760199782662194) (lf 1409392645)) (node (lf 103915460010125) (lf 1080943082922639376) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 9371873840927309676616) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218402152620) (lf 90169483231246) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 129754720993336) (lf 80999653353768227677749252)) (node (lf 134702591025331) (lf 900814488306286620) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 129756533358700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 64329148440629) (lf 103364025614356) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801187861) (lf 136352529055784) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311917) (lf 954862082686615592) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 8707601867903835865096) (lf 794719) (lf 794719)) (node (lf 2056315) (lf 13154648132) (lf 2056315) (lf 2056315))) (node (node (lf 88253503491431971867082756) (lf 954876383787122766) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165191) (lf 9372080991117006307372) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 6125057699778824273932) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 8781713118765142343716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 882808892869345340) (lf 7231862348606289805445)) (node (lf 7449600039) (lf 9297969740255699828752) (lf 7449600039) (lf 7449600039)) (node (lf 53331750412305) (lf 9371954909019137376334) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 8707745986390446866446) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13892722831) (lf 1134996725959720976) (lf 114361960628286) (lf 13892722831)) (node (lf 134702322458773) (lf 1144013269854748700) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254427451590) (lf 950367285460631602) (lf 135254427451590) (lf 135254427451590)) (node (lf 139104664576181) (lf 1044925284241702948) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14563942549) (lf 927848737702264884) (lf 14563942549) (lf 14563942549)) (node (lf 1135012671898681516) (lf 1080977167783411752) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 876645) (lf 855780695350951944) (lf 876645) (lf 876645)) (node (lf 14020088513050675347516) (lf 7674593222366639472676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 126455045701766) (lf 1144030864524427348) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035271) (lf 9298086853637220974644) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 6936741460621285212172) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424553) (lf 8560090982201348735014) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152083120300038) (lf 3441009) (lf 13960085584) (lf 9740205152083120300038)) (node (lf 1080969475564863632) (lf 8855364976076177129488) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085573265) (lf 9298240000213807661152) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 792723704303091732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97316511015053) (lf 109962102112284) (lf 130855843250256) (lf 97316511015053)) (node (lf 8120639541) (lf 954876376337989660) (lf 8120639541) (lf 8120639541)) (node (lf 1777865) (lf 14161674320) (lf 1777865) (lf 1777865)) (node (lf 9298262528114529304756) (lf 828755800662409258) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 33537051025421) (lf 954868679756480547) (lf 33537051025421) (lf 33537051025421)) (node (lf 175926223028280) (lf 8264952087519248678956) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902529118) (lf 1062946280089419812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10994736873683535806474) (lf 1144037463741677664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769480) (lf 9372080995515052818484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 101164465455116) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359031) (lf 8781587019075087368230) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 103365502009386) (lf 1204359)) (node (lf 103915460059301) (lf 927820693310242832) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 130851279847436) (lf 7584194605) (lf 7584194605))) (node (node (lf 909820592747806859) (lf 3391869) (lf 134152364916786) (lf 909820592747806859)) (node (lf 64325524332597) (lf 98959536488476) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762089264516544363790356) (lf 1098994316951322636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 6789203541226405904404) (lf 1990771) (lf 1990771))) (node (node (lf 7674638247921714299016) (lf 98966985670696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16845889707) (lf 1144052852273938460) (lf 16845889707) (lf 16845889707)) (node (lf 8389402717) (lf 738678308946083848) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554745) (lf 1044936279357980728) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15100813457) (lf 1144019866924638272) (lf 15100813457) (lf 15100813457)) (node (lf 125907571875973) (lf 9371873825534146887724) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 765699906978791436) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 103365099356196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 1062947380406353970) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 7084324422609508073488) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656526) (lf 9371900862525073948744) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1957999) (lf 8560054940210190172174) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 107212047613968) (lf 8560172059089269456956) (lf 79174300680324)) (node (lf 99517816152213) (lf 1080958476085461020) (lf 99517816152213) (lf 99517816152213)) (node (lf 974931) (lf 116010289250342) (lf 974931) (lf 974931)) (node (lf 66528305913909) (lf 127553281785876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147925139) (lf 139648916504616) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810909) (lf 1135006070465789992) (lf 68723570810909) (lf 68723570810909)) (node (lf 12986944728738600517712) (lf 792724803009429512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 13959954512) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413499013) (lf 1080977173353726030) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 7674584201973245181964) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 134151425392676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 1071960077219250236) (lf 9597689991)) (node (lf 1360147564766511118) (lf 7822284257551779889168) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 5436416017) (lf 9372081009808703979598) (lf 5436416017) (lf 5436416017)) (node (lf 140203773452495) (lf 9003074035555431710734) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 10939072540) (lf 114362363281476) (lf 1187857)) (node (lf 9002857884217955877012) (lf 1008911876090232860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901717) (lf 14161477688) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028021) (lf 765703206855852070) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14563942537) (lf 1008913530995081268) (lf 14563942537) (lf 14563942537)) (node (lf 8523358271) (lf 1144030862041055272) (lf 8523358271) (lf 8523358271)) (node (lf 942115) (lf 1062946278210371592) (lf 942115) (lf 942115)) (node (lf 139105067180221) (lf 792727003911766052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 22542605918217) (lf 1080987063388209219) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 9150539922645040398388) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 93467883945996) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326251) (lf 7674674288259443916838) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490004103) (lf 3539313) (lf 1071986465498316908) (lf 13490004103)) (node (lf 16308936883) (lf 8265096187314162008080) (lf 16308936883) (lf 16308936883)) (node (lf 132505178546321) (lf 9372081019704308629600) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657386792527921232) (lf 7674584206371291693076) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114908697059465) (lf 116561319460892) (lf 130857453863016) (lf 114908697059465)) (node (lf 35737953542185) (lf 1135020364117164060) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 16376291444) (lf 761883) (lf 761883)) (node (lf 991351) (lf 1044928582776586282) (lf 991351) (lf 991351))) (node (node (lf 10478164998020038606868) (lf 1008911876090232867) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557171377) (lf 7379562415175108132908) (lf 106115557171377) (lf 106115557171377)) (node (lf 1597603) (lf 127552476479496) (lf 1597603) (lf 1597603)) (node (lf 115457101795695841518534718) (lf 6789203550022498926628) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1053936882281627786) (lf 1135039060579942512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 876619) (lf 8855337980866691924032) (lf 876619) (lf 876619)) (node (lf 7449976939) (lf 8707709956493916209164) (lf 7449976939) (lf 7449976939)) (node (lf 3277117) (lf 8781713119864653971494) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 8707800044979138199594) (lf 1335435)) (node (lf 130304812884139) (lf 1116971880478375952) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 9298239982621621616704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 738678309348737038) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946263563) (lf 3506557) (lf 9002857885863061717048) (lf 1946263563)) (node (lf 33538661720085) (lf 116553870016540) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 950362885400789012) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 6936804515414115024916) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812127763) (lf 123156241842216) (lf 1812127763) (lf 1812127763)) (node (lf 137451705696426) (lf 927836086473162792) (lf 137451705696426) (lf 137451705696426)) (node (lf 6241820701) (lf 846764700003172360) (lf 6241820701) (lf 6241820701)) (node (lf 136905641107641) (lf 1044938478381236284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 352291) (lf 1008916274136809539) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 8855446056262632734764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 855771899526365196) (lf 16443547845) (lf 16443547845)) (node (lf 3391755) (lf 8707745998485074772004) (lf 3391755) (lf 3391755)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 855785096081817656) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 9150359758868735950864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 8265096221399022469198) (lf 5436465225) (lf 5436465225)) (node (lf 8523751535) (lf 846773496498847758) (lf 8523751535) (lf 8523751535))) (node (node (lf 94567664820356) (lf 878307490117713936) (lf 8781587031169715273788) (lf 94567664820356)) (node (lf 103916265447573) (lf 864790088797028380) (lf 103916265447573) (lf 103916265447573)) (node (lf 974871) (lf 116010826203192) (lf 974871) (lf 974871)) (node (lf 112434676557187077582389300) (lf 130851816718356) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14295408773) (lf 927848737165393964) (lf 14295408773) (lf 14295408773)) (node (lf 11658900734476825231388) (lf 954868679756480552) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1585320401457315920) (lf 8781397851398063046664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816755) (lf 1099008062188847212) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026915284114751620) (lf 1135020364117164099) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 9371810779537410097204) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 792724803277864972) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 846773498109460518) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 936856486444400708) (lf 13355835527)) (node (lf 132504104607917) (lf 9298023783451228373008) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 9371954912317672259668) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374734) (lf 765699907515662356) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 44531361882121) (lf 94562496643100) (lf 8781713136357328388164) (lf 44531361882121)) (node (lf 11437260579666500304918) (lf 1144019866924613660) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 15101272277) (lf 12617146428) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 882796797167697958) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118757994430600) (lf 1135006073083625524) (lf 118757994430600) (lf 118757994430600)) (node (lf 17114341567) (lf 1144037459110920232) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 8560090965708674318344) (lf 1990885) (lf 1990885)) (node (lf 139104127525053) (lf 8707628904894762926116) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31338833158153) (lf 1117015860944044099) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 9150593965840568942644) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 936845488912203788) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 7010609516003201613862) (lf 3506479) (lf 3506479)))) (node (node (node (lf 900799099506311300) (lf 3309941) (lf 6936804531906789441586) (lf 900799099506311300)) (node (lf 33538930286643) (lf 9371900831738748370960) (lf 33538930286643) (lf 33538930286643)) (node (lf 1080978823360086160) (lf 9372081032898448162936) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192074417) (lf 6789149498030877360148) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520417976457) (lf 123158389325852) (lf 134156257230956) (lf 88520417976457)) (node (lf 12953526453) (lf 1117009263874179100) (lf 12953526453) (lf 12953526453)) (node (lf 1007643) (lf 792710509358055432) (lf 1007643) (lf 1007643)) (node (lf 16712130791) (lf 101166882226232) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112079) (lf 1080969471201902627) (lf 12819112079) (lf 12819112079)) (node (lf 565315) (lf 8855301941074556616748) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 130851011411976) (lf 7852597349) (lf 7852597349)) (node (lf 140204511707326) (lf 97867541135396) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 59926403964965) (lf 1135043456478969976) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315480645) (lf 7822347334334842257472) (lf 7315480645) (lf 7315480645)) (node (lf 16846266603) (lf 8560172032700990390284) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 801737502104109098) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 1098975077511102506) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 1144052854756982908) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315431437) (lf 9371873836529263165504) (lf 7315431437) (lf 7315431437)) (node (lf 16040943787) (lf 8781587004781436207116) (lf 16040943787) (lf 16040943787))) (node (node (lf 80396297311661228071944203) (lf 3449251) (lf 9002857882564526833714) (lf 80396297311661228071944203)) (node (lf 33538661834773) (lf 9150666003643397701648) (lf 33538661834773) (lf 33538661834773)) (node (lf 1745107) (lf 116010289037324) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 93468420816916) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114910844559501) (lf 138549404860444) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819341491) (lf 1135030259721961500) (lf 12819341491) (lf 12819341491)) (node (lf 1728715) (lf 76974940848136) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 130853696176238) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1556622) (lf 1116999922857476160) (lf 1556622) (lf 1556622)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 792711609138135052) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 9002839860469435924516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3490127) (lf 129753781469226) (lf 872488965)) (node (lf 103915728511117) (lf 864770297587630096) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 7822347338732888768584) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 6936714440123032567822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1946296333) (lf 3441023) (lf 114361557975096) (lf 1946296333)) (node (lf 103916265447603) (lf 139646432772124) (lf 103916265447603) (lf 103916265447603)) (node (lf 8117540287063797563540) (lf 14161412256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306159701) (lf 7674692292762348781588) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46731190509587) (lf 136347495235619) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738221977629) (lf 1135001672419213352) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980386013) (lf 6272631650169745866760) (lf 16980386013) (lf 16980386013)) (node (lf 9187586568371679461560) (lf 936856485370658884) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 9298239971626505338924) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 1071944681640542220) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 8707908128071660404772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 1098979475960266808) (lf 11074183301)) (node (lf 4228210703) (lf 8264952072126085890064) (lf 4228210703) (lf 4228210703)) (node (lf 62127843434569) (lf 8855446074954330406990) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834702) (lf 11812323342) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 130854501072956) (lf 9731956875)) (node (lf 103915996881045) (lf 1080962874132037660) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 130856045117550) (lf 1728711) (lf 1728711)) (node (lf 136905641320661) (lf 801730904363253796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 188423) (lf 1144008874291871788) (lf 188423) (lf 188423)) (node (lf 16980091061) (lf 1144019866924613672) (lf 16980091061) (lf 16980091061)) (node (lf 123709823778976) (lf 801737499822407688) (lf 123709823778976) (lf 123709823778976)) (node (lf 2072701) (lf 792724804888477732) (lf 2072701) (lf 2072701))) (node (node (lf 843815) (lf 1117009268907638868) (lf 843815) (lf 843815)) (node (lf 114912455614661) (lf 7822347327737772490804) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 8781397853597086302220) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 1062946280223637542) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 1062963873080770640) (lf 9740061023700435124228)) (node (lf 131953275011216) (lf 9371846788543219826704) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178595529) (lf 9372062998708729348180) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 1062937482922655764) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250834952) (lf 105564055535644) (lf 127557308317776) (lf 1225023080250834952)) (node (lf 1515577) (lf 1117002666804314140) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 1098994320709419076) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513076) (lf 11141382182) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1946378251) (lf 900827140743299136) (lf 1946378251) (lf 1946378251)) (node (lf 1441187619047702584) (lf 1144050653250650152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 8560136001704948105224) (lf 1892547) (lf 1892547)) (node (lf 9335178535360133824700) (lf 855780697230000164) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10920940896786378440740) (lf 1144037459110920227) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7969930299079227113608) (lf 9372026952319524274228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 11812306956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309875) (lf 103365233573926) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 7231970447087142141994) (lf 1335429)) (node (lf 103915728511147) (lf 810727101253779472) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285802479628) (lf 9298113881832055013440) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8389501035) (lf 127552744914956) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476787339) (lf 3187075) (lf 127555295051826) (lf 11476787339)) (node (lf 64324987412501) (lf 9372062961325334003728) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 950367282910494732) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 936845489449074708) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114910844690577) (lf 94560953106467) (lf 114910844690577) (lf 114910844690577)) (node (lf 16845873331) (lf 1144046255204073500) (lf 16845873331) (lf 16845873331)) (node (lf 1810525) (lf 6124985639985762959368) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 1098976176351641650) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813457) (lf 1135014321366990912) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115941660810297348) (lf 9371846803936382615596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 81373255860236) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 8560136017098110894116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 846774598292176946) (lf 2483134469)) (node (lf 130304812884133) (lf 1116971880478474256) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 8265096218100487585864) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399415980) (lf 792724803412082702) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95117487743115) (lf 139651063988259) (lf 134152767569976) (lf 95117487743115)) (node (lf 103915996995749) (lf 927836086473162780) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 1728672) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 104463537258516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645083369476) (lf 138546786926627) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311901) (lf 1008905279020367912) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 8781388844198808289288) (lf 778319) (lf 778319)) (node (lf 8523849851) (lf 1044949473497514064) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274378863047984037892) (lf 1008919577168183374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 7379562419573154644020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 6272631652368769122316) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 9003074047650059616292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3228003) (lf 936852088397889596) (lf 1105927)) (node (lf 7449403407) (lf 9371756716550672252944) (lf 7449403407) (lf 7449403407)) (node (lf 62127843434513) (lf 9150666037728258162766) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 114358739402766) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892706443) (lf 1135014318145765392) (lf 8781713133058793504830) (lf 13892706443)) (node (lf 9002857885867424759972) (lf 900825483422728220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1062965522482430002) (lf 1777753) (lf 1777753)) (node (lf 134706483601589) (lf 1062939682751217700) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416360585) (lf 954862082686615587) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 1135020364117164072) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 882802293115224072) (lf 942181) (lf 942181)) (node (lf 14020088513050675216444) (lf 8707610890496253411364) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 126455045701766) (lf 1144030866671910996) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614601) (lf 9371873829932193398836) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 7674611223571009454092) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457321) (lf 97867675353126) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152083120300036) (lf 3457393) (lf 1062977067220303976) (lf 9740205152083120300036)) (node (lf 1466419) (lf 9150512881256066826256) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 9372026976508780085344) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792662171752) (lf 6567779561946705330196) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 114908697059469) (lf 109964249595932) (lf 134154378182736) (lf 114908697059469)) (node (lf 4362543145) (lf 1008919572671741980) (lf 4362543145) (lf 4362543145)) (node (lf 2040025) (lf 15570985064) (lf 2040025) (lf 2040025)) (node (lf 9298276040562678857908) (lf 846770199171924010) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537050976269) (lf 954868685058244672) (lf 33537050976269) (lf 33537050976269)) (node (lf 175926223011896) (lf 9150395803058917769260) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925283) (lf 114358336749576) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902398014) (lf 1071953479344177188) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11611234443) (lf 1117024659922944112) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 7600959383852160712768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621465800) (lf 7231970430594467725324) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424567) (lf 114360350015526) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 8560172049193664806954) (lf 1335431)) (node (lf 95119232770189) (lf 954842291477118992) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 9298167925027583557696) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389500973) (lf 134149814779916) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 3416479) (lf 7010609525898806263864) (lf 1155085)) (node (lf 31339638464533) (lf 105557411561500) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 14161117196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 6936777493816350752788) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674638256168252850312) (lf 105564055535656) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845791403) (lf 810742494416699432) (lf 16845791403) (lf 16845791403)) (node (lf 6510321693) (lf 747685508200841224) (lf 6510321693) (lf 6510321693)) (node (lf 136905775456441) (lf 1098979474886524984) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15101075617) (lf 1144021520621748288) (lf 15101075617) (lf 15101075617)) (node (lf 1026937276696404162) (lf 8265096202707324796972) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 96767761809420) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 104464611000356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 1098976177425383474) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 7379472327789397770256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416623758) (lf 8855446071655795523656) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826572574827) (lf 8781415869095107444750) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 774698310208405636) (lf 864770297587589136) (lf 107764756545596) (lf 774698310208405636)) (node (lf 134702322573477) (lf 1116987273641295900) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 1062965521677123622) (lf 679959) (lf 679959)) (node (lf 68727329300565) (lf 8781713109969049321492) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14295408787) (lf 139651063988264) (lf 14295408787) (lf 14295408787)) (node (lf 68723570745373) (lf 1144013269854748712) (lf 68723570745373) (lf 68723570745373)) (node (lf 12986944728738600517712) (lf 6567788562548890320904) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 1062977066146562152) (lf 16980599027) (lf 16980599027))) (node (node (lf 125906229502117) (lf 1117005970372755534) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 8855301945472603127860) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 8560027917512914272268) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 792727004045983782) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 12617908284) (lf 11208302727)) (node (lf 1360147564766478350) (lf 8265006115321614434320) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 7584096337) (lf 8855446078252865290324) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 129751902421006) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 13086556188) (lf 8707908145663846449220) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 1080969471201902620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 950367286131720252) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 96768164626470) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14564139169) (lf 1116991671687872547) (lf 14564139169) (lf 14564139169)) (node (lf 1040447) (lf 1080987063388209192) (lf 1040447) (lf 1040447)) (node (lf 106994141370981130044981282) (lf 1071953477465128968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 6936741473815424745508) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112241189) (lf 1080987068958376032) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 9298113875234985246772) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 828759097855115276) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359023) (lf 8707691956389057855526) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9731907717) (lf 3178869) (lf 15839133804) (lf 9731907717)) (node (lf 16308920467) (lf 8855391997673941401616) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353681) (lf 9298276037806919712880) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 8560027921910960783380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97317584773263) (lf 123151745048604) (lf 134155988795496) (lf 97317584773263)) (node (lf 66524816023605) (lf 1144027563506122780) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007699) (lf 720652915320127496) (lf 1007699) (lf 1007699)) (node (lf 1040503) (lf 1062942981286101034) (lf 1040503) (lf 1040503))) (node (node (lf 10478164998020038606860) (lf 1008911880586788928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557105825) (lf 7600923344060025405484) (lf 106115557105825) (lf 106115557105825)) (node (lf 8929278100447367282850) (lf 8781713103371979554824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 6936777502612443775012) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1417261) (lf 1144046257687216240) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 9150485886046581620800) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 8781496932788888633356) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 129753513033766) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 8781587021274110623786) (lf 1597579)) (node (lf 130303739125901) (lf 1134986279256293392) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 9372026958916594040896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 96767761825806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005387) (lf 3539325) (lf 103366441533496) (lf 3020005387)) (node (lf 64325524299813) (lf 123151745089564) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330671253) (lf 950367283447365652) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 8560117993903508357140) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 123151745310760) (lf 3422740499) (lf 3422740499)) (node (lf 137451571396778) (lf 954857684640038952) (lf 137451571396778) (lf 137451571396778)) (node (lf 1024093) (lf 936836692550746120) (lf 1024093) (lf 1024093)) (node (lf 136904835801273) (lf 1062952876890751036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 417827) (lf 1008916280780783688) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 9150593961442522431532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 882793497290637324) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 8560226089090658467876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 936849889374634040) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 9297933711458680799248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223439) (lf 8855392031758801862734) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 882802293517877262) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 1008885487810928656) (lf 114361826410556) (lf 1171471)) (node (lf 134702859493557) (lf 900818886352863260) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038938879508502) (lf 116011094638652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434528969722038816768052) (lf 134150351650836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14295670933) (lf 1008900885470511148) (lf 14295670933) (lf 14295670933)) (node (lf 12953559221) (lf 1008911876090232872) (lf 12953559221) (lf 12953559221)) (node (lf 123709622460577) (lf 91268592222216) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816747) (lf 15839002732) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026919682161262724) (lf 1135020368882270286) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877828) (lf 8265042163909842763828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243881) (lf 6789149493632830849036) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522845) (lf 855780697364217894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 1044942877501489220) (lf 13356032135)) (node (lf 132503030833297) (lf 9371810759746200797200) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750363153) (lf 9150666041026793046100) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788341966) (lf 96767761874964) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1224988445433233416) (lf 107213926793244) (lf 129755526299716) (lf 1224988445433233416)) (node (lf 11437512784544570687526) (lf 927851479636181020) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 14564368585) (lf 14161510460) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461493) (lf 936839992696242214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118759605141652) (lf 1144013272338382900) (lf 118759605141652) (lf 118759605141652)) (node (lf 2089151) (lf 1117024657037197352) (lf 2089151) (lf 2089151)) (node (lf 1876163) (lf 97865662087176) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 93469494558756) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57728185999397) (lf 1117015865977405536) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 9298167918430513791028) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803301) (lf 1044931879969292300) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 7231970444888118886438) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 9002839868166017318962) (lf 1006739467)) (node (lf 31339638579237) (lf 8855446040869469945872) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898670224) (lf 14161084424) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507191877809) (lf 6936723450620822208532) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97316510998665) (lf 131952334995484) (lf 134156391448686) (lf 97316510998665)) (node (lf 136902151184565) (lf 1135023662652096540) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608356753915930) (lf 6936606350433440595976) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 103365905481788) (lf 17114783987) (lf 17114783987))) (node (node (lf 1310862) (lf 1080969474624847936) (lf 1310862) (lf 1310862)) (node (lf 581699) (lf 9150449846254446313516) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181)) (node (lf 140204243271870) (lf 6936804524210208047140) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 33538124898317) (lf 1135043453861691459) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315480589) (lf 8265069192104676802624) (lf 7315480589) (lf 7315480589)) (node (lf 15906726091) (lf 8707745985290935238668) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 828759099868381226) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p38304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e42c8859d0b3e1ca486090b71f2a054c0d781cb1ad21f0c7f383bb1122071c42c85d2a433484458c81931652475448889130db61b1c36b86d3162e48345938329242f099482b52158d921b642bb5213865e3c8a8a2c19316520d7c0c98b290df647544888741063a1e048a28182a423064c8e18b28a41f470c58c520d8c9219342bb520b89de057a904c0c702fd481e886920586d2480e42388491001480627585e50e5147368e6882aa3ff20fc8cec8a31141064e8ce819303162c620c9d19d032647f60c68b20a3f30cbc8d3419383262c7c351910d107e228c45091f9162e1b5459391fb8e5e479629886f706a61dba8cec193163e1a8c8f2919d164e1b548e08b171642474c0968a92a3f32a4c8ecc12d23b146760c98b1f23ca1a8c8ce83571e4946761ac8b19233a47a28dcc189237214ea0c9c1930da62c9c8fd8b210a2a1cbc36d8b170d462a4c19a91f8832747f43698b2723f62c8439786db162e14c43518193066a2a4a0c9c5150e9e225444b88410a76064c8dc51fd8da62c9c8fd8b210a2a1b6c58b86a316320ca48f451fb8da62c9c36d8b170d462a4c291833523f647a458c51fb832e47ca8ead1d5163e1b6c36991fb23fa2c840cb834ca3fb47ec8ea8b1f0da62c9c36d83230d4614b428a834d06ee470c594872f0e9e225444b8841114a14ec29c843b0962135c3b68b1b032618d451184631646179434851fba3aa2c7c3698b270db60c8c3518a93069a148c8e18b290e5e47cc59091f98e9e225444b8841114a14c429c84b123ef1dbc8fac34f030147ce27091f18a4a15128f7c76f23db228445187f906d147ae31e8770a3d31bdc1a991d0a3cf1bdc8e851e58a36144459391c11641478e1af8180a3c30e941f651db912e2252416c899105a125a8ead1d523b62c840c891df86b20602408c8971021476e8ea8a930a3a121435184d123be476c24b51df89a2471c5948a930a3a20ac44b88410a6214e28eecb170daa2c9a416c8871059476e096833f162d475658c91c716522a4c191835323a9476628e91d2a3af029c0bd51d3890a474a8eac51d090a1a8c37b91d1164e1b5458b91cb025a2c848e9c4d1092e175c88651d18a621cbc8d3876f239f22548e6c8971149472e273818d236147263a091c4a38f1d0437d91c586be1dea8e1c7410df60d6c3bd51c189ce46c28dfc74f0a7244968928894a37b1bec2ec85770e7e19243bc51bb890e1b5c3028576a373116451151b78d461d3a8dac6c50da215da8d9c8970f6d46c62938544a35f1c348d6c8471092222a8d5c8a30ff146a637d877aa34f1cbc3a751a584ca3c2a8d1c347164e0c8c1a7835f16524686298872f0dee1dbc8cfc8a111461fe41b5519d865e2a4a0d7c037035d16e604591428b6f16e42db84cc839f068c2dc81cea2db068c0e583050dfa45b28cdc0410175466604580b2a32f1f843e051958b1e17a28c9c593226a17b28c8c58f0c59463e07680b28ebb08cc3ae518d8eb2165c31840bd8b2e1d8a05cc0b9001602f28c5cb6b05de2c5a8c4c6830b1e16bc2f451878b5e458229fc4c3098a14fa3fac8670fe9461629284a8a307023c0fa475d808202ec3ae834ca303442405d517f834e0ab434e8278901720f4405517d8eb20d328bbc66522ed45a63329168a2f70ea4012517986fa12441c751778bea18628bac6630c5145ce33185e8a2e3137c266516f8cee17aa0e7c05f039d45b62dc84cca25f012489747238e461314395516b8ad619623c1c783000d455602d91548f0b1e14003475d8eba1d54884487d8342011c16381c08fc3223c3f0478f8f1e21f28b4c5f50b4a1da630c855710be223c42647618ec214143b4439f87020e7a8b3c5a90bd14596404887b90ce21ea3c5c11b10121e2c3d7812ea2c70684021822d0371458602d81cc90c700540a147918f22218a8afc1a1009616840df47d58faa21562ab879110a945761c1805d085e16cc1d7515b8c5245662fe85ff0a19455e34e86e6a29706848ab81bd0ab2156c8a551578012002c8aac1cd0ac607d28a9c60103e91f963c587e4a2a31f443cf514f8702012c2d0839aa29b0e0402585a107391ec627084aa8f1f1e3c3d847d1911e1f428a5c1cd002607d23d1c83d0f4545263d0880790fe201a8a3c1a1009616840de484f90c21f1643f87c48f0f1e1c4278556a28b023c8a1c60703e918ce29284dd0a8518be317855b0c653aa62cc875e9cef3aa473b82a11f1d3aa614f82a31d514506379870f227f0db489ec885110e1ff229fc53f0ef2142c218481590e2205289dc4e508e6150a2f8c019001216741ce45ef8be215642f7513989ce151289bc08b042202ca89ac3d907921332899c6070cb544c618f83ef8e8a1d0c2bb41d1874e0ea40e843e987de130c1f4512f8702128c2ce839e8c0b1814301850ca25b13b40b0512b89da058a2ebc8410bab225c415454b8bae152c2ea47b9905a221c3dc51298a2e05cc29b91278f6e449644b8840a2470fcc20547938f26209a890c4e508ca446c88fc5030a8144761d28436a2370e942328432a2331d043be465f8e761d9a32ec65f0ac6197288bc4ef02c544561a8903ca227116c05380e2a223187c3138576a21f0c140af510d8a5a13442888538a217144c22c840aa213023428651078ade156c02381c0a20b048413c5103833606ba880c0410169) (ReplayFast.packedGroup 6 0x228c42487ed108e174c1724259a4fe2dfc12c82e71272064c17581c316d613bc36a882704c63f2c0e586fd0b5e1c9a8aac6210c3646e2413c1892412209a12ccb7b04b21cec18e89390302061c0c4808f22aa4a561ab81932527098c948c1c31f7d096639d8258a51f05fc76b928d80b607223f7c193038624e40c4817f0196072477342598326070c1a7893909de096451a82630172029c6de8c870b6e072a12cc18902fe02fc0668b77087e191437b85310fde0962413c93912760b9c175816302be2dac3f8c13500e1096616f82e504de12ec18f841f03d620a412c87df900a1f7a3f7c5310fe21fbc4248887104e229c20e84f90ee949fe0c9927f17062e8c2968b29108e2124400835125154a261a7836ca4ff064c93f880325114a2e17d836ca5131cec18d826f06aa064c17d86f306da1fe445187ed03860b7a943d24506d92e1e0e182e490070d3c29886f303264a1445188a10ee618d43f682fb100605f431e864506da2004424884716522e445ce81c305ca12cc8a085cb170e2166233911c900714c43798193250a228c450877305f605fc40182630c8a0db44008849108e2ca449f8b91038603440e48ed6900714c43798193250a228c450877305f60334322836d1722200c42c8b28a50b0bec3fc836ca507095c940c8a90fb721c43ed527f96f6145c26c85310e7614e441f88a30fda49fc18d826f0de60bcc0e1835705bd49fe4238849111620fc45188a10fda24e43798531069e1dcc31a86450c7a0bcc0e18b7716fa1c3c16f85cb04de2dd418f8467223a0e94047843107ee07d293ec1eb063d49ee2438b1ea4f31bcc397835523dd49de3869269a4d2225293ad1db0ff5496e92d870ca3df14c48f75273828204e40125271814e05ca937c137004949b63658576a35f136488686b5235d49ae1938368a47f14b428a872f247d49a644b8882a4cf1ef4424889ca4cb138c0af5263825a125a930c4850d5e125a92fc4e90a89497603d912aa4b71754441407180ee01c401252598d6a1c3292bc6f323a146fe29684d90a2a46fa92ac4850712124a929c039016d494645187eca49f46744404835914620d425f524d8dfe1c042bb524b89c612a2923c887248d492623884e50a81491e4218538a48b20144014b1b91522096438882483272c6c0c58192a3fb442c20984fb0e9205da592c7350ef52c6637085290ec5064e58d819323f92a4e1a8836883272c641a88193164a2a4c2968b191652211c424880105e20db2921c0b92483029c6d551df8d621c32594c4d90a2e14e2590c6110b8a43ca58dca9316362ca42748b209653477c594523f8ede47fc29c4b2983262c9458c923b165148f623b854696372a4c58d8b29a3c62ca258dd1df03262c9437a8b1906a648ec5908b1b04c63c2a91dc2f106a614c48dec4d90a2e14e4593c847109220041b6411f85be0b9408f8270963f04fc2544b1d89b617143874b1b83262c94298817f017e033458e86450ee6228445488a310e2224c4128b1b0a1e14942938b1f164e1abc8fc4b1b8a8644ec21d91bd163514d626b845d0a6948e62d785eaa46f11bc21b52358a621bdc91752338c361ce43af51a58b2a06ea8d1c4d708be14da0c9c193230b062c8ef4b238a5212a258bc8a311424792511c63d0ce5244e243918483272a4c58c8b2316520d4c0c98b2712231cbc197919f23c9064e58c8193234a13bc39286f90e4616ac8d1818924660ba458b834714462a4c48889130ec2163c05c8577014e186c1368de6a46746941319048a3472a4c58c9233164e0cbc791834d163248cc593832f1e46468c0c052339632469478c81930e4613bc39285ab02c60ba458b83470ec2163c785868304da48c603d85eaa45f0d5c3b7522d853e3df28d2c303234948ae44387eea3731bf437c8576a34b46948dc91fca4531cbc1979218a3732a4c58c8b2316520d4c28b8b1916462ca48d282e70a620c0458b832706d2200442488472371469627791a4a4330d4c8f691e4a35746ac45051a596320b9c0c989111526469439086f10dfa06040e5921916462ca4193834f0a623c8c1b48ee706121fe477d88a3048a22843b951a595262c640c08301162e0c9c0c989111e463d0c8d283070bbe3c440dd828d1da5489e32884308e7f0d740c0473d8e7e1cf42bb520f89161cf43504b239646483a3d8c4870f6148963a0835f0f01488e24384a8a443121c252521f9092211c29c521d9092211a8d2c3612349486e2fd8677232148661808b1696472c8c908c18923c547562c990dea37b0e8c20f4b2396461bec0c984ef237a1c82591c6fb14460d840c98b2304da3c2c66584ef0e421c948ea84cd0b5a48442f585950602052c7b98b17242f0a747495211879a0e94836844f163947761d484cca3ab0d8413686fb14463c2c59181930e421c942de82e706de1ffc438886f0e821dec3bc817d0c6a391c33980c508c6118458e8b2122422c6a8e2c5270ec546f637d89111226177c8de873d238945be2ef91bca28b16a42c7916e921f02e40538df88ba712cc29c419383262ca43a085d290b3201442545d3a28a064c59486fb23aa24443bc9219163e2a4c42c85d30aba1b2434e81bb162e04b48448f951d5a09fc0a5909e90b3484458c832f064e47722e9c4ef242245140c98b290df647543828911121e244c90b920d0c9a)) (q (ReplayFast.packedGroup 6 0x1edc5be85c723fb4b4c8a9c52d0a711ede0c9825916fe0bcc5c084d90a4614b429c8841112e20643db92d116f2121c8a992bb0d461ac45b5813f09560e1c0c48a3508b2029c8fe52bb97021364291852d0a72211c424888b0a89454e5c084d90a4614b429c88471092222c420889710324b445bc84870dea1c3438786a30d62172c5b58b75027e12ac1c392bb146a454c22c80a708ce448c5bb52d189b214b429186af0a72211c424888b248f0bcc2a2c6f50e1912a65bf8b830de609645c085310a46064c25484cf09d2138c2768b7b16f22dd435785cb248e1c22254cb8325a22dec2548544972b06340af4545a5a22dec12c8b8116fe2e0c291819316fa171c96a8b790a4a15140ca826d172a17bc83952d58de61cbc26a86af0e12220c44b88950c221d2a254cb7f03260bcc12c8b8125aa2de429284a909b62dd4238818d0a8512a629284870de609645c0872f0a624b645b5813f09521a8c3868881114622843b792dd869e4b6e0c68180a5b31bcc3978523066a1ac493b874ea5af06342a252d58de61cbc2988523090a1354357870d1102220c4518897107220ac44a849709261d3c3a5816b07fa13fa969c8471092222c71752d197062dfc26c86f304b22e04967c357247d44f689e8366a34b06848d252cda3560db2965c12502bd4b2639c87370aed4b1e0e18fbaa58b221c409518ba3161c8a95fc621257d4b0e94d83648f7f20143df52c186461d8a95fc61b0aed4af60c492bb80f6057295cc35106d94ade2939248a56b0afc165815ea5671c3c44092b1914614c4450876ea55f0bec1b452ad85de0dba3f1c87f0fc54aae8d6870ea3d714c48f552a98daa4a9e1808722a2a7454c51a52a58b960194951c38907891b8627186e0a543025c2074495890a1252923d24711094a7e0538176a53b029c22c8e0a894b12941c8862ca53746cc3fd529982a6354a94bc5c720e54a5605380e6a1b70e2486d529187460f0a3d2c81f0f492e5651a924904da02e45ca52718a4249c2947c885110e21b2946c19522752c8e2708b22a4ff1ca42d684cca4c71c8433b83070ec1492e031807b01ca28d27dbc2cf1f6e0b4290fc7e70f1b001c41e878c963f0bbc1b646e18dc22c7a8a1c1a52285475e24385292495462e33b8760a2a702e405384591b413ede02381bc9c5f1bd4179870e9a7b0e94913411789da01ec08c8117011202ec020815c84b3200c12c4d2f9d26052c82447a7a3661e9a5cec52123ad20c64248830972b029c6f34b91900a1eb25c3cd731a5e075c69e481f9146207a5b9c73b068e1b543b147ed8a621bcc3f64b6d834a454a49fc357170d200e29387ef831a497a3f6c63d0ce61dcc2e9d19d10d112de390920f22dd096612c83470fde174c25b8b6d068e1cec1918517172a14b40c9834f06be2dcc8c586f706de1fb440084b3243d1fb60e1836f05ca49443fc44b79f6e064c3f782f506461cec27784b723522e8c1b787fb112e1edc3f6921902eb13f427981748fdb04940968b23172d12de2778fb7127e064c3f782f506460d3c1af8309174614c437b81c306de1fe43fd88a3112e1f5c3f688a11056200c25984b71722098c947817d24c61dcc31a863d1c5e2e7464c81caa4c71a8c3698b970a3a498a5c8c18902fe02fc06682570c8a2e427dbc7ef0e763edc5cad1a90302061c0c4826325322e527dbc5170a5a0c8c0c982f5069e4a5c1b44b23890e2c8a771c44d0a2e14b41f98bab0f4a1ea44518871103e211420d84af0a6d2e564a3928d1729331e25984b105c932e624284d5025a1ad428e84969757029c22180e296df49141b74803869e2e1a2e9c2590fde0d1c19185d316de462c5d58b6c8ba709641a383050fde0c8c0c982f50ba62e7c40181810312098c88a480386be200c5d145d38a5a145c2e9818103122eac7718a3c975714b4594886f908e2124400836e8ba7145c0c9834f06be21bc2e98baa90df0d3c8de47ef8fde0d1c5b581930e760d7c8d48b7f05f20c141af81810312061c49c819304c6070c9468fba904f21c443747ef97062dec3f78181030e06244134c998dfa176439043af899a1c842f283ae904f24e494692948fdf0d1c1848193038624e44138b7f09de1fbc131928f02fa3f2c0e585b70b6a3264663824b197138be7db8e2f04963f22413c19303862dac1758b830dee24e43828305104e098c65e8fbb235e072c5bc84e30b6d209e0c981c305d624e40c4817f019607247ed4259904e09628dec52d237945b61c884a4904f1cec1af831b063a069c1af8187011e07d4303911884b349fc12c8bab104e2e8a5cacb831477064c13183512521209e0c98b8305de13bc0e18a3b0312290413188269477064c0e18b8305de251c0bf928f22da033406580fb172a072421f8ede84b349fc51d8258a2ab0c0436a876122aa1c92591c6d316453b8e1b788011092211c22c853a947728ec7718192a5330d5482d4ee38a2e0bbc1a985d294772e7c0c981c305de3b8c51d826309de209e05c80a7190e375c4138dbc9dc7064c0e1893f031205fc94780cd0196099407d80ed1722072476f8d930c8a3b94202867b1dc52c7e2438529163d1fc60c4817f02c6057c06387f0a52f1fe440088a310921fb44238539096612c45c3516d84c613bc0c981c31dfa329c76b8827860245b22e9c5310dee070c1b687f91002) (q (ReplayFast.packedGroup 6 0xf9249fc83f233a21fa451c03f112f16641cd4891807600fc253405980b21332447c63f0ce1221e22b8f34910b0494255487f8dee1db243cc4410c22102420c8871903e205a433c6c723751cae271872a894b121c25246c989de1b223c5c2830f152196296912890bb134c67f48538dee24fa428c51123a514e61508538909b119c69e48498a5a468a0d7c58d035d20f629191f8900b14b4594453d8af645da297c52d0a7909c60cf827083db06740f6438f86fa0e3a0d9c19b0365106e297841a892f121424b4493890a124a29dc52d0a751dbe298876e8ee314c43b8476d8a621db23bac5310ee910862978420883f14bc20f44198a5e106220ec52f083906c60cd81b0835b066c0d647eb900a1faa3d5c8490f551ef642487bc8f3321fc3cc478591221e1241dc89110f11f0e44887c2903721c440d47a990e21ea23e7c8710f9d12fe44384be8f9b221c3e64839910e22123c4c8970f11021e44b80869033225c40c44ff914613fa3ebc8a30fad1fde3fb885c901b1fdc4064169907a05a23cdc83d0f351ebe43387ae8f67223c3d94783911e1e0a41bc88f10c9155e42885568f6721342ab479d90a6155a27fc83909fd1e2641d84fe897f20dc25f41698f6605a2043c79d010d001e3c480068a6b14b429a45378a5a14da3b9c5310ee5204e2948812a30713b495e5161834a460a0d1c1a322c116e60d285b883a3068c0e851d58b6a44ca0e0c1a1038106fe0d081be872f0e041cb439d87020e72350c48b0d41048e2468122837706840dd41bd834206f20dcc1a1037107360d181cc8397068c0e541c983460722256c4870959129e24384a68957121c25543fb870a0fea1ccc38107310e6e1c0839a83eb06940fa4279834e09e2882c1a72209461e39a91a8a2db1bfc907514b8346461a6f9c20d229533fe22a92a497070e9c2664b8188ae18448754b7f874a11a41f64b7d8c5e2dee3088f3e96f30fcc2044b7789d62dd62f2872096d748240124a35a49e1c32409c4870dba45b2408c6dd0d964832254c61b24990f160c982590952045c1e288111025211e1d284cc90271384243881316d61b6c09f872309560f74896481396ee2e02408c259170212a41808b6b066a0d3408b84e1090e204438a8f232192052c2558ead228e0a8c7ca481184b22e04254830116d60cd41a683c5022e138424381931e4613340a98189039e28d442380b9014e179467f8dc103b637ca1e2c3c516f514e614d82a31efd0f165ba881109ae14b4254811709c2121c12c8b810a4614e4421888710262de45b586db027e1c8c25585bd070e0584228806307892de612c8b8103262dde13d8335069a0bac84f4811902209645c084a906022dac19a834d02a6064c0c48a3500ca35a2408c259170212a41808b6b066a0d34791472b82be058c09b807087a30f442664117895220443958895022e0654423493b89223322416c6bb1059045e25488110e56225408b8846912b0634415484784b24aea415c4eb0f5b11c42a4472b90222dec2968259170212a45bc84d10a4613ac29c872b105604940968b6b060222544238b7d109620143d681250312058451a8463249624e605f88a186be061a44ac25902b601ec95d4847905604b45b58301024a2df45bd84d11702148c2968539109620143d68841112e225441f88a311422e0c397815f108e48bc3a74847860204940b7818925a6118c51a482b96fa2dec2688b810a4614b429c8847109221cc4208897105620fc45188a1090a125c35186bb16d648bc18086fb0e4e16f48f18189244a28d431a84630ce51cae5bd8259170212a45bc88110e5604b45b58301024a179426885230a5a13ac29c884b100a1eb44208897112a20ac242893912761ca439186c909961bc43518b8302c248fc249872f00c601ec1a783870e9e28d40c383e502de02fc21d80e08e57179426885230a5a13ac29c8841112e20ac24284970d461aec5b583010e55204625484ef16f247dc0c68b7903262dd412c8b81095247dc4088b7f16ea2e045bc881116fa17245bb4f3d913a2076424881c96ff2e0435d8b6b06021a8c5be8b7516fe1c8c37e862f0bd618441c491d4905b12142918335105920c6418889c96ef2df45ba8b79170224ec317861107123cdc79e8f2b0b220e5a408c523031a134c2a4843b08ee11ac51a8b770712019405383a322460f044088818a45f2e045bd852d17061cbc9178b7ea3fb134c8fe52d58b2a17aa969c18902c228d4968c06301cd47de25491f7238e2e0a951c34f030d47de12c8b810e5e2dec2548b7509a6148c29685391086221c409883f1146228496886a30d762dac18091f70a5a2dd40c98189146a117c03292a30b7a1c9c917c6f1245d4a8e26992a2a3ef1cbc29686f723ed4b4612c8b8116f6134c29191fd8a5a14e4420889710564952416c74f025a20b28b7c1c31fcd1b2637d83010e4a1ca4364916e96ff1a8c35d872506022daa3dbc5c71c5d17c606380cb004912a65bf82591702148c0c984a9099e13a42768b7b16ea172c8fe411788e6099408b44a984b217c43db84a9032a4aee1368a3516fa2e0431780b90c22029c6f044a9a3c612a22f8cb7f04b22e043db92d70a4a2de4357818d16f2064c2a4847708e228d405c8b7500ca029c1c48cf71b52367c01f85f100f91ede5bf82591702148c0c98b7b09b2) (ReplayFast.packedGroup 6 0x519600b80192499518e2cd81bca5b3134496c54619722212aa2fc18b030140d61799034a8bb37e40fd9014a8b7167c0dd54538d6a514aa2cc2091ead515e02181b8a8ab40e48248283050209fc83d8e9327b63dca754c5290dba3aa49105453997204b441987eb054951461468ebea89f09fc76953c3a7861c3a955c1db1e8d40d626c85c72556454a7fecffd206a07f47b0544d8036050a74ace95289a3dec14d8e6ea89b0a6414b8e989d2b41fc74a82a31ee9512e2cd81ba89eb01040a1417b8b6a068a0b8c17109ea05eaa24c5ab0e05511e26c9152a88b14a431086dd0ebd510e28984570a6d510606880cf004950fe022943d811202d2a1dc08b016950e6023804b094d50de2ad865aa86b073438085b50f0150ce31a911890231d944088762a86341b40828de6a85f145429b542d834e069418c542b8d3a50a62cb86e6a84f44443b254258a0a0c72a11c009016950862db81cca83f207c9fc541d87f20092a0dc45b014e377290fd21f04e1506626f83eca82f158c2f3541586ae4bd2a09c041008a129a97ac64507460fcc97a877490231cd42548810a78f010c9e354118112034aa07c5d1281b1fdc3e5540b8ad61baaa04c6f7247d501e35d8850a80b11d408c52d389a2147422c80a70a6e219442084fb1032175420792d3092d500e2e8806928031e6c42d53ff884e11fa9fec03901694fee21f93f987e610729fbc00d22fd4c4e26a9312a7eb18943b253f38c761dca69ec45307e60e8c69e53f18c7e31129f7c4e508e60fb29f6c4e508e615229f5c5c51e754fa63128760a7cf0e24796525ba4b6124a9c1c56b0c59401e28c8389270537966f281fb200d4f963e287a0a7c7185c3a853e18c4a08fa9efd3df27c240041028dcaa7c307e40fd8dd8a7bf3d946d881ff1ea94f760fc81fd20a54f6e02393d98b3e07029ebc5c50fd94f563128236a7a701241cf53d18ee6493c38753cf89e6454a9e6c77323ff47fc29b43cd87be0f3426645ad8b5a16ac26653cb8a22125a9cfc591273d4ee60fc9008a45b4ee49e5922d21114f2e144828d1f294ee67da93b921914f2637b92b1a56214da9e3c59b0462070299ac6b50a324cd2418c831234d28d63978a350edd4f1638693c3a35a14da9e0c69f22094efe00581f4a77b11ac2a353bb843e2db29dcc28521294ede0f88576a76b0eec79653b3874a119c1f653b188c614ea9d7d39507c91b7e3bd877d0dfe12a490686df0ec14eb605383891c014eae2e58d74a5634ac441f45d78bae32e29cec45927394ea6357870ca74f13ac2f283e4a74b059c3c652d38d464b4a9d1c04301654e860478024a73f163c3b0539d814e21929cdc5a50f654e66397882ca72f022c0fa5395807e0e7a9c9c3850a194e4690e910ca71f0194072538d8a2214da967c6f7259d4e2e3979234a713182404981f4a70f010c0e0537d8b2e17ec2bb51f18e820c6a8bbc72f22ed20360de80090399195640687ca8ca7418c2488e92878b19543298576822f0f14274937d23e2045a9b8c0cf02fd4cfe2e284db0de60fcc1d1863b08324dc441141858c761cbc8ce933f0ee202fc1a78184a70b029c3088df4a707124c9798412a703146489192f309254dfe1c48d9ea6e320e4962870f07860b9c9b84b738a4e2dca9bec18d07894dee2b286e6a6f316741cb537791164dd690e9152a6e7132c1f6537180c6058a9b7c3a508614db699c88408a8b0bb42a252e5a366476c972536b89f2103a9b4c839258a0efa996c611265a10229b3d21d0a7512a631084a8a6cb01141cc5363808a16741ce53618746474a9afc51109a211441c492eca6bb172c717535b818a106a9acc5cb03254d5e39d83470ecd4d5637d872895570eec6b743c5878a2aaa9a9c73526a31bec3bc534f871212529a6c4c302c14d2e37b92e6a69316841cf5347904a21129a2c43f23a54d0e2f283ed07d2132c8978b76822f045c5555341874a11fa99fd19d103e1cbc31d876d0972107a99ec6bb21f94cee26e91f08f5b13943d65339814e4c6299bc82511521dca99ad25b092d4cce022839aa61b4c34454533188322c6c3b640b7811202da997c46726014cb627c874aa65703140705329881e4c9e40d87baa64b1cec3af53218c224c82991c7410ef54c860538e12a63f1cbc3b6531d897a1c3298dc5270a814c6629091b3103205cc98bc4fb08154c5602080b2a62732e435a925aa62313e43b6530f87ee192c218530d904a1072985c72f0de61db218bc3170a194c262ea8492a60f023c8a153058de61dba981c6450ee510b6302842d07f54c061d28432a5ff32649648762a5fb1bcc91f52fb8746106a97cc03f07314bde2738540a5eb2c6c20c52f3903620ba978c5110d6a4b62977c41f16361dc2976c4950baa210429b52eb8f2621ca974c6f325cf1cbc3b752e582ea1d3a971c6110ce146ee8dd83eaa5c316741cd46ef8a4e151a374c6ef0aba1ba296fc4e70a914b6629b85d7092d4b5e2da81cca5a718343b052bd8e6a1df23cec78d0f394aee31e8772a54b164c1cd43bf877e1c22925c52509ba1502917c6110cd9483e1f9841aa3f3012c2d081c0877f12e41df51f78e6a1de2408c8110ef1474e1f98418a377132c3934141a442488c0a0839aa347132c39451778c7a1db2894c63d06ae1dca69ec63b083133fe2c983968f0b1e143cb4b29874a)))) (q (q (ReplayFast.packedGroup 6 0x5646a8f92e8ab1f08ac317558d8aba15ac314548187e610fc32294810ee5562e0e18feeab131914ac3c0c527f1561621f852e8383166c0e0558383de0c72ac0d15f07d155fe2cf81beaafb1cd43b2557b874a45c2abcd32f189955de40c840a86b70d6c88c53418c3a15da242c3eb26820fa2064c3a501910ff68ed85d50a3e1354357849307fa1212abac43508720e9424143fd87fa1d2aa05c55b2815129626f84a4aae722440ae5571904e1ffaab7d1db06521ac43a7556d86aa4b34974527586ce49d43a6556b8c7e55949758670aad31bcc31e94f186aa53c2ab3c45b0c7e55949758b28aacb18fc9fc5563a4ea0daaab0c4e508ca4782aafc32506dd55769b58750aab721a4435919d10321dbc9b5c4f326d5556635895578c221d32aaac81d10e5554e38492690e9555467b693dd2009553eaa786b10d5e2ecaaa7cbbb0d6a303aaa6c38309121332a2ec6150ce134d6a2e85cb1a69552e05780b100495526271813702b9551e8ca858f29b15516839868120ed09ce1398122aa87156c2b185ecaa8313140af553f8de6496aa9ec3ed07ce54ee2c9839eaa73015401c807ca4b313b48874a6b89aa4962479c45b08ae11045354485890a14643c4471191e623d4012406f8cc61714a2e406d8fca155a000c06d000201ba385c70b09621c42a9bc6f30a3e1ac419491d0aa6b1bcca99c63b2a631dcca97cb1b27f1496e26d851907121ad492d530188d24c02a96c6ff04f154ae27284650a8554a631d84410ce14d3e28c934ea06b1bd481a529f8a424a7a978c4d925e1541e30095069a93077c6a451298dee44a296cc51125b130ae22b8c2a85bf0a6c16f439d8b3a0e72a3bc08b28ed549e01e81b8835f066c0d752ed89a2144497644a389ba128a39fc1910e7d4f6e16693daa5ef149c97b481389be204aa92c53508ba21144138674aa471c0437f873d241a1df28b8c48722e1106622283a3083110b62868091085949de3799277234d21e61f9851f10f1543e22c84132a1e4e32a90c18902c6482403850c387e65272855c489070613bc84dc6fb09993ea61c083830ace157c26f8fa89f231b543b04f83a1563e4414a829f1f053e4684d90c305323e42855d0ab1f5e0a44861551f914a476c3a5551d89ba14949105517870a15b41c1856708da545a7d4c5e907c93d460df8b879f522e1c0ed81e11ea1546e1c085710abe138c2539221027e1b9aa8cc72f0a2a136437992b0aa2f1964218550d9d2a3a8413f8e789fe3196421c4fa99ae63fc40ea8fa8a02711d4a864f5da0263d72a8ac1a91b66081c6e9551383fa410aa88c73b0ec9543e40d8844aa1b0e041c1807b09da0f9aa85c46f070a0e0c9134d299a52354c7b581d51f894e9e1c08383274d542627084a6aa0f084c3165505871225caa81c9ab0712273a064c0c907f210ca971d4970c5217f43bc4b2988b64b8a3a9c4671651128e29284a6873b128c1ce46038b52180c2bb474d8e9a13cc3a9550189d246c2a7fc04529fb16641cf480d8b5e165440654fb856a0c6aa7ccc230c8a300aa7bcbad0c8a2e4aa7ac1a7034a0c7a9ddc08b277553ce2b181f4a9e30db4a77d1ab0ee5518e0219462a9db1654a75c043037953a6437910ca9cf015c08954e58d2e09c2a69c02f29a5535ea6b81b2a9c7248448e8070a9c31654a6fc03d0379537603494db8f361f22a6cc5630c59535e3e087e104e1521e1f9872f290d5356017807f29a74f940d954d1984a191460254cf8b6a072aa66c2750d41532e2d781caa993016c0e454c7807601f2a62c0570399530e02b81c8a983015ca5fc5af0399019e3e4879b00cd11e61d88478a97b52043b854bb89ae2fc29f2d3e5015952e602b92d6a96f16942e854b581aa02d2a59c663292d52ae30394aaa9630aa40b054af8a260fcc29b84af08354e36268938ca95b1bdc268923ea95716d433054a98cc6197225ec4ef0e510b7e14982971f250b7616f84bd05b935260f08d48a94f00a488154a58c02084c8b0540f8b4a1604a0794a3805e440aa50c3d7229d527e3228770a93b0e8c222841aa93718fc225841ca9331a7413c543d807203a4a1e4c2b887e114461554978bf618a2a4ac431087203d424154939d663e9414b90a6a923138429486d32441523e32783ab086146ee27591baa00f134c803548d89ae111429b548b89ae50baa44c4d70a5d45a62bd9168a86b016ca1a536989b617149b45487889618eca42d4810eda12c425c853729074d1c20c5481915222ac412921d083212bc29b53378c7634f437b933680ef138c03b813d02b951fe6ec8f650412414aa3ec72702c251ee01f859307ba0e6aa3cc6010b3608643165477842e010c05d54759202171447754738432512aa38c827108951be294839ea8db003c00e80baa8d716642ce8760a8bb2b942e38a989a6b2a842e28a989a5334a40f081d71a694aaea2e90569a534aac694545d9ee608146f34fcd801a02d26aecd211dc207547664d379aba07840eb8d369abb3f340ea8d5ca8b351647af8dd5040a4052a2cd45903fe07e46dd5459a8ba3e52809d0131f1a07ec6f8501383fe07e46da4f5da022373c1028f589b9b36ac1028ed29b673d748098dcd03fa36ca809c20328b13d766fa8f9103f6404a6e9cdd303fe08147ae4dd39ba607e46dc50bb840642eaa34c14302c1519e07681070865) (q (ReplayFast.packedGroup 6 0x5c0628984590a7510761f98443018a10743d2c7a517555bfe29487350ebd5bf675f90af052e3ed2b7dc48709161bb2b7cc35525755bde0c6817eadeb107c20e84b926215b6e06696daade71dcc58d8420a9e31914a7856f18e3616449bd85ecaddf08640e056b9ad7244a2b76c0d52d4e2fcc2308c129d433a74750829f1ce146861a991a0add718d4b0456e988ee4b7ab73c3010fe15b9643793b0adc712c48e856e18c024582b6fc2e906c95b7628a853aaacb1104ab256db831e05fa9e5c4d127954d3e269934eaa7303a4a9c43af99320eba99fc441267d515613d9454a5eb10f497a56d98dee50529a1c4eb26855b5e28a8848adab177439056d3856e5b4634e86eca347130c8d156cf88be5222b66c2f506dd5b2e39783292d930ba490c55258b925492b63c0650b9235d2b62c83f0a755b0e2ee8728ad83165c37656bf8e5e1d42b5ec48d091609e243bc8770d795a4e39787709fd75a4c7f58bf4ad271174b4956bb8bca0fa2b5cd367115557b621f95ec9117136444556b78b621c0a064c46901914e4e2f09392a333010c8cc56b580c603929c9c5db0aed12262449392ad6707fc8045699ad3222aaafbc2fb2bed5ac6231852ead5f29442268beead4f5a9c528846317e95ab62e2866cad573d7c7d882031b755aa622f844514a55a9e22f845d14b15a9652e86e114a95a8e8928750ad434b440b0569f8c264312b4ec2691995477e17b91dead37018c0b05699a43a14bab4bd0bf0e9243aab4ac46f244d59f608281030d253fae22e967c9adb35b47cf81d51fd55a4e2258beead230bb437a9312ad1f1ad4b0545d78bae4432b46cc09266b135409682ed26695a2e2d685e8ad1354f402483e6a903144ca405687887e4fe49a38536ad0b09cc03856838c762b42b40c735288a548ab3fd223095a137c8a75523aa461dea3efc2550fbe212ab3ec445180159ee8f7966106d159e60238142873b01241ce5677acca0da2b3ac2091e0959ce400921d29114f3e22e852e911722049e7888aace3129c9709222acdf0e8ca44883f2cdb207c9a253778b963cea9bad37510014ace37992b30e1e13cc9bb52b38de64acab35c047037159a66928ed303aa3b9a139c13504e5599626c9664accf1c14182562b89da04f4b1556658ff220049e7d19d243a4f3ab31c6f3235d59863fd91b302e9597ea388672a47b149c91e565da8d60e7ab2dc32b2c75596631d96578cba3d02b2ac2f3152d594eaa48024aca316642cb9220ac9f1ac42a2564d84be045aaa9c72f0de6554ab25c523066e185cb1d9267a4ce1d42b24c6a30955591e2e285cb1681590eb21888aac8b11445f85261a5d247349305643a43a58a29d4c4d527515906357960aa65b147c996535d89b64d72b1fc36b25374a6c0bb563d95fe0e245744a6594f60e2453253cfa79e4c1243bc7b310ed58ee29080ab02ed58e622f80e4ac6f070c77356358b0206cab19c4e92c31153e138854f036558c635795e2ac4718fcb11562f8b1a06cab16c0a502ed58261c4960926c1504ea0980b48e971024af3874aac570e4c44894132872013229fc53f0ca211ac28185050862132c3bc555d8c22148c053845b02ee1eec3df881b113e55729b0c43d26c158a626c9624a4c3146c930562788e618cab12c51522a5520e27c83a3088a520a9e2c51509b24f12b11c67325d6107a5b7cb6f11194c76259931cac43185c054936b2c01587e28f875109f21022b0ec4750d25586e2208af4ac3311dc2a4560b88a6582a994c0a726524a7ab0bc6111605483e21f920eac2b171c2e28b38ac13575cb04561387125822b08cb911065583e3d480e2ac1b0bb4521560b8a320e242e283beabdf0fccaf7555986525562b04c4d50a32124ab03c39107c958166f38d5b01ae391a8ccc2172331507603a941cac0716641cb43bf89b60efab00c51f065a4f8aaffc6a3227d57f61fb924cabf7206c20455f98d461c22950c4e508ca150240ac237046a183495043bf892620bc2ea881511060efaafbc5c70e1544fe89f870cabeb18241fd51238886448aaf9c86b0ce957c679e8410abdf110c20d491389ba244aaf6c4b923a557ae27283a508ca0f9a8bdc38322f557a622d956aabb354f402283e6aac34b24aec53af88ca0e9427293af2ac155beab78882a77b116c0548615081d14fe328846b277a14fc2a055e7870e1a8ca8e55e588da18caaf1c6f505e21c32af0c6af0e9d577e36e9222abbb1b743138766abb7207c21055d98eca1d8c3659110abaf209441755d5808655fa9bdc55926f5574e84e829d1f0d57462af85670bd1567e2ac959eab9f159c2b887032a9957362d685e69fe3159c1c1856d070a3fc2ae5c5610ad217a2ae4c2130c5d501603d9404a693012c9a455c78b8a436aae2d46b072d570e2ad85630bd1570616095bf808e06faadec5972a0d56ee02381c0ab7315842b7862cab6f156438155b58b6e072aad9c4dd12264b8425155b1910256be8ce9128a70715749c144138342069411a440d881a13c420955ad8b8a439aad5d5a50b3214343a28628a54b0f5495255a982420aac13c526189aa4982ad3c4230a1956962cc85ff0c51568e2cd81beab431804314559f8ac618a2acec74921e5566e23683faab335634a1455918e5e5642acbc55b0ad61b92a75c59f044653aaacac2250c5d564e2ce8045073d) (ReplayFast.packedGroup 6 0x46cc8ce88410ede12c48a957c98c8a3d02be3c19523815f160c48180af8713bc1808160af8306240bf57bf818a5bd2b73c4ef2dcd5ef60ca8e96af770ec41c484551b424d9479357b9832e13a417e813f1f26056abdbc6db21395ed61c38125267112d60c484b4af675ccc29d57b1814a039abd7c35529015eb63d58800af57164c39057a98ab216a43768720af4f13ac4234a298a2610fc51457a5888629eab45c4eb07d956fe213865c9e9b1654b454db58b3e56fa6b6c74106be0c723d2c7a51f42088c70247a5845608946da41a983523d340ed8d6c835306a40f08d6c88370fcc3d2841aaf471bcc3b94e4f9fde093c72753d186aa191437993d0af43163c314579fa18e4054bcec2451fcd5e6e28d86af24ad5e6699d814b12255e5e31f8256af2b04d4bb15793a7be08d408b5791834e06941905623818a588abc7c09101a55e36a828966af17080c7aa5789aa9e308460686bb17715e1e3798a6aaf0b59941b55783820603b40bf53dd9eca4f74800578182c65df6079817eab3b567487b55d3ab6a3f9a750d0c90e0e430229ccea10a72574a7bac29f1ee941f6144827c9eef41f414182991eed41f67bf828d20f95d7eac18024ab03192c9b754bd88ea1794ac08d28a4bf13bc37d818d24be140428284cd26a245740bf530d831a3a5a935c157099947ae110952694fb161c10494a294f71914062930d0ed929e631d844f0e5e2ca44348a77903e46748e984b90ed9295622b853a942f285c8c28a5494eb0cdcb1d4a69869e4c12522d5b522dd28e639791ea945319141f994bc942f29ec5348a752efa29f41a98a172f0229dc514884b248a29845228347247629e4bb98a38a2ab13bc8aa4a6185d249aa514d78114ee29ec534977d14fa0d4c50b975f14ea454c40284b309ae29e453085e525522914174832706d21fe4928885314515e06bbe8a7d06a61bdcb7c88ad248a2c7c514577fab5e20fabbed77d238e29e28c3c35f230d5df6baf8a6914ea5dee26c82f12ece454abbcc32315255dce3128f90aebf29a453a8517142d29ee53d9772a5fb136497e5375a6ea0daa53dd75f14f55dce53d977314fa1cbc90c82ef14515dce8e38a7914d229d450b880510964914bb98a7aaeef12e42104a6994d2200c53d4a69942e29a453c82f1065e5dc453e83532eeb47b48fd577394f20cbc549c2f115255dc61af92daaedf0bc495c4a69a38e29f44018a7b0e5e139cbb78a77031a15243d6843b08d62984b6c8a68aedf200c53d975f142e471c53e8353100629ecbb6d34b114a476c29186112d7d5dae37b83532cf55da637d9224aecf212c92292b8aecb070c3fc925105b95d8e180920aaec35bd441f575f865e285abaec3292dbd16ae3b187230e4a16ac964575b80ea44aabacd0c51f2a07f480a55b38a4e535e31291658e760d243b24a399472285c05c832b210f02ac6fc4891912259c27c9c525112256ca7bdc58f0e45154e37d877e8a9b15342a994d69b6716246d94e9987aa0e5a74bc4e90a9139be2f78591055a1a742f485ad09be1baa6e9c1f70c5936ce248917922ca1b0a35fc49122f2459435f47e3820e02e22a7c7d30f8a1f8c2a74daf84420aec0dd45f7810617dc0f641cf839e13322f6c3dd0bd936667838e1f049e3b5a3c7cd8d0f1e3662098c013001601f204fcdaf013e04c414f82851d3136be6d78db31f260a3c7bb4db3850e0a847bd4daf9cde39cc1448e788263027c74b828d1d55027e151829d0516421a04ecdb31ba6082c1008dae800f0a8c248819b0b120df404e81b3013e001c3d780ab02610276248837d0f821f1c3c187af013a04c21efc71f07be17ba0d8c58b054600cc0d8573b80565cec03457578b0206c2baad43f287a0f9aba9c18f27d917b62c985ecaea3065492f574f89da45ec012807507cd575e9a795d70835517e58d949e86bb0d74a2f556b819a05fa998c6112ad51e2602a9410896b03d40bf416d8c220fcc291863b0e5e14c41d18d3d2662208425a881923b61e24207816d0ea15d360c480cb02fd54ce22095328f1f046c2488697025e1e3c360574bae960a5c1459080ae973a8c13f8e9aae9307547e557479cd60a2c7885745ae8a5d1c73d82871ef95d1e14e82851d355d167ca8ead05164222ba1cd69077642daba0c3a707d50ae615c9104ae7f0fdc21c573d802a006c0695535888254d28cad59f23295ceea6d81aea78713649e15739837e16541f557378a265ae2b9ad7012e67518407151b7a36e244ab98c35f22324c1c0c3572fab4608ec0dc572d80f20092b95c03d2e5316540df572783862cbab92c48d090e050ab91d0730e0e41eaab9d0730cd241b2a22c4e3027a55ca936c529288a49b43af55bf859a56fab90c051004e035c034571f8af6169c1de866b0ba15c7665c812d10661efc0b857058016034aa3fd47f2e095c6e2168186ae331d049129307063953ee16394faa4f750d40c3509d89c649ea83fc0890246009213ec27d1ef6421c148907e84fb09f47c9827f213909f613e82851f0d5c5eb5e8cd0ae2b136429756f5903e4674b7a57138386095ab88c65126a557b68ce881f0c8a57b43b6570f89de1c92b86c6ed2a121b9ab85c02d02de02b2b84c2c32afd5c1e738828f1f0d51feb838de1040a51fab83c20704123762b82cf6d1b62082ca3f57038e6a47127c8c34b1f21))) (q (ReplayFast.packedGroup 6 0x4cec3d68e971b5618bc79f84071e5a4d241ea83d71da63cec69281e10b02528c3e4879b0002029c55a861115712e16bcd8a1696fb1104308872f2d7e18ec53b8892946f478c5c79179171246145be8b8b146e1bcc96d96f72db60d3c05f9533170928de5c48a37155945e674b847722f12df68e08b8d25fe2df29ecc18511254bfeb749178946f198c51b80b925fd4e5637b8772a6fb467c3b852ff814e4bd61348d96a48718f49855179946e490c556512b88d6152277ec61121f52df65be8b889df3029c05c8d9e9de71cbc776c6f706ae4bd2770c4e7249211c42f292010a4a1c8c2658ee09dd7348c97c815a9dd350e49ec4ee187ca5a2c2ce93949cbf070c1778fba9cbb11642288a369c43179427784bd09961c8c1f283ed0da61b449ca4da7a24e4a7a15cc69d0571367677081df1d81365637e85d90e51364e37e86f91b231a4c9be86909b1b02248804d818e6a5cc41af9211030e35b43be8321068e1944b9e952c9a4701241cc4d1f832a5ba2686c14f225e0faa67bc5e5276521f6a4886d30a5251ac97f481188ce4dba3c7d44b28b61d823c5c36524064e32360c5290e6a204220dc3a308351afe322841c8c57163c33b862a86e317ec33d862c859301148c042c78b264cca015d8251da600ac43d8f2c80571b04101982503ee1afc1b8802b1da60aec8d291631b4500aec12802b1da502160ce808500a21e0a015c78b06e21afc36082030056368cc0a82c722c500ae3c5802b0d7e1614360820303ee165443e880b234a09ec16482af0f1e36a2405c1f729d91e2e1b886c1040607dc3c5880b19ee53b4690480b83ee53847818da30aa303fcc0443718d7e1b04101982503ee0dc41d883bb076e34342a8880b0576458c0dc803d19ed202e7628d9106ea202c1314d0d9a1a3b146c88d1510160104c144d0d9a1a365c68d8f01020202e2686c2c71a3d1b0e27192208aa30dc41dd83b10d7e1b0410198250aa239646868e631b1a397c01e91eb01fe01f415780571cc20b6472d4551b04a3b4c1b883b707761afc36082030c1a07dc36185511a3f47ac67b880b01711b0e1b883bb07621afc360820303ee0b243618f091a4636a401e982a8d871afc157827b006a0dc41db83bb0b0a1b0410186c31a3e1e3e30b878e9a3f6024405c0ff020e347a361c371076e0eec36082030c1a15466cb8d1b300a3c021b8c6bf0d82080cc1281f706e23b146cb804322c6601c13d82c705763c2472f85511df90dc635f86c106e21e2a2a8c7070aa10dc610181f7101636546ce837104c609946d38d930b4e090c6c080f319ee00ac0ed86c29b4f53246c0824b1b4e16d433f94e7039936561208249048e364c6d3817b1b01202e0fb80b903ee010c0de855901da041c05d8013039a100476f82431c411f8e07f80b88f17609476946c380a660642c298228d7f1b0c3604551806a16147778db30d7e202c309855110b61732361c2011e451b06c12860d03ee3b0c3c583b11dd63bc43618eed0fc6603c0218ee90d8206e41608e5c8fc71b0c7768eeb1de2609476182bb22c63652361ceeb1de216143c583b1304a3b0c0fb82e70fc61b0c0dc803d22551f8e3068eeb1de207dcc078ee908021f8c77946c1a9da3bd401a86c09ddf00d48bc46c38d860b1c01a8e5c9dd76094761887b83ee451a361c2c70592397477c86c322f11e2ec128ec303ee451c778878b1dea53b46ca478bb05a3464c128ec303ee451c778860d07761e2c02393db03723be416382c11dde3bb43a481e30ec22d223c5d82d1a32609476181f7228e3bc41dd802b1dd239743608d948d870b2477c84910f151b068a38ef10b0a010ca7581b91df209ec2489179101221ec3c58eef0e921b0c36087070d2e3bb41548eea8f170abc15d8eeb0f163bb2c16d82d1dd160160809804b05b609476181f7007a537c2d08ef1305636562038d94b05703fcc14c1310165609e08d94e4a31f02248c7582583fa3beac11c6150ba1603ec078d9b1b2a08046d251918d064642c10cefb03f63b4ac0fc4cb0e41607639086f904f1606e2b586ecb03350040355817858e59aac0ac06302b559ae0fb966ab0273bd40ff8f1cb023011c16381b8b01f603c77b81ff1e3d603e10582031ddd6036164945ab01702a450b580983ee02e2c02c1f7300a02e46cb580785924f62c02cf0504063ba2c01c65d0c7e3d02c00d14709555ffe2f297fd874a1d4cabd930f2ff70e448dc57f9831a4ceabfbc13f1225447e2728465223e4dba32ac58d071e19540d75299a0824a6478157f58746112420f48239042208c2ea922b2fe7331c24b52ef8c8a4bbabb0d76127195fc627c9776896f1bec25b57ef8dee1062bf6c4d9088a5faca4e881f104a20fc454853709e64c12bf5c4d90de613e427892b0afd31bcc20c57e783860792bf2d22b198d5f8e178966506d959ceb39836cafc3135451ac6af0de628d2aebccbf0e92332283fc055007241fa9f1c3f32bad4c46291833727c51066a468645107e207c8ce931108315f7e28b97dd814a5ecabedc2f106a246f2becc32b06cd5f5e2948b230da652443af8049112d5eae37d93228283149426e86db2a3a5eac0a057d59636474abe9c19926753cf679e875082ef13f40bb419189ce06442a447a78f4e05c2be8c6450ee95f3e29080a7224549ce9399222af9b14a428657cb8f6a) (q (ReplayFast.packedGroup 6 0x442b6801f0ace144c05a91d108fe195cbdf844d30765ae448057bf8022007c05a844d13f22434053863f1c0d4746267983d07025244c1891c7306623c4226838323a226d4486938d1082212c40c8b912f9e540c27585e507d6018c94a51d1899e144cc1888f1089a14ec41f91d12f7d60f626791c7306623c44a18a08a5a74b4c053832302e160ee05386451c0d60e68e38996b06f101c705582d803e0064c16583391e260c428a844d0a7620fc8ce9832b06b13ac1f55833a38e23c4277954d0de20314478801f0032034c0c3834f25ce3b8c4865831a30a23c48e388d3128622f2a43c513290d60be8c288eab05b034c0bf530386a64c0a43fc63b10fd546e0e18e5a899f133ca8d89df09d24844ae7551b91e2133c8c29211130e250c50244cf803e006426789df01a65bda267c01f0032133c502835f2a35596e13c8320899f23c4465844d0ed6573c26784ed09c614bc4d189c710822064b2d8904b05713b41c083832ba20f92c14c9cf0d5e2822c12c6af21fd608e0c4925cb03349a49d45815831e4ceca8157079f62384c0fd9026acb70e24be751cfa39e5afa9adc43d07e60e8c9ad55158d5e25ca9dac477274f063c31940e5818a03927c3c0651add3a567c38e9505060a34b8351e9907e56128e8c64511e10276a8a809c9eeb09f48e88f751eed474613e82951eed270614b8f0c9367270447e85230a3a26ca4e0c5151381279635d91e89383145c28889ac937f11d49d349b7a76a3cea4dac381139e524450449b387022794a4889c4935b0e040088023003e0064388949112112666293896b8e76122249ed19d23f524661aa930491e324f44d9818d09d22664ae791c1137e46144b589c106a6553437892e711e20cbc4569245255a24624ccc93d2ee226ca4a6c353281124f64cc89b709de46144b588f10a2e42acaa689c10de20d4c8e889ad09a24434a04883f1082212c4df919d236649148f28a6109fa2534b2d893d2ee644a44da51d1a30a25ac1a98381292226fc19791d12d961a8c77c894cb01f1b6c77c4999a30a25ac4788805108620e426c86f505e21c3c48c85cb133213b4aa687050ae2007c2b380190e060d7cc02d2112a37034c0c3550d8a4a546a77cc4e31df13e1e74a950d05020a2c7c357d78a0216b2427c5f50b0e186442794a6ae675ccc29b57b98c7e301abb3c2091ec55c16110980cadd314a491053418c464d0243cc3a3071221e2b69c59f2da55a6e10694dea8470224a119410ab6f1a64adb86e4ad1f050cad8c0092e0955c602a813101a553de90e96dca4cb04fc932487d90fa0e04a4844b1ac4a12c4973487d89c221f21c5c38b0f3953be0e18ff8a9d756c43db54e7889618ecbb05391a0822acc55d86f702fe0604066834f29022aba97fc6f725eb0d5ca405293a72222aa920c8a9104a4d828ded245224f0d4c1b6504190060bf277fd5710ce1369e39d97d697530ba45544ba18da61d8a5ccc0a708152e4e05f9112971b074c8204b7188c2219243bc58910ed21961aa93d6878709a482542fd971221941e182fd17425d9c886486585e221945d443c3a30a0f0a55ccda72e010f0e5b883c2947f0ba4b72490f814e5c04893817087872e6455c8117121e0bf45d08b93147e2ae41e18b8d027e44b403184592e02518494a4b71822e0bf45d08b93147e2ae428b82e716e20c045d491bd069e11640538187017e5eca5b8c1171572243e5b8834d064e2e4c51f890f15710f0e5c98a3f05fa2e84b6783c303252eb61a88a6090cb0bf45d08b9310c92e9e193909e87870bf45d08b93147e210c962845f09ae138c2438065174e2eb41e14ef9827e12aa5d6c84b248a210c41c935d17521bec5d69185022e0d4c58f4ba7909649142e58ba91712471c58f835317590f0e1e183a109992e4e77f8b89a30a045a4a1c6f72f5d0bf617e819512850bf651f82fd157202e40538b89031a4bd25c4c18d147e2ae405382fd022e02e45c4827b064e0d346cd42fd9572065c0008b9316e20ec4bdc8b9907120bf47758ef9147d250e00083b11572250c08b8b9316e20bf4bdc8eeb27ce2e625c4cb71174e045c5c48eff92862ae25d3c4e900020ec417e97b90a922e647758477157202e41c48a3f014e38025c9cb8909d22e4cb0c8ba6972749045d480012d1e4cec5cc4943a4222eb4a738ba925fe1bcc5d0819500025b6cbe092db172602fc1a783a307e653dcb79486592862ae451f835110ca2dc45308e5d9002251690e970090cb0d4451f84ef06025c0441f884b233a4914432836b06be1bec1919719030d21965d686f706a228fc28b836123ca1dccb7c84fd0c6a53dc5d3894510b22e3472e84d71092029c425886517220494b4d9294928b05f40c994c92525250e55c94e7147e13bc4a2894323c605fc5d680bf1dfe09cc180920b02c604ec09f80551732009488680cf107e2e4ca7b844d2de93bfe55c836116e20d3419382631dfd539e4a2894303125b9c90897c103022dc45d680cd069e53dc53086f729dd4bfe5d48189100a20fc8ce9211030205fc5d6834f019a53dcbd15241a4824bfc0ca8a3ea5ff4bfc06a8ab90172029c1318de6a5ff065c920c4e700020ec499d8b9907123cb469192f902b945e631e90e0971f1fec5c5d1b317392e2651f80b924822ae251bd30509fa4a7a000ca3727da13a48d88a370172) (ReplayFast.packedGroup 6 0x31457a5851801a01f2424c517109159beb37836ab09f063462c4ce399c63f82c26c07102b9612e0c68a9eb093016ca105847a2be167cb865729808e5ca2675c3512161338e0f08f4a852b0ca45544293852a0a4c428454f8a9e338c6754e998b263a62672cca119e212446725845880e335ac21cb8d032561061a28116b07f121c9a45255890e131c26094fd2c0600fc1f6454f880649520d9c58b036515362a6854f03d960f626081608fab1f540f64cb785b232daa34c487091a1304a34583b890e1234b3c5839807e53f2c1bc48b090e164438d86eab05b19ec2fd865ab0530104b92581b8eb2606a800c4c10a193766c1490011b9608046ec50018416080c80058299bc240140ff9052b04f453c6da9220946b135451a4ce3880e338ac0dc5972df560662ac855b0cb149562028ce4a1d7119c135507d9ff643dc0ed8d7e9eef40ac755c2451ff539ce26992548a7314e470090d5080a437a215c4c70856143229cc53921d6100c7094539880260da16fc36d23561dc2148c53905220b7c73982991d553dd65fc8389181d09f67ba8f7704f928d617d8a349eeb41f47ba4e7997ae0e245e142918a720b7c14882951cf106b601481ad29b601aac0ac3b1112d0c5618a850cb00b009c06e8068ae6b375c7b181fb1ffd47fe28a84d923fe4c2ab09c6af2c2536ce33f93fe806700d46d940078066001ab8cc35f2e314ace26c92b28cab00dc32a4f9389ba3e4a8fec51323f95b6614798268c5717ec315558187ee5602777c5891ddd3fc67f88190aa2f545c0c85687807a5c22a76c22329d9518e1189462abeb024cafa550baa1606422b1c1a30ac645821d7c191075d559e0629566aa1f144ca8755e988b651729fac0c52bd14f3e26b93cea653149c9fa476d8eda2c6cbfa526788b25cd244dc521113613ec27c9267253d226e29080a7081e4ca440d84fd11361d428dbc0a70a3e46cc8ed929f02e213f409291b6acdf2004b19d21d276158b6195962caa9b00e405b5529a1e63ec40f08d7aaa0b011c16081b8a8330114a7f9419112d540e145828f1f69194e329907a9f8b3f0c7b481d720c92e367e28b8d1ec607647b54fc59e8e3eec0ef8fc4971b075c5c654518ab6606a98dd4511cf54b2e79884071e4d47462c394a69e0b3c1c78286651e0546fe276807902b943a670590eb04123e924e0c28b1381433e0e18a94a1973d0479a86671e7d28e61aa8a38a1870cac1b54fd9880e42da7a8c1952c653666268882c93cb1cac0a140a18a3a02840958172937f11dc79a48f587021a8c35886af11c63be447a499f89d24c6a478c5272ea10dee25182c52a3906460c88705137e0dec27495ce86f726fc8c2837b03221c14478897b13da1bccae784ed26061914920899e86f746141bd49ab85ce4b2a457d221059a129a3bec6452de90dee3be837b03221c1427195ce891314a44b5437b832212241bd85710e0a157c4b586e50efa26ac4b9898f0d5e22ba4d5c1910de623c44f289ab121127960c8893786aa4bf2244c37b09121cb40c8896b0efa265c5049829126e2432457c8f10ada159c457437b8a660dec29549ab900a20fc8ce9302915f198432290fe86f71df40c888f106f6265c37992f486f72794287877d032223c41bd81910de65ebc478437b8e8e13641bd88af139e24341f9843f2b0a20fc4208843103e206441c86f505e2578c38786a709da540c4d5840b08124d84055916893cb1df40c887052b9d038603180e0937f0d7c00f801930091df63a084890a1e0d7c0c884d911e21df431a8187017e5a1a4d3c43f2a0924de19791be91871914985483d86aa5e6a39fc6af0de6606441e419983324fb2267c51b065227920c8c937099e23c40c8873f118642ac4f686bf11f924461a98910934349141b5492580563c1239fc18d032260b232bc011003e02d20c8c937099e24940c8918512f506460c89839031e47042af856d1a3e18a447883810ace1cfc32b89f914124fb4c0a863f0c2243720c8cd1f11e215b42b3876b0cae347c0c886451341064621d84410322260a4d0c18f2382157c2b68d1f0c522684239819121d2260c308898e93430e041ab89a12db21cb43978489131e14941ac89cb0712432a4d0c9671342269c1ac8611219d249626788f10ada159c4df876b0312366468f86570c8a249277ec8692a51249600c8567039a0d4c37b8d1f2dee02fc77e953312493bf60e18fc901f64b7a6ccc8f1099e24dc4df876b002215b42b3855f003219840e6864509de5f04aa6892105de070c7ec8fc906021c5c0798f50937f26fc8e384ce937f24dc26788f10ada159c2af89ed1a3e063c4fc865723822824314863f1df924de26788f10ada159c8e8983b126e471c3308567003207340c491c70a2610fc4df89ab09ae15b400f966f0a6e20fc40f90c3017e092c1278d991daa097c0fa4937a38e23c42b6856713f2195c31f856700320734a778936b0774bfc47856c5adea5b12c19c0bf2f8160c605f96f4af7f01ec1f551e989ae4d8440f91e8aa0b1914a42c51307e65212995c67920d947468c284cf238e60cc4789831089a14cc1c080110706007c8e8898f0a2652444b980b511d6134405385371082212c40c8b912f9e54144b384eb2f7e17941f5806326555efe4cb88f10ada159c23f8657130618ec70351d1899e471c47898310a66))))) (q (q (q (ReplayFast.packedGroup 6 0x490c62c851708ae14ec41f884b233a2e44c7f921106be2e4c50b5243a48657a4c878a172dee02fc88987a90ffe5dbac87d6db242219749f896f7261a03ec83c4eff9dfe0d9aaf4d2432fb657a2c83c84b317b4914bb75889817e061aaf4d24305e20d44af48a1706da55a43ff8c5d0f520d7c5c9cb93030d57a692182f1242255a462e55558386331c3db553581960182921d185248654d460886f32aaa149caf48a17031a4b7495d98eb11522fc4412985931122ff2af4c4e9032a4a342a18bf108da4cfc5fe5555a30a54d46088c0909b2641aa9ad24310064614604845709b2510c4258b912422285c05389399272038a921d18524860634aaa8c11261a4b6c0bf834f017e54d45fe96db08ca285cc758bf0aaab5dc4921d185181e302426c9443107e14ac8ce98bd24863042816c73b0a4e40b29ded5e92aaa4ef2c37c7fb236661bac86d19d1471642e1fb860ab21318f43385907aefe510a431c03b10c601f2a1dd43b046d64164a288aaaab7556c5944aed9dda2bb2613c44308aa309a9f8d3f10c8a18f461f53f1a7e2318a0b6c44102d9640e22b96b8b203029c93358ffa252319ac7ec10f0206382ac7dd701107e63e68ce938ab1ef0cd444dc61108b6226a53ad1db236629d427e9310b1eb10e4c79c5030a161d8ac78c7230df21bb2c77c5a90e5163b6334905086e7415c1b990b0ac4717141d19622b1d711849eb4b2789b22c9a901d2032c5163a60668190b1cf06d49f058e58a2e4ec2c71c0a52c7d63862b78024b1bf27244e596e6b1bb3184631832f30e146b68d695e2b1b70d1413158d983fa41dac6bcd8123916356be182b90e4d634e1a881c305de2c7c3fc880124a24874663915288431dd425d84f908414d9e9b38800b1a30c9c1978bd697a72f4c5ec58cf981662fc60858cda5564eec9dc58cb88720642c64d4f711392f4ec5f8bd2b18f1bec3c058c5ab5e224ac61d12918156306bbf96b0b17f118cb5c4b27964e5ac2c5ec741205b0d7c8e4902d22312dfe2f2807b16fd62ee1a39154b1730d543b8582788a63cd240bc817304d22beafa8314902f453c457474b8c761cbc28f861107e629dc40b88930e9562de31e863f18a9609ea1c98272afe59fabc7c4e9031a0572215c05d098e1434215978eb16b1144a4458b39ad23e540f090c0b16337e48628203202962be8da8760b15b075c7f3586d860e5d2aaa8d551171955ae0c4956aa1033a4427a4ffd83860b723bbc7770e071a643814f319e6242047be829921293a167428ffca15f3d0c1518e6a9e6361b47c4828d215d3a1679882811d092dde3109491237201245bb889682235324a618110a807014c2d39402b1571cec18f56b3a0ae5acc6f35855870a6152c54d4cb20123f2c120905aaaa33dccaa894c12092074c7e558a79ee655466ad81dd20914ee682b93b91ee54f761c18385086206427aad3dd2aa23db41008f54aaa34f741039550b137022cc4d581f8986607ac52d3bf0379628e28c8e72b1431a3c2d48692b13f14a439b86cb0ec561561c1989f03210136ae2804c9d23006cc2a4e859d0a3a44736589b807202eabe6c4872f991d563ac87553135627e2378432b13b003c0108142b1371a8495f589990b22f02c4bc0150012050a798cf311ec562562718ee8aceb114c1c4840c9d8b3b14b3a8d96b127136429b4ee98a5247e477496e8895b14a4256578b853637b2a89cee92441372ea898f72903b20746e582092f15372e6d881fd1b95615600680baae975d2cc2a8e7aadfb02940c940b3803600340595513a01207ec6f3544da0ee08246f3538780165132748c1eb1d213ffe2ec91b49d130a8c7444ea3adfa3a8c14c829b1cf53a8e75182a31f113cde2cf93869d233cc414b8e8503fa3a42798d5131ffd3c5679b8f2b076e3cc26cecf151b3a3b6278ad8931e2a074c766589383ae07647644d179a2a075c68b589188b63cd2b9bc4632e6d623e2318674b11b16dca62588b8c7e1072c44c0c52ac9621e39d822b04221d8418f94991f9b006c7e645d38c7a174a8b5c56522d5621626c8544b107116422b8a2c8ba7174c5945881818a4bbac3fc35725f9548e3a0952296ff13b45bf587d88d2196ab47d73d2d1d61ee22d86111e795f7e22b922ea547430cbef80bf254561e61a993c8b0ef11649c6812d108246cc969587590825c0298bd31f200b174c336481d9eda40140fd8de08f7b029c3de881d262e4a7ac39c36b0ff22004258d19d243a12c2c38c355233e4ba2c37c52308b6029c3088f3d253d4a6e94d8364a5874b0cb164b6f85e22dbc387586d84fe0a0c7da57bf89961314bdf5047a712143281bd109233540b6264971a9ec340b47b0903704fe3dc27b0c29905063d82816d0471ec60a3481655df8a52577a5bac4eb0df62dd2c35c2f506c961a6264860523714b9629192e4b0cf11ac96f5865831a5d8a3dcc7b9269d47c61af91f0b0c70adcabf5861811e034ac2fc67d0cfe0fb2c2ec42708f9616e2c081e12205536602981d500d150462ac94d89def1b143504ecf81da50426d2c02b1b4a3bdc0fd8eceb0b3149ca95585789c213322f4c5950bd14b2e9658da09e7b13ec27e8f3d081d610e11c9842816f02dc0049410b0ab3e241408f7cb08f17bc8604d399b6a611a671cce31a712daeba68b6aaf27136435896430a895cbeb979792b0a7) (q (ReplayFast.packedGroup 6 0x2a141808361014e29241958ba308b62a240b9812514da5f0a544c3510ff62c7c5ae4173950a029c28e91b3103205cc27d8f91081d29b65ae826b2986397a524d60f0ff61ffc8d987a902e20494be1806308b6039a511d1292356583a504c2ef166d27de092816f2d4127d654289e913da5482466c13b119927ce39d86f904ea3bda466c34b036a0b5a463c17523c9107651199510786231c20e8c7b119a5dac5f248cf8a1249f2466c273151227cc4fa8c7b2dee0634c32813b24861afc62847a78a3a123c0538e79081510761e199511446231c20e991711991076466841d17da04b45f683272dee02fc3d3441d919a09cc5048a072dee0634c32813b24863154c5b841c919b2a444668a4d025a5982466c273119e233454896f7031a619405f813b2252490c4548a71104a5592463d275078665445118911118e27dc5f3812d065e27e696d834f324527de13989f713f2231cb7b818d30ca0d4405f813b2486314c1978ea506d5231e54588c7099e2922463c273060223244638a8b06c25bdc0c698650276490c536865d0c8a610c5165275b2aa288cca883c324ea0cbc96d834f30de0daa93ac32f329a49d4527594d84e60c0446988d106c25bdc0c698650276490c539865d0c7e28ccc21c26b208b0bbc8225661864e5982bd6c35319d641041b598e3162f1fe427e8b1698db0c4c11e4b61825a6532511c3c332a25eb4c218a2318da44341a9884b248a2c7c5b04877a21a21042ea84d110ed288eca883c32f5a610ccad8a2332ba118c28e96b8b2bb5dac5ef4a238602610c1e199512f5a656ccae910d08c620fc422919d104e5be451186f10b7a12f243bc85110ee1252caec3532b5e1fe458f8b5ab2b72a0ccacd77f2219610e1e199512f5a0f0c63a851d16d3634c5b457ad865e468419798432f5a31bacabd3c10999610e19797ad065e2a14c37960e9feb0bbc90c4fe5aa2e0d84b6d96f725b6197405f94c9069e610ccab8b6118a22f940e18645064e3f947e4834d044e08a407d8dc71fea10147f65957b16e655c193990f1799655e37b95330ee62d3c5e6986ba35661aab71c51d0d765b8c9cc584389de0c04b73982302c615842b481a1034a15bc07995390c5217ac40e9842afe71fe43fd92510baa5fcab30c35527d259841b544979062125abb5c12d2d0b0c9cbb549238e5e0cbcb65921905ce0bbccaa81952a2e139cb7b8163018e2cc44919684b2ab1cbc19793e8b2a30f0cca8832f064e13bcbe08189019a1974ca98f41060262dc5f2595382c603cc785576b85d25daaca8d7c52f820624a6480cd0cba3c8c7738f410612091477d594f8c7a0d54397937cb2430d4ca565919868a0bf2bd6d8dd22194fa631e835526f93a96bd68baa87875dc41e14d8186924fa21e1d919324204b490883270786123c450835f329e4af48e486511b020d44b4783491d49653e908835f23c66464c90812d064e653a3d3c0a70f4e444aca7c36105d20d44851814b1d4a3a341a48268975b44344259245175964868e383c317ba44344259245107e1f5cc8c835106d60c8c450835f1ada02fc0f582550c6a4af2c8cd1c732420c9c17494e9064e04b463886bb323164861e191c70a3a2f745f484d1065e6482ca6c6bb25c9652e9a490b6b24b194442c591d8f3a2d921e1d771078555d62488410a86729d43fd4ceb86560cbc8204ba5aaea140c9ab479d86a22c7a36fc79d324a4af21e1c6df09a214748a9883f0fae0f0c1a8835f030e64ec05f81eb128350cc12a46dfa38e0f0c6758c7106a20d2c39a89df13b648441af818715021b7c05f8c6b22261ea43ff8b1f16b10f0e67591c70a3a0f0c268915310962e443a0921106be061cbc880bf32420c8c19582fd128228f436f911317490f0e1b089db13be31c45cf8351065648441af879d068e0f0a675c35f323a0d141978ceab23b14748e3832f242264741af874124f665340c3994b014a02de1af99392e62194405b8dfb1baa09046e4594bb2962e7aca6ca8132971344c90591d86c20d7c0c399390c6a02fc908832f323a0d440f5905b327609a2ca4c2db1fdd651e1a290b0b28b4724ca299388f3b1d043ce59458e0244caca1c05530c165061a49388b27f03dc450593da3ee187c926593b868a35b2c9cc35f223164de06688a0b26b0d7c19059339dae3c0c0ed8d1ab26300e409880b4b25f02d411e592db166064ac95c0c52e2564a60a98f22b24f08dcaea823ab24b19440c85923971e5b7a39ec73d26a16486c6e9152b23f09ac78552d1824a05bc96897c2b23b0d44b0782550fb61ffac8dc2ef05d22cba93ac6bb06a20ba43089274b2330dbc97287faa80f04b4a034f918c1a3e42a4dc0c52935644e2e48672885b14ac21658dd90964914b07c35106d554be193832f17bd4dc622b8672a617115c3385243a6e203440124c5f8e8e56cc820479d868e1b7a0e3c1c70f3930c63228443186130febd680e2986354bc9854b93a30a2e4c6058c5f248613a40c6977118c60d546188a1731ba149c2a196f7087602fc178836d0ffe029cb074c3198be302c63186f32db630fc9f89303115220949b097531861490e5c991851816315cbed8c5e972746149218c0d17265dc463383553226285cc8bd6f7017e44a445499158f52444ac89d6db18825bdcc88c0bf321f1bdca9958ff8c7e57a606297f49727) (ReplayFast.packedGroup 6 0xd941b087d903961e2c886884b248a2e441aa90c304b236043518851024a0584031836b02de1164073478b81aa200c1aa991b0f160d243c9812d064e425c7898e9d207605f40a498871c92358406b8dea8f270d2406a97270f251f661b2893310060d443ec82ef05d22cda3ecc4ef1b2a072c1d780d50f160d249038327166e070c3c9c0a71f76621c6df478b81aa0d8412c8263014a02e46eb43af97c20d44096832732450d961d78933100613bc1b2878b05ce0d543ec910d240e212c19387928fb3291c51587d9025a0c9c0e1862529ae0d246c085012b6a3ef473f8fe3310e44bc6e084071fbd1f661b08259148e28ac096832b255a1fec8d98a328f17200c2778d9503961e2c1a487d90fb91e4e92287928fbb28ac523991b03860c9c7e8478b8f161f66886884b248a5dac3c9c79d14491e2e1b082631456646c9634365875e24cc1b24755874610f49f1442197921e2c37b86452e4e1f743ec87db0f2648ac454842105c90d96ab597c1017e5f141a7880309de0d8454482e70eaa0964195920706c2096419582e7069e0d943fc87fb0fae46cc3c5812d146702ac0b8478b97921914b938256875f24cc1d78a4f064e04b428e835105d228cc0e192ad0ff65fcc8d986a302e236040558a40875f200c277836103125f14be0956b2e9a0724544875504b20cac1d78b168eab1894a6b8d8104be140438a871b2c3a13348ae868a875f0b9c1a781c92412123c1b082590f1604b43aa83af313a546c49a475586122db43c78e651d963c7c84082091b350ebe0c88b310c3618848dc83af060e1d6464c8754875f62ac6548e6505720eba598c02b1cce466ca828da48f171e2c5e74b1796ba2f840e192ad025a3b6c72d87fb06920c24c0891b317463b5476081fb02e12a260c484ef32a524ce95483010daa1cec1a3918b0ec253d434093dd22a90b4e0b9848f05a624cc4d0c18d02fe4c3423587ad1a3e5a3cab8978e926706340bf87ad1a3e13bc180986502c624be02a94c6923b3304266478d814e442a169c91d07860b4c3c6892f12664434425924506a65dac58f8b34926744344259245065e27d2497d52f234265723c6c78d13422eb45f6478daa5e2f84542812d06a2648a169c91d02e60f0c169878d221a20fc8ce884b248a2e448fd827b0a3a1bdc1a991e50ee61ccc3988a89163e24bc499836b0c8621dc22c92d095131e74518478d92222a0c4f089e316b6021e0e182ef06a61bdc13d851d0f3a1fe43fd9251233a46cc42982dd23ca05140a3826f09fa13e439687312c5a028408f82fd0fce0d143c6831f018202640f5808694db0d4cb1f8b1706d527d61aa836a935f1bdc98149a5a33e4c0a169c51d091e26944d78273060213bc4fa8c75014e0cbc5ae82ef06a2070c95687f90ff61ffc92891b30f520b740b889f704de049461c97c30bca1d4c03c9349073e1b6416949a5934a26845488c551353031477149a5935226924d7cb6913430d444d049a986020d44a648b5d05de070c7e9817d1db12686268832f2c4a268442549a584e60c04277836113ea31d4626832f018a2d741778e3b31b6392248ec3c32f8255acbe2834f123a2694bb589a50dee26a45ef9481179926a691494ad323526964d2832705d226a463a8c550f1710fc3c549a985d20c9c096851d280e1aec5ae81c32fe64ab24d2cbe1166e2fb4177832f240d24760c8818909de0c043f89763123a608c09284d126be26a4a0489a4923b06440c484ef06021fc40b185690ade27a448e89af01e6198432290449413070c5ae49f788aa019494a49d78bca1d4a3dcc7b902e12316197872f1fe920ee03193b28ee3179427587528d7b0d5432286bd26051256195832f05f910765c7836482e71074401883b078605cc3b8910d10964914bb5879d166210741e181730ee220ec886883f233a0d5437b87730c86479439887330e5a13f442592450f3a5dac5c8834729ea266c1b58495145a620c9684495a21a21042ea84d10e8e147424a837d10ee4e74462483b878605cc41d8bdb2ed61dc24e9d1ab260520ee277830113ae274cb73836116ae09ac17781c3197a1e0eada8fba8ee331bc28e98d316c515561aa878282e705cc2aa99590ee11e0e89482e923d91dc61aa9129115a4914c8d836c8d7b5fc43b8455582e610741e186bd221a212c92284d109de0f0c28e8783221a212c5c8924507860d44b0792b90f3a29841738a4f08c627dc2aa4783af8a0d3c9ba836d064e282235ecbe1064e04b41a8960f0ff21fec3eb91b302e21af40538a848d7b5f045ae80bf019a070cbcb8c4c82e705cc886883f233a44a420e873b068e53d44cd8173221a212c5c884d1078614741a8937514da118c96898d302e60f0c20e873b068e53d44cd8a6d04f615563a3885109a2147488688410baa12542c4837d08c6212c5c891b322264a54938935f071a0304061816500d61e543cb87831076155435e4a6da21a212c922879d1465266ebe098e92dcd05ce20e83c302e5248627e927082e705cc39d834729ea18f489488a5115222b43d48827248a1e74490899b024a5f0c0318a2b08b64a524cdc73b068e53d449085d523660c0436a8a2b014e116c8899339269e49c407386730182030c1be8387071a01ac0b280630b7a46ec3ca899b0f0529260f5831331120952490c9212dcd05ce4f489ed2dce))) (q (ReplayFast.packedGroup 6 0x4ae48d592ba85570aac4a38c5b2ad6250c6214947918a5b2c59642abb1be0d4c290832f0e5e0aac8fd97cb114a22ac8ed921d0ea214ec2028171024a0624bb142ab93862714b7340e781ce0aac0c7933a902f139c68f97c70a4a256c0c786332c4e121cb6d819125b65bdcba6920900ee205c45780ef01ea03ec76282392a92251c012495b890e59448ad42ab8122039c8e396db2f8e347c6348c63188a0cbc308844116aa4ab43ff882727e219c2073c091238e0aac073493596461b4c29484870e76369c3b1875f069245645bb84a485571d1c4da82ab126a255e243852916465244024813707f70624904873b2ad65d3428698e107f504e639d834729ea04e249ac51716aa55ac622879d087e4d9a155c747136a31744f48b23292201240c4813716d504e629484870e761434591949100921b4c270834713e64d5c09c889722b259448dc857723ba1774012872701260aacc5540e7a38e02444ab8521126a256c4d797c12f8a55acba694c9069e06440c480772412257c1748a610ff22004928921d22a614ec26b8cc7087e30b407381372305257e0c8818900ee48244af8bcf166e009421f81c32a9212d476f49cda68e14ea4d7c9ed13d254bc0c497c12f8a5d3450494c9241201dc76d8025060e04dc091495b86c263440c497c116aa53240e18edb1dae097c1a64935910a24d24abc521238e02444ab895b09c2121c0c4956b2e9a56d490480771dce064407381372a92460c25a8c2b1e6905d622b81750a75256e2708487031256d45048ee682eb21048d9881923b605d24abcc6318d2317422b832f0a76212c922893517b25b345aa4935939a273cb73492b84864052494c2431fcd249e0e18b56910b062443bc13f2ec505d6aab86a30c2205d43a847dd88824cc23ecc433032105d6b0f8175070e22121e1c39109550b4e308930a81cf00940e18934813319840e180ab0c8a371a048c09110060b4a048c0910132039cbb5811192222fa2048c7d907860b4c088834509d203541b0818d2dee1f74293873b2b66150c1358ca70a1a569c04880d300aa5e3c0b182ab2bea62aa3eec0e7022202644fd89ff010e2d921e1c32f07851f66088809905a61474bd682d319d60f0e8d0809882230264073811107865dac52543c382220b4c0ca84e923620b4c04c80e72db65dac5f48bcb0e5e3bb49148bc105ce608a088c2d301ce044419783c310062a323c9c63d2cad0f0e169832f01ce065427491b10785032e13997c1019653d41c543c384e627f4be083af81960e2a088c2d301ce04440c684e9013246c48d08a8c822309cc16981950132039cbe0818101960d3c088923d071627f446289288717065490496db03220e2a088c2d309d2065490496db0322026407383c30cba0dac3fd91b3022205d4092978f2306057c03180f500e203cc2f782e725323c044f786691e0d044690c82e705de24a43f8409985a6039c1e18099065e33ac63e95b30a4e31e40c696f7017e044454783af0a9b64543ff43af8f3a2d9a088c4e90a864a3407d80ef01ea2d9c2f781113265026607383c3075e2a3c1698099025a27e21d7c0e707860b4c0c684e901325f141a78a610ff62d848d88c7c8133039c1e18beb05a60ebc54784e9031a4b6cb7b834f017e0dac3fc87fb0ffa1ffc3eb925123661f343d48b9d024a04ac093978f02be018c17380df16ce026405281c32fce0b742a68250875f039c1e18a03140a0b4c0c782732e9a48241c5c071004a04ecbc742d387160b4c3c9910d1082206441f919d01ce0f0c1938beb06aa0cbc4ad89570a3a0ebc37b91e5225255ac3b984f90e661cc45f18a4b0c6a190c43b816f2216499c1c480bf31311e4e3c9838a875f26bc5e5438b81ce0b4c5ee83c32ed631ca169c2d3075e1f644ee83230fba27641b28355221a212c922883f233a09ec37b91e50f3a1dcc27e84f90e661cc4321910d108220648d9832f01ce1474517892b124e028443b812702de499c88580c101860e2a1b2c73b29ea55ac0c8836493bb0b4c3ec910d1096491441f919d01ce44a43ce8b5e93b31f74195836104b11f76886884b248a0cbc073991c8fb30ebc073832f05a609ec3ec8a8106aa31c44ec89dd06461f7451298ab03d62d641778b1f03861fe43fd87d724a246748d9825110a60b748f280a10182030c0a28731243d28961378b5905de5d9458f47dd81ce0b4c27e91e5115a49143ce8b588fb30b4c0738355075e0cbc638832b173e276c4ef83230dee5f04ab58365017e3124a998c6a875f0ebc3c9c2d309a21474210c35326e90ebe07383af15020b4c28e841d814e29b21d7c0e7075e31c41a381891e450ebe07382d3118a2d621b2c27304be0624904974d2a96639c01242d38786039c639851d02e7634c5b340e782e60f0c16980e705ce0ebc1b2910d237a212a1b2c3af06ca61dc1b283af09a20c04277851d06c22cdc0e1878b0d461c6c22c80a70a6e5ccc42080bf018a17540bf8bcf1ce6054c9d98bc4875f0c041738365100613bc1d78355084204b4193841c88430d54173851d06c22cbcb93878b0d461c5438d84210f265f6412c94d70a02211c5df8e732c2227da3c9c7f90ff649442ea8cc709260e1c3a98e73177d10865e480c508411e2e06a8d811932096413181cb017202946de43af90060eba073c3c302e60b4c49984ef1b2a) (q (ReplayFast.packedGroup 6 0x5d4191832f0d8231c220ed03d0577412c7df82bf05760a9c15e81c320b23d9c8188e8d2db2465c0d8417581ce10ac0ba8c6b1446039c63c8793083a2a1a511c09101ce2e4c193832f17c61b8463b479398f20624ab5865d2f92313a0bac0e7085602445c98a330a2e02440738b9302ea29043c98a23064e62fc5254a418122039c5c981750a2e1b843c98a23065e62fc5464793aad606243c941758a2e138c07395cf06c2280c1a8817518fa1b845f583272cde2a3cbe0818913b25d34063807724dd05d6271832f02e928ce0738c7314460c9c1978bdd0dc231c24ffc383070a632a4ecc189221d15360738a40885715344ff80e708562f8c1939211150e27645f1442b86be1d04bc88187242227fc04880e71726138c2438a330a521224286842b099a1bfc523952d220a1ef4aef95fc948f1d04c9a994123e128ce07392110a9a0d7c0c389ff0e8202445c984e3327249ec9ff8a3314830c9c1978be89467145c51984632cde6524b724a3381ce05d4546454d81ce31ac9088a8113fe2f74193835f030e02fc2a6960e93ff27fc28b80e71466634c5af4a338122039c5c9993911424724380921106be1b845198323065e35b454683512266118c21390cc94674844c9c88a102f60d7c1b08a4104d228cc82d4a41a4220d1451fc26b20ad28ceb988269201209047e549ff81ce02445c986e118e20cbc2918c6b2422095c54049f38da627ca4fec35113fd257e37d895f0d8e27f2512d5e72aad27fec3591fa93fb4834bb4441b88361fea4fdc1952bc927e6a4886d3070227ce2708c990a5248cc5918b770e7649b24f7d4910da6138424386fb26a65bfc3909135228927761a9888493b30ba44e2c3511109257e27086d70bbe1c824aec43d25f5253e30b80ab2c964c4427d95f0918b29d4420485f8ca25da20bac51702e91dd69228a6088370cbc97240e78eea200c04880e70eea5fe420d47bdae7a061a20dc41b142e0634488885f30ce1ef242fc41b1222285cc8b8c608f7b1afc621441ba38e0634b7b80bf23e6063450b8c690f7a619c4158c45184e106c61a47bd8a460cbc12b8c628f17138436d92728eeb1ef4073809112ba1cec3ba85290da64b04591812506a623141b5477586a61bdc3a3876b142e1dd405384592e0220fc420884b233a46cc40c9245172247943b98a61254613f427c87330e624dac55c9271221616141be878b0cc624cc30c894f10be190c3d9478b88b2145c9688bd28eeb1dd4193832b17a2257c1778b508eeb285c1a986f706c2288c62b893317a25b7c3fc87fb0ffe46748d987a9138a30f494f84fd0eea18d43c589d929ae140c4088c2f13ee2d424eccbd1142e2e5c05280b916a2098ca2d81ab1b611e2e2778b5103861e2a4e2c6bf142d25763de80e7012225744e285171222276448a841d064e634c59a441d8a2e10724ecc91106a6145c48a8a4d05d229843fc880124a248748a984b310a628c24e9c35530e527164e2895c939f1914c9549c5922a2714a9791a117be27d4b6487fb09fa46cc94f49cda29e08e24e2ca832d96291a4e1c4fd09e6029c94d495d942e2574b80884b1722491442091b3107e467422c835323ca47ec53084fd17ae2ae4968927092bb244462d474fae02243c55c895d1082049427e838723b659243a7495d814e5c0455c884109f6206488549158db604fcc0783012f8651ec39148d38ca24d42468c4e10db604fcc07830128f9221690297008f7b039c04889150f7a461c39d8b23292204e40928387110a0c8c19394f517c2293c43e851717ce118c9b693b0910b221459184870e7614a428683f129220e1c09288d1014e442c993817091a312248c388d112692216244918713d224d23dec7bd065e471c63a851716d1017602e842f30c11ef604880e7122a25743de88850a42471cc6e88d311a213848a9853b09ae10ec21f8a672ffe29ca3ded1c7122a1ef463a49b588ce5ff24d7d57b2ff61d4a3ded1c7150a029c27087bd017e0d441b587ff0f522eac07180df189a11540318cf718711ef654280a70a42061c1a7963f06d613f43fd8801236620648ed81710e9e049435184ab24460e1c28197cf0f7a313422a932f1871257604880e7122a138429091c712ba26bc0539701121e210409291b31032476c94f84fb09fa442c1c384ab0d461b6c3a78bed147e31ea4d7c521152205d4545495d8a422a14637825718e9255e21f89cd27f5248e2d984cc922b24548c38c5d0a42634c5aa4915922a0cbc8e38c68922b285c8e38c5d110b6374b804257814e61ecaae40e781ce221412b48c786a64cda442c18f2f8e347c3b589231fc9095e0738091110a095a462c7f90ff646748d988c6910b255c4628327065e2214ab58b35179a1e7437b89d2918b26bc44281892ad606040c8834f03124824462891505ce0ba44ae872a922b1bdc28b83692cf61fe4400812524a248748c1915309ae331c0e18b48918b48a446296cb05ce245439549af935e2214a9749af910a0624ab5818132360d3c1b487f9233a1bdc8fd87730c8a312a4abc48912ad04e6244813885571914920949e84af0aac37b8257064e2f44ab592f5178d095e37b8257031255acbe094c925ea58dc5a5425786a655acbe08b51187a02fc95681c30c8a1fe43eb825685570aac39d834729ea266a4afc3530dee2e5cbb98c57128f) (ReplayFast.packedGroup 6 0x24406f80cb04e653241a2838b05fa15a42b789bb126251b404c40df86aa1bcc5eb8bcd05e2135432293d107e627742de96f317860e8403d93ee810f021c0c68361323d021e3ba81110f2633ac19183af0ed65bdc274818d01be039cae780910de6106cbfc94f1010e11ac06885430a061414a4794f5039a1e9c5268273248604ec8df978f1462299497c81c31db91e9e0c684e908d6150c28294f50a06523c96d809109aa0ebc1aa86f308360db489f87f90ff61a8c8ce8819260a5e8c27c8635102210c426587a704e61d0c9219341027606d4bc782d5287a31b23d3c7a708aa2f0a043ca71179a26f44dc8087169d1e4e08892db01220ebcb7b84e9031a037c26a80bf06aa1bccbfc83692cf647bc3fc87fb0ffa049427e84f9103e46748d988392f1e1e4cbd1870d00aa18d424889c908d6150c2818811291e4be40e68f1b1dba0c241228ef093934a7c53840df817e0ebc3b580e709d2573c0c683550122106cbfc8a1713922f5c17880a70d7e0db462187ff04e61ea492180df027629b2488d6f9235627d23bac911075f280c3ba841b2ee22a4450383af17d92d660c791e296af0bc45ab4a03865e280a1d7d7c104e60eba5abd13d2bc51dd6bb8877496ab113cb1149db8dea0bc44ed4b539106578a3bac0910eea13545a9832f09d24b6cb7b86f5069e02fc178836d0ffa1ffc41c87a90e1e16f40538bab01c6037c62a843b08aa018c8f08c3a96a7029c04896f7017e2a4c3fd87ff23661ea40b880df024a29b6031978e9407280c3ba4a6189d206347a18f23256a1ba2501c0910d5e135451e4775aff2039c5c987751ea2285a3bad7712ff231a419780a701221dd4092817123661fec5494775aff2029cbc7806316aa4ab43ff87a91446037a20dc41b1406024417b97f901ce1bcc9898a171726065423b923d09d2065437996db25b605fc1a780bf2a6e310c1f9864513ba5bcc61983a1230601ecb44441b900613a4bfc8091031a5dc496d834f083632e43ba8832883709ec04880e706c231a488786b1024a106c5304a039406029c290832714d9280e401832701222d4c053827b2ff2039c374809105ee0c9c0c6977118d21ac45018f091e4236a41138b9a96a7029cb8e4b4badf20d548f64b49a76e0c7259bc43f29092cd628f8b7c96670bc4b0647778b621dda39fc73f01212cc607d8db2965b5f6c0484b1783b65c7a569c74132692ae6014985a8e871d0ca664a8f8df23bda546c0e92a992a2e8c28ad29513119cac04a87900a0242073c70501cd29ce32686490ca206442bb4a6fa6a619243269711032246d2533c48f2f75298e33d932a949f05446864a4b86aa5f8a523c71b1cdd1d76c14875c8353018c0d442bfa13a0afc9324a41a212504a51ed5e3111a491454949db86a244fa088c2f101230244073811113b613a45208c65147a46c2520c32f147a276c04880e70a42290450b80a723c629b46334a418122039c4ed8a3d022213a4b0c8b92947b276c04880e7022214ccc274a23817e5bda4eec64524824c0a4edd7f90221271605f8254934b19141aa89f5134a4df43fc84b909f2576a4e1c6452bd1256609189de8a9b0624904872b09c604fc84e89df055a048a215c64b03e2642a170c521015658fa0bac44d0c8a5b120b9c42509990446215876b13b6138c07395cf12b2121c0b9817506c21bdc1a989c30a2e0444294873b0a9a0c9c174968514c25b2409287f9100213f4aef922324a2467490e86cb0ee614ec8a98635087612cc170826f05162714c718a230c4a0d24a7a831f03e215dc2d6868d041a0c147bf49c590a628ba2a6c0e70a2e634c599411186a6039c2a6811105d25b2c4428a8c8223039c08849c388560d4c4ac817301ce2f74540832705d2270c90c495988561dac4ed84e302e6039c1b0818924122764ae7974d00ee049409b80252d0a2562215c9dd01ce10ac547817301ce2fac1748327138a31ca215c9db09c605cc0ba88a1017e10acc8080e71496232c51985170e820d7cbc88351147a29843288801244a487426586ff0a7610ec228930f14c649349c99606947b039c5258a6f151a298421f94f7100128ce3a0835f2f221224b40442b86c2228405f80e713b6138c0b98bdd150210ac1a896df0ff61ffc8d987a9014e037c0b88063024a0c140b04a03a866557a4eec9db02e6039c1b084e30312484490489d92b9e5d3403b8a0324dd25761f9895c93b702444ed8a1701ce05cc5ea832718b20ba451989dd18cd28ce04880e718b2276c50b817317aa0c9c0538459114202fc1a88c3f2dbd276e04880e718b248444ed8c668577135cb12417382e60aec51980e70dc2145c520832f147929068d08a3db1a62d92519c2bb0a2e039c04898d316a5276eab592ff18810aee073809118b21b84638832f234205ce4ed80e7012205cc19782bb18ce1b8463e42bb865e05d4073874106be4844bc881870dbe02fcc808a8c82e7276c28b80e706a20aec0b949df83124824c2642bb86be651c908835f02ea1d04bc886df030e02fc4ef813f09c6039c1b0927b06d61fec3ff88010f5248745118a33014a037c031816104c60aea519ca751519288eb808a3c93bf0244c808a1693b7039c63980e706be024462c86e118e210ac3a0927b06a20dac3fd8a75173e0d147ee81c316b11e4e3229777260510ae07389db13be)))) (q (q (ReplayFast.packedGroup 6 0x1b0cb1388af01f603bc4e64341adb65bdc05f804d183e308c40b8c07182255945b08820865f01349da8d1f18462ee461096e318190cae96d834f065601341978bbb1486226c5db432fa5b60d3c19592db065e0d3c026834114ba5db452c4341a5b60cbc1a7804d2ff20d046078c1d025a44a45c588a486830134291872f269622948ed8b610ea21844605432f809a307c612889b14bd0cae026832714b6308c5dc8c21269622945b091b718190c9e0c6933b13410a9e15382e186820ab60cb8f22854f1c14026818d2676553c53042598a461ac48f341ad96da082483b419f8dea0bc4387411f8d461abc84e8b9281cf50acba540b78de64aec92787b6812340e41458f72809b02dc026923b0121032e2c28768810f0d24312865e809b02dc026809105e20d5419582e0809b013405b406d83220334c2a8ff0809b0244178806d2f8202fc0438355019602441b0804d04b2064c0d684950ff24aba026c06d2ad60644ba681892412039c139835501960d1408f819f0dc21ceca7a802500e204ec8c1804c833f0cbcbe080bf0122021c0d6928516b5047e073834500da5f04a6480910de6021c5a5811f06ca249c7f3411f81221bcc5a580e7068a01b4be094c9017e06240438355019606b47f387f9124e4abc12f82a716b61cfc5a8406d8122032c04380e71456070c17888c1117e0d5413d811f25161b843fc87fd142e49448ce883909aa214c16e97a31c5e491c0a2869704e2190432185c300d9039e065819f06c209641a480e706c20c14048808705e22e9c3ba419f810e54bc04882f106aa067a0d6c81f233a1af49748c4b2ad62a0a0cfc6f306d249e43fc8a83233a55ac9818c4a819706b413d808701220d8408f82590dc20d2c0488087023e0d541788091010e0db43fc919d25d2039c0cf9569172627444ea80ca833f02441b0825906da1fe48ce92e9010e18940cf891f1236032c5a8419f86da1ff441c935d0ff2467498287310e661cb4bd1863524a21bcca78864310a6070c2598145263a0b748a086a30afa067c13887670fd2140c42a899d102226c208fc35505e20db43fc919d260a1cc439997a325d21ff441c92510de62d6c4f089e310a6070c321811e835b024404382f106aa0d841b681ad04b21dd4193834905591dd61aa82f106da1fe48ce93050e621cccbd187fd10724944379895312a22cbc321972710a6047e663811f263a45043f4857d10a90ab60738361060a0244178909e835b024404383550ff2467498284fd0ff646cca97929e816f06b43c980b6825701dcb2940b78256484415681ad02560cac0fb809106c20d7c3a0927b016e09a43ba40b7825606b41af874103ee02ac450927b016d1dd6178835108390ab609581ad0656024407382ad065602441788774855b07dc1b0826306c2635c1a682f1060a40ea095c1ad010e27b44f4832b01222d7417d82ad04e604ac0c497c52f824824ba6834f29921bd450480252fb23b6c03b87fd068e317441c93a918e904ae04381f706c22a14131832b014a021c0488b5d05f60dbc3fd91b302e21fe492889eb13ce1bd45048351028e0b743c18cc70236317451e851d02565b6496193a50fcd1e0e24384e32b6a3f2a156c091010e2d7417d89ed13d20cac073836117c206aca298c5d055a062490483050e550ab6043809106562d7417d8be10356514c62e84e3090e07dc073836104c628241828782854f138c09f815d230601dc932920929c6048c0bf82ad054e0aa4a9c8ef9112e08fa172c6af16ad09461538122809b0d1caa581b5009906b65968087035a0624ab59211189a2e8c128980318dd0946ab581912e9a48440c4808704a20d141b2921318e90946048808705e227a437a81892412039c1b08be126263174271807724de27620e2c6510f7a52620d6c09105e224c4193832304a20b941b0808706be47c43a0927b23c60244073826b133e1bd41a8836d207a3efc3fe81530552070c0e28927107235347b38b1d0359267e1b0830522290b96048808706a20db43fc87fd24a220e4172493181220bc412887758122021c1b787fd10721fe492880e706c209ac1a882e506be1d0493d89b885cb2d74aaa8c6e84a302443ba82f106a20db4043832f01220bc419187f924a21f5c1a8825106be47c46b6826f14920b7431a81c3257a2d6a128c6f50ffa20e43fc92510fae2e8c5428b5d141231d49ae82e505ba189439d8c39263a09bc35198ab0ece07ac2818251017e0314abc47758eea02441788931030e0d84a648a3b1262039c4cf49bba7264eca4cfc36106a2267a4dcd03d083a0c124cfd0a3328e0c12498c08701220d3c1af82f113d6279c5d186f50ffa20e43fc92510fae2d74504935d05ca0b746638c39263a09bc34b8b6f09da1a8c49887470c4a0d2439d98ab0ece07ac28082532b6a45a47f1493194121bd463a964f27522f8462e8345090e574a170c3670ff2467498284fd05c1051e0e281468f4f64fc8f14793950e212c922832b0eeb2a4c048449785e22c9a0a3c14705c9106e235899e875f0d4c9f9438b824a5e3a088d2f91a465e3a06fc35f0dbd021e40180868197029c1a9851d01221354379913f22820db435387f90ff646748d9881923ca5e8c27e84f922d255d4938409989aa1abc24b4087810e1dd4ba88505032a5d340bf80bf2db60ebc3b5841b2ff2) (q (ReplayFast.packedGroup 6 0x4054a12817d1c96036c505824331660f86a658fe68147026c051868504560e3e92589a08147026c86280a31bf2088c1c798b30d0e0b1c4e4438f94162a644a984551c9642fca1f8687124d028e8628d69013609744f18405041a42fc235867f0d0e62ccc9c8a0b152e2a9c54d80d71349026e66f89d5160623dc47d8a190fce22fc22d81f7217e120c1d88a9f14120f5c1f183e1216e43042bf85bf0b8e2c1451882130456089480a8df91f2a026c05181d703be3f9c84f94b9218e17e40f687d30f8a201c3c39635071e1ab48648715108d28c65818a9f0b8e2c14862873f080e19943b086d51bf2431caea94b9315a3e52504ca9f1606116c85f8d69141208ac1128df91f2a62cc06b81d51c96452c7f34a099ad22a7c66f90c50e7e1cec3b091650a52281c18f8a091bf2088c7ca98b303ba291c84f4a09a18a025c203994b0479281e1068211316637e4501c3d51fb127d6bce90c693db075c86049eba30a09aa4f4c9e9287a5bda4f4d0c51bf208f420390b72692528492549e78e2e073a4f1d0c5012e08f48a78fd893c3101c85b83d713b3101485f49d5855a09aa3bbd24b0eee42fa4e8c2431c95273603f80d70159272685f89bd880242da4dcc9291c9526c61d8847a934342fc6fc8777880a100c3bb499fa94a392a4cec427226525e626581cf1fcd25d656782ab15a1254e6b480c501ae036c6fc90bf044611ac34398b315352546b418adc926303145684927ae86430248fc5272af9246e10988ae91e718f442a48c18882114c61448bf88fe42fc45f8a7f0886311a45fc47f11e642fa457c24b2029220ea3198b290ff092c7254855961e18fc57b481787122baa3f4d4b91fcd1f9e5598a1901721ee60548df88f6b2b643578a8a8f272cd457947838c5e1d2c8624777a18a580c85b47758a3e5afa3a8c63d14411d2e3a58ab50c2e2c323a5c6110c2a410239fd617160d1af62208a768d7313a45ca469780563c7a32fc4a122b106b60fb8f731bce06b46e544b38e5e12cc3a84129a30a04a2259d8f911250b868fc9512825312cc1708129009a2cfc37b97c52ad61a5cbe04129825207dc05c84b3009a0b8432f8c090d72013452b80ab03ee06040bf834f0dee05e45ff80d1167e098c0e481c31b791ae60268bb5025a07dc05c80ab0f7205c45f987b5233a013452b86f7015601341ab86bf22521dcc5ff8c130c6a21640be8dfa8cbf197c259804d14ae14844bd897705c204a439d97cd07e21ae44f98c130c7a4ef235cc4b30252197c0268c15176a0bb40fb84e31dd22cfc0fb81ab060a098c7b1465f8cbe04a234bc34f017e2ffc0e1864525061dca259d1850965183e0a58f3089f718b42ff936e896704a427d91cb0c1e07dc1a684e7009a197c68f95170c5e1a5c05584b31be9197e0fb834d0cbd1a5e30a86171839197e0fb80b9210d183e292818d227113ee27d81288b9b0e245d745c387122fd227dc8032ff207dc026834d2f121ba40c68f20896751b4748908113bd125630b8e1285c304a402682e1064f461460c42e1a30a06340fb804d05c20c9c8e08c1f184a0d34309862f04ca414a170c18d009a308c99d82e08853121c52043ef80ae36721a5c15327650d0631e864518010cbe1f78b48854f427c1bc8f2283cb11941d291212eaa382a0e3d19d10fd059e220874a825346140b381291006013408b804d18322ed41ab81c718120794609863d2252229445491b30fb60a9c0bf80bf2e262cfa153c12d009a06240b880a714ad07960268bb5181204b41a48625218a1d8475686d1270e4f4c85b83890802101c5f990bf1bf211d488041c7809a1cec4bd8977090e27cc2948b2329225f346098137027a0e1c1f8912907f6229452b8521014e116cabb4167a30a04a4401804d022e013460a8c190de62ed4b46873b2f9a14a42718487009a0d2460c835702ce304c31e87632162431c32e8777085213320b3c04d176a305417683570e765f34294834912f625dc04386a30d96059ca22817f038e2fcc92c81370572490cafa831e838f05fc294944509c61bcc4bd89770762136c3868881233a1dcc3228bff248604dcb3841678e765f3429484e30de601344bd89770312295c0b38bf32c56029c0bc8bff1512119c1fc9393016a47840a98dea82f3191422180c52a61059e37984db0e1a2204441919d236628da094c129028f01345c44129a30a0a9c0268c17176a3064291872f06ae4d2c45288a72366476c91591a70ea204a40a386111825051e0268bb502fe148c1ab934b114a476c8d386bb18121ac435586b90e5e1d4445487db114e48ac3e691b312f625dc331860f028e295cab5974d018e2ffc0958eed00f62fca0a3c04d02fe02fc60a86f706ae25d44bc814705ce2cfc0e1971305ba190c14687b303ca079c42b80650b99051e05384ef009a25ec4bb8163241600ec092813702f2490c27d97a517fd04a60268c1718321bdc1ab897512f2062452b86ab0d724a7c30780a702ca059c0b88129051e0a6c0a381c705b90cae291925685c3013437a8bbd266a3042153c2e1054e013496d96f7069e02fc19596db065e0d2c1a08bb7177a643c5d8434b983a3094c878c0486830634b6d96f725b60d2c1a04365a8be55921a5c72f0a4602fc1a7804d26961bdc45291db16c21d448d3860d0d460d2c605953317f90d2e24385250c66) (ReplayFast.packedGroup 6 0x3f62042c08d20ae02040ac8df9218a27842998837218210ec04d86630cfe431c04281df134102162d285f50412066c2bd806314fa503c20387c10f96135c85b87910fee14bc01f92e10a7a173c42190c9258a1a941e0837f0f65020682b857f055a05646fc8d69004e415c8628081058e392c06b88b3080e42dc1ea90c1076a078c8a3915f213e07dc10682c10552273480a8ead21121e7c08d8084876b035c50542c79ad20b1c860858703b60ed22c3d0c5055a05646fc8407216e168402585870c8f07dc0de458781020b1c82b808d0a662cc486382ad218243142bd83b1100e215c3e8819320ae05646fc90c5041a17dc80a4081a0ae05646fc90c5011a14cc0408482858f415c0ac8df9218a02343438a0311050ab60ac8df920ae431404682ad010215fc44142ad82b237e486286471fb1016e02d986082b34314046905702b2041c07f90bf055a088c8a389bc855b3e5416381f703fa405404582ad0175056682b90c5011a14cc05c8211044640547ca8587287a056485f87a30e7e43040eb87e90eed1cfe39f90be8f471164505415982b2213a2c3c0b904463e54108901503ee14cc6b482c7005242fc1ef91d10f921e6c2c38e4b00a2092c863867f09060ec40354587817207dc1118f9523a21f2c3fb858704224054a1f8b31216e431c3d1824509063f9c1d8914b100e43023bbc7771c952686c94909e933f51c4a2148af915e431a0acccdf106e43040ef81d7213e3f9c02b81592841213e01c80ff226e40540fe8587106e430442783b107ae42dc1c781af218e1f2c3fb8806909f00e407f9137202a54e403e8e4b00ae24a241bc68707c6026a1efcf951ad2337cc5981d503ba1a1c7f3909f07be56d2403c665296d1e8e33186870cfe430486383bb296d0b1e7ca8d6919be100485b87a33166075440382c68f4710ec6b4802923a21f243e5879b0fee11643d185590b2643041de8b1700d23f9c02781cc8f4701146b49333073e0ec426f8069009e01440298e4b1fce452c8f08ece8f33116405646ad9f2a37e46b480270b320ec42e886ad01ba42fc08e83d50b0243022e8cf951ad207dc0fd8371202a431c30094a52a0e46447258663218262cc2c085a52e4250042e846ad9bf225e47ca8027015a1e843e28799157243043568e4b229653647f346ad8d06541c80a8f951bf25c8412581d50d5a431a323d0571f2a08246b48027076202342998405217e0f5486098b315721f243d189cd1c962cc48638665281d13fe2cd822529bd12fe106930687ff09141dad4c91fcd0e3e59894b9137105a620190be823b0234299811d21822ae43e487a3139a392c59894a5071e3c8a08ec68512f202342998cdf0b1e541c80a811d015a1e843e294a703aa07747f3909f23121c5c1e6411d81aa035c23f8e4b084e452c4fa409b821a120a040c663011a14cc20290bf0d0e19fc8638081082a11ec12f8407216e453c04d40818bea43042d2857b1ad2023466e8ce1080e42dc8a78f95316608248e8884f281e1f043e487cb0a260ffca4584d7076a20dc3fb883f1086191c2e786f30e5e12fc27f811d010205a24bcc08300fe267c80a49538afe42fa441c53309062762046c08d20ad1cfe200947b216d1ab6a678fe689f7166499942c9877a0ee486082c7216d023627d86ad011a03fc1648a9f0e7e1a0c441473f8d5a0234164825f156613ec08390bf218a185c2008b07216e1cec3b2804528d651ba164c4fb011a041c85f80ff01da1ab466f8b0308a611045718aef2602140c28583f70e7e08ac8c882c907d11cfe35690c50eca1cfa27dd05709f602343f3c1091e4513ee82b808d0afe37e4356808d217e101420190c5216e13ec12f8683153e451cc5944fb8d5a37e485f8405218a100c85b85990fce2c0c2208aef12a60dc427d49539ad2337c1128a9f1f2a62cc0ea880787b2574a3f3cdf9011a1f9c40388bf880a100c86288a3216d201e85f810d20ad1f9e6fc87e720ae35a43568ae3153e201c85f8687218262cc8a79742900f10141de90c50d0643023f3c6ad16062b8c66f8a9f0b9243042f784ef14891e0e20190b68d5b02347a89057011a1ab494693ed08e6149c07b8103217e1e0c72591211bf2101486282132b3e4054c1687778496431a356c08d0d5a23c43c146ad811a1ab46fc8103020e02c4115933b217e0e644de90c48d5b02343bb857f821e3c8a046c08d20ad0f864f08403218a60e485b42ad808a26f2051ca130712285a046c08d0fce0ab4131409b9f2a0824c96408d8136028c50c83e10afe1ab46fc943d0072392c05a80c5011a4cbc57746ad93c2431433d821329865e7a2bfc09b014628641f08a9f19be2b8cc9884551bf242fc34386852182278c2e5820d160a3e5427781d72ba50f8654f8d6900ca2b8c1f08df901ba15fc85f868521890f866b482231f2a62cc0ea83e08aff35a420280d7217e3c8c725867f140e0e3e0be90c7202a092485840a3813607dc3318cdf01460e3c1d884e5249211c4292857f0cf61a0c11582253072431c86083e51bf23e54a0781d712f115fe04d838f08e242fc05190c513d208442028df8871f028c04d99311bf215fc4f18685071d15fe051809b071e11acca196f6871f64c41c740a3813635a405192490f5a11c485f857f1bf2101406e90c514161a0c2dfc225316515fe6b482110446))) (q (ReplayFast.packedGroup 6 0x84405c85632712041c21a425d84ba09840c980b90eed1e0ea6580268eef08246fc4417a18e009c0b48f95218a1e0c3bb90c5010201345a084170d121e4408b821104be1e646fc479183ee082413181071bf1105e8638081009a452ca5f86871c96017c85f8437082e2cea3c1c0272996530cc5947778cca532c86042a79f2a009c15381dd03be4304a608d6882d3009ca67816920290d6ea67835a87a33d946a581e120a107d60fb81f4876b03f49fe4379a02242ec6f84373a3a2503458b42ff84464e8a033c02900ce4742164c3b10905076650d804d14b1009e0139056813700f4abf408d8e261c641e883b4804f026c0408fe71bf245bc04680270592076412d879683b3431417f8f95010201345a081d9041a40541218e4b01f627620ecc11703b2184c5a242ff81020134104802f14fa064c3e4825b0f362d0459f82ff1ad204344ec42ff81aa014c034845d12a50b264f580278102013404d8df90f0602348b78081009a026c6fc8fe7218a0b247ca802706e6289c12e82ff0eed0dce05380808593198c3828081009a082438f81932182097434385e5167e289c85f845f167102368b7809b1bf23f9c862808d0f2227ac3cf8fe71e460de416483728f3f02040268b41167e101c85b9147041a40541218e4b08ae03ec85f47978156064a3c8c08d22de0204026809b1bf23f9c8628f95041229f40c987c90f361e4406a825b16861e7c3cb83c180a60f023cfc081009a0ec4b2398468f2327ac046c081009a026c6fc808d0f07097c13081bd8156045a046d0c5013637e48b7879f1f2a02043d080270f2264a401e8fe7213e3a84c31808c804f198c6fc8fe7218a02046b48027037a43042bd878304ba064c8a380a52e86500a3c1c081009a289c05280dd032642fc106867f2f3d06f66fc8687037a42fc02587828f4301345a18a2f04ba5bf20dec081009a1a1c2ca90bf037a037412e8a268f3f020402682090326097c12e8799814e289a17fc2ff2a4d1e5e3f38d688f2319f42ca969b2f3d1ddea6f94e10b3e1c8a16dc1bb0372156c9df41d98ec21b543c7411d88f61a2204dc1d905b604747f390c70136084413342db85b63f9c80a80ed13a11d465a0804d1541180e609804d16050b6e4f581d983b204747f390c705b6026e076809a85b7084405c41d983b2088c021918f05b63f9a0ecd79f0cfa19fc8628fe7202a3e5486090bf03fa075c2008193048642dc12f943f1c95074e30181d92132074c7c7473f8e7e42d41de8d628e7f0edc1dc8d6683b3180c0ec81d71efd1c7e2d385810b9e5034a5146a58d4a338a356c1c90396004ca7946a58d4a075c0ed8d2a8d4b3e3c6b381d51fc11a8624398568c5b1314ada46039fc23d2c0ef8fd08beb1cdc9cf860282ab055426645d185521a822c3c0ef0d2514f62b297a887ff13ac1ff804b09d65d0401e83ff9b2a5c2464c43e1858634e21e0c02700d10ed603e84ef00b10e6e66d8cd7092232721c7c71f13cd0dfe1d8839a85b724ac72542c985b6427a115c67f133a56fc2d891c882b3083430398a4823b181c05ec211272d026e1278e4a811b0b6484440818102047482b84ff20ae020408e81591bf23e5404d90bf017a08ac04681fb202a529472580d9080642dc2cc8371218e447420b87e714290236115809b217e02f482b8081023a05646fc808d0236100c1d2845907c2115c85b8a0d07222ad40798371246d08ae04d90bf017a3e54040811d20ae05646fc802f12f2023466f81f704261e6480a87a10f8a100c85b947b07b643042c094a303ae3f9ca5c90c70496612472540bd8102047482b8159117e37e204dcf950102047482b81591bf20234299843b0d0a043404d847f079e08ac31780bd143628340fd9015294a541c2cb8813142e4e34422882728ba18d4c7a40bda0ae020408e81591bf202a4115811d011a14cc82b80810d0a026c1e7810d08fe10ec3068ab5017a18d4338894510e502f631790c7059210e4b9f85030a1602f431642c9a94a0ffc80a422b823a023429990570102084c80a838f02d3431c1ff887e82b308ac3f1411d8102415c08e822528c637e40b4808120ae04742cd82250d0a565431685fd036215fc0ac41b1a6922c648fc4159a0ae0204342811d0b3608941b8808d0a660dfcaca941102b2431c24284c523ee06c4164875114350b26040811d28c61ee20d8d057023a02042cd822506e2431c55a863d157505663a392d5234a17a40de9147076209ec38286d5008e42dc86480331d59047682b8081023a42fc0d88df9059243040ac86ad0f050b266b4811d217e06c46fc80dd20ae02044bc8f95077a100c16390b70b3217420acc6830b1e48e4a838fe7202a09140ac41b1823a415c040822b017203b472581b105920fa4022859901760dc404588ae8593392c85f8081011a1a0c90d90c7223a105c22b8af08363020482b811d217e35a404682c908ae2b9434198b3153104766b48f950052415c0408685055a37e41bf83b10d5a42dc2c6811d03ee07ec2e89383202a165c2c794a521924304c598e4b2e421e5c3e19757036209ec91691051d590dfe82b80810d0a0234299857f09050b1e01493e515710ab608381e3845602e20b4c169228e42da0acd145218d046e21f8aae810343140ac8df901022762042c0f71e4502060ac8df9218a02040428f952942) (q (ReplayFast.packedGroup 6 0x1256986847115b61cbc96d834f12e90666042819908d6492c24a8b010b7e2bac40b845521aa4d2467f92f91f4a439c6b781e1154d125626984948b7f11acc3384e71dc217940a991e089a70c8c8d04199892a147c2df8af708860fcc042930d2dee1fbc23880bf0a4a2bac0cc92fb16022b34410881709a61aec98442bf8a3e0afa2dfc085092a4c34238843b03325b2c4a84495810a2c5424a84b5831a619a24ad2db069e1bdc4fa44938152125221ec40720c50f8e0eb8d3e855b1a1c391419986025bdc35c892f0f85026616583e3254d021604c89d9010902660cc8085009a026452d88f1010a01340cc809914b6308c610804d032a3d44b6d93ed0f72300c0b68bf683330214299832302520d1c0cc4257a6762e4a0ccc085033214cc19181292f7a12d43e141998a660c8c0428129067e14cc19180850252013404c8a5f14ba1bcc0cc8a172496149412b81d902ce22bc529889908ca20e44a984db0b8a047c3844257a49610ec39786f308d611c4529941512a50666026848f25ba20da042c3230132095c0428a1d11e22c4428f8ac916260ab40cc97d315ce2bf415fc38909a61aec4188492855b2c441568b12810b461412b809906460afcba9818f26761bd40428acd160224ac92d8aea810b5d4c0c7933b0c2a10f429980850f6a16fa042c18f26760bc4ca780851ea22bea30ac18f23624824293854726761cec800959b281617fc3af443d95962b6c5748b1515fe0bdca9f42bf944228445078803143e4b74a9b4257867e095a156cf512db61e4c3dc425784ae2c4c04c8a1d15b20c8cba9818f2db62b9c579843d055a653c4df87b8855b0d1c5884257857e095c04c8323261a4b6cb7b87c3069e03d45c28a2084af0cfc04c834715b62c544e88a1e813346141918099055a200cbfc8c0d18422b64290930d2dee02fc30a82570f711856238846b17ee300c1c4895d10e25f3a156c8030132013458997f913ce013419182ad329e1ee2156c18d261a2bf42388ae702224f9a04cc099055a2b74053853306462b7430a8128855b200c15646b582922242156d7f9055916fe0948adb15161464418884e855b0ab42df4615adee06343e1943d1b5516fe04c8533064604a42df8ada855b02641a282ad01aa0d1408b80ab017206346d542ad81aa02e408b8adb01521ed430b8e171c26565c8c64099aff20134488809916022bac40b82ad08aa13541a4834715762b3405486b5200e4e0430a8af708362c3a156c04d15d62c0426a8b150d5e584c2ea8b528133200c1918911009a4c343f792db0a1e0d3c1568a0308d602645b88afa81332dc404c4a038de601344fa872f2f362bb24fac17915e92446401804d12222c54026930d2dee11c423280bf161e1f7457b491190060134191891130e22bfa488c3230de614644f48911013313a44f08099010a04941738b9493d311c498649e79622013461049e395ea013460249e1983a013458649d98a660c8c19f812893ab410cbb38dd693a31bcc02683232db62bd4178835323da4c0a4e6d1cf23f527260268acb0aaa2c52460c04d118226f6ab38af6918328e4452845b1181254655f8ac1159a0e8c96d872f12a126e65c98a8a934b1edc51342bf831a149415f49a189463e4c1e5917092f31494bdb495394a201345094951869e620208fc705023d2516274816292570bb456649298ab6505a48dc3412f71230e52d8a170d6a290a35ecadd2db618443ba872f15a2254435e88929183476c46088c290ab0134b6d994f159a2bdc42a861108820ba41a88efe91f301345878ac70e5e0134b6d818f15e2133c7768afb2c4e2b92461c04d115e555c56686bb1601230630891db144a22ca45fd2eb26c122ce40c91db2c3d22be308877490db21b433a47c3831a1f0a2dfc129157a2a2c17685be9107558cb00487f8e5e1bccab791de8b7f1cbcbc392690b7d215e06e8d86909f584c567483d9186294a41bcb8514b91f0e274978f057a058a2dfc51b2bc115fe67c8d0503fa33ea1efcb130c8a2bca156c04d15d62b9c574883d15c1021628d86af09aa49da040c02903c20ef4a6e8ab8804f415c0139185010a09aa013d057230a09946b48081217e0f7c86083bd20ae392c1568051004e07dc1128f9531662ae4a6d883687bf415c8c28265004e392c1099015299624a2040cd6920ae392c15691850102013401383df0afe09b42df8a2687bf35a482b80271c960ab48c283df218e15fc48d826c8aff15fc82b43dfa0ae4614040804d004e1f0c1368a27044a0f7a156c02701b6035c85f82ad1bf120de013980500d237e401494631f291e462c783708e7f1cfc3c847e9a22202e202bc05709de50823f3c6010432166cc5247e39c6207ec713426184c2114421f8bee8fb3110c22c8bfe886b10d447c47c38bf616a4c3e91448f73306c0268b0a8f1303a43c447a1985630dc21e8c468f3f2e4c57d4797982a01345824791a17235941dd90b28f07115c4604563807a06fa254c4e10d8e1c8221ac04d12ed105e1c183850fb10d6e2c78601034a17648dc94730aee48543a142a78e76411a130cbf3087a2ffa12ec4a923ed096e2cb8f7a82d3189cc9e4027804e096c0b48df320ad096e82b8027299e009c0b48f95218a0204863841706b60a9c3c190c10cca09745b18645169a09846fc82090326029c12d8a2c84c3) (ReplayFast.packedGroup 6 0xb3a501d43b047d27f6012917b2a6927d629a845d0b92597a4ecc12d25e12746a278f10939f02346ce49c98cca41a24e2d4c902fd26fe37e8b82937b18440d6497b8a2e62fa325c64f0c9662ba4bacbef26be2ff24b5c5e52c39255e35185292581254637b83572fa1253ec618c10923716f4c474785abda300a061d2cf13150306c80891b018603043c2806a928b115cc64493580da22f21fed2cf13cd05ae0b583fc9237116494a46b589c61ad2403c66312351c7e0eb871e8f43031c8be475d818e1d723c1c7830f411d1606381288af715ec403442b8e8a10aa497c18d128912a637c84a892571b84c4a4911810a4ca216ac0c705a90b4606382d085af031c16b42cf818e0b3a1a6c0c7069923e639b8a8e918b031cc0d48c1818e60a244fc0c723d5227604297029133031c8b143fb92d60fea449c46921d51c4e3898d929123031c7db485583125e0240bc1db28051efe14c8e888e9b1bf493f462b865227f22dfc357139d148e28989568963122449a441d818a30c21b5c04d0b7d0d1e1798ffc868b4a04b89433fa992061a063c347018d0b2e31a89c4857b1794954425188b2297a063c085018e094420e40c7857a0944063833f05650af612882bd06c20c8c16589e705cb0d54bc242cb84a20af40268909120e0c8cb738a1f06a639741b542bd84a20c8c1658345067e0bf456d89e70a2e1bcc1ab82bd05ca297215ec2cb04a20cfc4f386f315b6145c15e956b17f210644f142e5814a05dca2342cb84a20c8c1a2833f05fa263c4c58adb2dce1bdc1ab8a5d014a145cb808177907e21048ce91b302ee1dba128c2cb010a031c128862b059609440638085067e3062165c33f04a20b2c19191a1010a2b541ab934b14ea2292158c8fd009a25ea128c0c709620d14158804d157609443df8a2084a30134485890d06460af4be296e704a22bac1a78b131602135c17242b1867e0d1425880c7022e2b74158852314bd0ac619f8997132609ccba68189057a55acb73825124120ac45fd8c071846304401284450dea1abc09d874c89630c8c4e9851506460d1419f81170c2e5afc1ab84b08d9351347b944b1912612c444e46bd9baa08247af441d867e1072315c04d16110b2e35e8816856730940268b1485634824036807084db134496741adb18a5afa063d1c704da01340d680c7068a2ada136c33f04da215418086fb2e1e0b2c37d8301240213bc855815f02c21b240c48017001e01f2157c4d1297509b642a84ef06021bec85588712dce0d141af9225030e045c136930715a60ac415982af2f861c9c546862b103921c60d381a515a521560d69840903729ccbb44817810a2152063c817010a206c0268705018e21561a28ab2909f048c8df9242906f0bcc9ae85cb00ca22243e781e8857b460c15e982290371c14063881b323120c6b14884b248a5de240dd62910964914bbc88178e0a0cfc063984084a30624271813f24ca09444ef441d982e013458341ad867e06b44f380c7818e06b420e84d9009a0c8c1788a3d06a2481c351937515fe143c84e441d835a031c0268085160d031e0d6833f010a031c60b8adb1142297405f80a524cd06b68f1841d035a0cfc0428ad9160a062450e87bfae024494b80845910822064b10441d883a478a3a6c15b05ce4f1220ec41d064658a4425924515261d323ddd629108620e426c96308e9b0cfc0c4841d035a0c8c3a68a10883b478c0d681f7067e0214191818915aa22843a0835f05e250d41a8826308391e4e901836e818f1e9c063474dac52210440c85150c2e02a422c936b102d06b619f8085009a06b460a921114b6148e53a9874835b1e4c19f874106be5e440429211114209cc0268a57014a0214026897b0a460c8c30b81ad09fa3cf44a7843b088611541c38bff17e6034406784ed074a5cb41f344118c2e02ac2918537108220648ed936b262106b6291804d010a0c8c05586172c76592c3dd87bf09f2206c44f84110e9a0e1c35186af1df23022063d1e303ee2284b9880eb018e2b4c15781ac902f5a8cb1447c380563cfa123c24720111b8e37183c28f272314b1443c389be0f0a35ec04d308110f66f3843d20ed18562018de68b7f0bbc1788aa289a7070c7e3442584d6418a0cccf2d080e3cfa042c18d23c646140424099a6f233fc3914085833214cc1918129010a4c34b7b87c330ca026402a80f5298d066604281992f8e1094042819906462b6c68f86bd15ad11f6317874b1e7d10960cc97bd1ea20c8cb7b80f50f86109442a88f8884b272458642bf99d233cc2038c968333200c1918199057e287c5088a21329e076215fc199057e109458a8b0f0c224c343f784650a4a2bac58081110712437c83182290c5d109615f819908fa147c04284e706464c3496d96f70fde0d3c21285010a4a133437892e7114a476c45791a70eea2bec35d874b068a2b1a23ecb0d261a5bdc3f7846530ba1494b1e811122f10afe0cc82bf162a26f458742bf83320afc191847d15ae2b440c6845b27b222ba23ec08503320afc191930d0fde11f4292809911822b1c24ac4cf15f5026698687c30132619215fcb0d15ea4b6cb7b834f32210666042819914420afc25a8a14857f287c397930d08e2254c96d834f05550666042832303322b6c56e849508d616fc9258acf151611541c482bf21aa2af49bc8cff254d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd161a2912884c302dc1308125230a0134419935f112509860c891850a2e01340748a532fde254a074c4ef03125f04be2895913be05741838313001a03cc074972e816f032c3a39185009a0ff4130956b126a296cb52841914a20e9427684d92ad60d5c1398a2705e602dc52c84670d4e5104a9e941d265d1a9e2768079276616f495944198de61364ab59185009a0d5c45b88bb0e8e145c13691fd08a20e2435386b3271a4f34bf588410c86190440c87870812102c43080ab0c31098606583fd230a01340c88261026a296c52986f30e8e5a941ab864525261dca130c19104e6461428b804d0fd60984379813b1236294c20c8952923706245b5426184e6461428b804d0fd61bcc4498419032214cc5298189241201c4130815b16760b9c2e593c291274bfc5f747eb98065fbc5fb43fd81961d1c8c2804d146222f4b5298bb32b22962136c5172efe14d2065c3fd09c6121c8c2804d04da1cac06a8893018a301c0658b472b6a09443f540cb809a4614065826d18463094b14884310722fec9ae8b469127640439543fda30a01341368c250196308cb1488431072136460886af248e2d1a136c72b230a032c28b804d04da279c379880502ea20fc602919d06ae0ff495d877317f2307431a884910b10ff6402884b1722461402689f7168909b6136872b019661fc8c28517009a05d460183fd17ee138c2438b432b6a11643f5c1c31f96224c7f743fda30a135c1fe426d81961cac06a91850a2e01343f584ed04da279c379880502ea20fc602919d074a0d5c95d8773183a18d423388592eaa4a72136c91b230a01341368c0c8fd7032c39591850a2e01341579153108220643f589e717f2117c1ab97eb1eea2e623f5c7eb12374bf41a78187109302fcc8047eba30a013415783fc8e57032c8c2804d0fd61cac4cb883d80ee297a395c7eb230a032c0268935107a01de0c4920900ee1cacba6802504e60c123f5d1850196145c02689350fd6308c52f8c1102560624904974d180e1bd4b488bbd026a09cc5fd8071004a208e222813b144a056a3f5d185009a208c3f5956b107b296cc3f8a5c8fd7461402688330fd6279c52e81352d222eea3f5d185009a4a4c3f54833a30a246a411d185009a0abc411956b259e2972411d1850a2e013441189e717f25fa46024823809a46143f588ab252648745f8964529151fae3f5883d14b51faebe2878d869e4d2a095d56b14bd032e3c684ef230a013409580cb184a2ef419a940718221d3e28b874e819704ac3c688510cc6461428b804d0fd6208c419884906ae2eec4c4898d0dee5c040538459107e21040bb919d10320cc43b7877309f21ccc398936b0c86032c2054849809a46142778849124217944da4921809a248419a85170dee0d5cb8080a702ed24865d784d7259d21261c092cf09ae275c4b34833a30a0134c7d8c0e90474614026910d107e21048ce91b304da2eec09683570dee24843b747eb82560aee8c28517009a63ec0ba8c04854b05d45fe412b8f1a21448c28517009a24d415d8c2514be2ef40c497c12f8a55ac0958335168e271405f834f180e304417581c3025a366435d84f92796208ca4e883317f61fac03d82a5297a06acb2642bb809a461449a878d10a213bc28b8849134e55ac5218a5d142e0cd439786f706ae4b9c45288ab23b64874b5f93110c1a045c21582bb14a217944d749a7a30a0134268956b14864e6452e4849809a461449a878d10a221240c48a5d14a625f639789a6909321248c2804d03020d3c48d812b14ba294c3978a2882575d34904817f030225f403b872b025654e4012814f01e6048c18383132e5d246e02692ff17f921268c2804d10924bfc602484989a24614026939925fe2ec23c6ca3710a21e348c2804d04e6265c48d8a3f17f62124a308a3c947f13bc2f293b300f201d401280cf07f24cba51ed185009a2fec51dc04d13ee2d1a4dec997017e0344067802502765ad4be1491ba30a01344d48c0691a30194072478d8602031c277878d090e04fc46886db301e5edc51689bf07861bc437c82d70702451c2818505268246e419781f1069e182c31a99050ee51e3613991850a2e0134c7d8c0f06ae443494986f702ea1dcc420884b0ede301431a8819172213e448d88591eea1e3248dc98f017e0344067802502765f0c03180792c722fe20bac0c502e92146428891b230a01344de8c1f184a63dc5de49bd9236461402689bd31f630724dec97b1237461402688510a2e246c52e8a5f1486296419a89bc9237461402681892ad6271432e891b183e2d1c40394ee923719740c49185009a0d047a04851946e461448a8517009a214426898ce90a328dc026918514622454063851722a620fc4258845233a2e44413894f1476307c6128463147e4b4442886a30e92246c9534a3ba59e44a44f04a37809a46145188915142e29741368a5e94630c04277806d0fe128be312992f04be4f5241dc5bd107528b609f83010db6603c8a782d6944b0b9c9e185cb168d27f6b5496ae9303296c5fb8c23180653e422f80c52ec125f68c1813700f6404c0c48077241227f209ac07b23060624904813b026a27f22e0c04d2d222ec21fac04d100a210c41c8841103226044be84d91c5e491c2be85c10d4e1244053910b2a1e0fd43b449fd938a27f2504d6152c8e2fd2503c1a70342) (ReplayFast.packedGroup 6 0x27cc52d92ff14a6119c51381bf2b6a0c1459981c31e9236fc7ea81ab080a045c3128fd681431dac8c2804d0e5622e4ab592ff12d101ae02b803509da01ac050873b2f9a049e1f885290a2e5c0422c80a710822064205840f070e18342538765024a0c8c48740a180d6015c01a876b230a0134065898b12fe639415d883f2af64674378917680d7015c2438035230a145c299804d00d61cec29497cd2c56028405b8a5914b6115c31e84d90de60ff41a781872e3643b4211847e816f14a4b158487031201ecaa483fa814314a42438b23026e0fecc818a5880d71dac8c2804d0e56262c45c897f2ad6521c4b44057806a13b43b59185009a015c03580a1016e5c0422c8843109620e45c8812f024e2cf460684d9252a20ec717412fae0220fc8ce9185009a253a05bc035014201ac02b91850a2e0134268910d1082210c40c883908b2029c05b8127025e1bdc1ab92b109fa13e49ce840b025a12445dc9247165504be01a805700d6028422c80b7024e44344258b910e7613b43b580c729ea573c074c0c71512116494a80e900c61b344dd412788ce13b42f28e212766054c79a40b780ae443442091b300d6461405b92d3014e1d1c06a8517009a09acc5f87b916820fd405cd8091bcd02de02b910d107e46742689185009a02e405b8bb7025a4e7427e92348173015c0538459221a210440c883f233a028403580d5230a145c299804d0daa62fc4c180b90dee0d5c3b7877326d6030e31a860d174902e68c280bf0d66170205bc97b00ad028602b91850a2e0134152806b00ae00d48c28517009a1344886883f1082210c8ce8819107205d422c80a7016e02e46018357260a5fac27e840b273a124405040b9a30a013415e9877176102de8c2804d0a2e02da035c76b230a0134065896f221a20fc8ce806a816f62fc60040a1a48e2cea035c4d10ed6461402680cb13161cbc4168949018e1e34a164057806a1dac8c2804d00ae069c2b4800f004206942b788b912de0624ab5918324ba25a43308143058a1914063830131562614c12898a806b145c0c2826d006a121c27184590a76210440c806b0e76122429497cd07e20fdc1fc80a7016e102c36e86cb070e129c0928137027a243c19194f50aee0094a2083ab0b6e05fc35a806080d71dac0c28035009a461403584d7018501ae28b804d230a116429d8843107221044b180cb014e02dc37086a30da62ebcc428bf6806b06148c285170a5a01341579153107e21044258819172212043a380b90cc611641348187069e01ac05380a112e225b437b92b1279a05dc27e84f709f21ccc398936b0c864e742058585006a1e1c2ab88610f5e1864bd88331076604bc0a288348143029c28b9153108220641c4910b09f24f22035c269030e0d3c0269185030a116405c866309021d1c28b82af22a6212c5c88841103246cc41f925117e225844b2896712c6029c37b92b1279a13f427c87330e624dac32180a1273a102c2c2812d024e1e1c2ab87b3175e21843f28795317618641388bf703ee5ec41a385c100a201aa134c849030902e60c284810a2e461402682af22a620fc8ce80d50ed614ccb76848301720d244a795c521aa62fc2e140b981aa013408b8269017202946ee46b38e760d24a7a86d5060209cc46694408d4f159c2b6865927b912068c2804d055e1dac061c0c3019509b60c2851702ea12040c280d5230a01344fe82bb0e7614a427184290a6611ecbe683f104da145c29d88431072210440c819117de25a426b89f3014e06f42058c031b421a8c37986b515561c222e0c517009a5f7408b4481a30a01340c285c112d212022e0c51702e912068c2804d0a2e0614152826d01aa27f415d853b1082206441f919d03221dac5f78975025a029c1c48bb1221662ec27c898106ae4c12136c533030a03542409185009a27f43b5865d068243b20c2c76b230a145c026818504da55ac49a88b914a2032c02b84d713e61b8452d8a4308a214dc2a2c841108620e42a286a3037b14a402680b7010e06f2136d1850a2e0134136896912c622e4222948d2f8220fc05f877c84db09b40c881850ed6461428b804d00ae27cc03b8a5b14a25fa4529426d8ed64614026872b12d2258c45c898b088a0e8cbe297c10e5e0d3c05f92ee830b461402681852ad609b20c2c76b230a145c0268feb030a25a44b188b912fe5234be08807306220fa0c2c5c1030a14a42439185009a3fac29986a729222c8c024813707f609b2353c73b09c6121c0c880771d52294452c848114b65734ad6426d94a209b452c4185a30a01347f5876b0a2e1cac4b48963117225fc4c5948d0312061441f45c18ed64614026805712d225bc45c897f3066539a074c467074a640405f98f3086502de27191d72dd204941c3931880af02dc02b85c12ad603a22e0d185009a285c52188c323b103a60748261a30a0c14c1140e9a30a01340748a5b142e290c4fe89d881d3461428b804d2f825f1405f834f10661fac2e097ed2d222eba02bc0b70196461428b804d09de03a4ab58935142e290c268812d04c21bdc1ab83fd14b2119c2f28a3f1c424ecc246814f00ae289c0e18e8287fb115c31e93cc84c304b4ab5918526be254a074c0e9009a461497f8a5281d309840c880b7230a0134be097c501d201ec05f834f25fe2cec1fe841988ea4d0a1fecc010682)) (q (ReplayFast.packedGroup 6 0x2ea4506877d156605d455d8127114105d6226835502ea13cc2789881097229ea3bed041031a00041d884490746497c55d83550ef9049e5068127156641040c6800125b60ec422483a3069e497c55d877d8e5e6202093c301024e1cac0638a0d0a2205d455d86fb2e311cce506844d0e664ae23aac75515661df40c586e105fa145408b98d303251df60c5875515662834b80884b248a2aa408b82f725711d56026874f8316045a0cbc197022d1d16bfc872a8e671fe4400881f243a52ba395d185022e01345584709aeb21c247d882011ebd1c260fc8207204d1b6629495dc8d9b25dc361c03511cd1ad64bf804d11fd1ace4a4804d11c1199e48b804d11a918660d293b68baf35d40ea8ff28ba755cc83c421b84364e5a2e1c73b085117062d4906520de199c83845a98b5219ac33490748b5327248334585835235ba2b4c0350251155e6838dbb03c2383a2a2c2f505ee2a8a29dc20b20ed00ae0158f148a5b0a647a145178d5e1aec56444fd8e5e2cda27bc2032011130e7698f3f041236aa12cc33504b1129eaa894c3314d12065528b15057a2c32211c4691f51107e37e98ee883314a4ab04411959a00d45f0440ba592509a1fec4e322be50e4abf86c287f7287401a8a8087f3184422d83570c7a1bdcaad43f786ae05e21fac0bf057907767ed8d3f03ba3d4a1e1c4012b210ecec788728871b33d4674849119490d165638a0f159a2b24c758abe863b13ac4df42e38dfa13acb6142c585e6070c894835729d65f9445342bd86ae18f41a2412d8dea0bcc09642bb86461d12157c5d322510a9617997e084eb130c0b142718c3e44448dc96d484db070c41b4269add62a6a128c2c12cfd079e5058aa7154262fc54f41bd8396532cada85590dfa5bec39041b59ab65d247b94185a49a4c8a0bbcb0f0c222c520b8c55d04f1059634f95a8828b072c0e48565027b005413c412f866a04a2096c1c305c5049e09f84e30db60b5c09382d0825750b4baf4127856a6002074c69f05a1037e4a288ae81973b1c1408ec881870054c2840c18c8a4f32035c0ff02b500d606580c1018603a48c288a1017e037c026803500d6640409340cb809a461401a806b0186037c07480c12ad6308c0658bbd09b220141288544824f55ac0958a5b148628cc09340c1825a030409680e901be030c0358035230a013461180cb177a301c26c8805089a1512096c19101d2037c061806b006a4614026812d1466484452e8a5b2f26290a096c993107903a606f80c30dc2032c0748651327103a607480df0dc204ba074d18501be1b840659211114202fc0638d6d009a04fc0358a5b14ba294c26c8805107e210c40f883912ba29445139247087e10449fc86a3022e18d41e1986103e2519491240df818604b406f80e90e6a635c1af9211327236041a481c5063503a606f806b006a46140268c231822175c5de40df825a030c06f812d028a461401a804d1352301c0618993132e01ac09e880510962e4451d8bfb09da03a20a2c04d230a00d403580c3025a04f428b814501bf21c406f4145932e264c52f812b04e606249048135180e246c03886f510462fea09ecc23130a037a097c0c1019504b606580c1230a032c908806b009a296c50b8a5d09b2201435788431072491c51340cb806a461402689930195030e05088a1017e64040614127af262972061c0a100d648448c2804d14b62014421883909b226940ec40a1a30a00d40268c1f00d6308c28b9035168d01ae01a9185009a01ac05091c7132e264c065893313e62ef4c3b8c10814301ac06a84ef230a013405080c3230e1bec45092250d4202fc31a83a1085e01746b68323024e1d3c60e4127809a118cc72883f103e107c44d8c0481870284243806b09de00d48c2804d13262144294873b024e1432050c06b0142030642488a0816f1bec91290ab018e09cc18091f11ada5c6413a80b728820f1409d81b50db20b5a05bc30109de44ccc3085a900aa6352050c06b09de00d48c28517009a26444ca8c11183e134423185371082210c42591b30f9a2e440508bbd025a4b649768387014e0e244d49295273a0e340b88bfb180e018c0b28293053e0e941f580c10b7a070c0f340a180d6461401a804d183e118c28b84d10a6e2114413884b1722210405b806b230a00d40268c1f1326214436a830104e6118c27789a9180e0e944de80a1252a16f4031912d2f6a0faa05bc035230a01344c988510daa09cc0358c1f08c6145c2688537108a209c4258b91107e207c5fd98ff180e02dc4de80a0816f01345fd8c1f0b922d1a050c46301aa14ccc4780c30ce501ae01a9185009a02840359491164612248c38049026e264c48d8a5e814300d48c2804d00d6461c4cb899314be04ac60897c103125b9c60389c5177a2d1c09681c3016e2fec02b8c1f0896028205bc0bf0eaa301a050cc1f0cba201c7f680fb1f9101ae8e38035230a01344c9872a80af01ec20c9182806b1dac8c28517009a00d4276805700d6028405b873b0a525f341f8970108b2029c41f8841037a46cc40c86d30d96102c1c384a7024a243c938832309fa04bcabd94490ea504be8ce95f50f0a29a418e40b78142035403580350ed6032c00e800f016a116405382bb08ce382a050c06b00ae121c01a84ed230a0134050873b09121b8429488132c5602dc21488b91486) (q (ReplayFast.packedGroup 6 0x51c0c89185049257449d74249828e261c4b989672c82260a036d1cd2c25008e0118571028e157c0c586e50702438c8c2978c8047064400c846b27ba105c1c0855f2bd64ebca1e86770a7100668c2824906b201340c5890900da013400c829504920bf426c93dd087646b429b401980320644328818b028e18d4036804d04920bf42b8855f0dca0e0414a890d21c647fc1aa83c28033092403684d9009a006431a8023120208f64cf82d28047013411e4019809a062c48489ff032203340a3818b04920bf4036855f0ada18a402685710dca0044011801f00321c441c086af21c643f44ff80bf27ba10ec30884072f662322036c249028e062c4e38a0109a201b44f89443107e21148ce882714720b4c50283838c6a64e2036c249028e271c268818b140206441c2806d11961164b12883f109646745c8838313fe204405f89a3271e24b21c1c147032218d43288a050e5e62e21aec147120a01344c342fd8316144428a89ca852b062c0a380110046007c00c8909120a1abc3884249a30a0ac211ec18b121108ee80490790492416a0c5d18503162664158418b83160044011801f003200d44868711028e00d448288eb221a212c92282f1224d062e1ae818b0476008c00c8011003e1c4447e910d1096491447581472ede241211dc1910a7e051c14a889d0d46062c0088023003e006448089050e22582c477418b86ba01344b9818b032208ec11e82958a4e4a8211dc983028e261c1c085670abe179cae38966831701340c88381070a0e0cb4a884d0cae07749d68966828f461414a818b03220e0417e82b1028e1d1c225823b009a24044d6845720c641b41c4846911dd112e0a382fd05620d641c2818b07060644a338747052a0e040268901135a115c9c68845104e112c37d91f70c6a4dc4338860d0a7211a446b85c911dd112e14a86a7052a062c07d8ff0828f051c11dc2fd04750d6601a88ea85fb062cb6d8190852b062c036d50b00d90a4ebb9800083bb22d402688bc832f081c7b9418ba30a15c42ba855f032e0774149804d116a24241748329031626cc15896e52d96240440d890c831707741498197009a24241948191031615b42af808530ce2404314861104d6414a149c1dd032e062c32b81910ada157c45e88eb131e0cd411d808530ce260c3149384847708f447541dd832e062c32b838103ba22f4475894b301e08ec11ec035056108ee4c78191070215b42af9867130618a4053845b0c2238146ff84652f1907760cb8147831606442b6855f009a24240a39867120218a45bd4147828e0ac20cbc18b23820ac43a390ab006a23ac48689ad06a6065a0c5d0ab031a062c158803511d624341a98147135a065e886884b248a2c7c46b41478022007c00c8023006a42ac486835307025024b6584d1028e603c388419389de05820bacdd9047600020a3c955006a238a04ec23d013a00020a0c4d9235a58a2093c4752d75046eba38ed2816f0a4c1b64001828e00041a797c5016d045e0e181dc8003461408d8ab300023d4405b4001956a046c559904100022adc3a286af016e582c093400182ea2abc08d8ab320821d1c0428117016e00042398477155a2ad4317874b032e2aec37d90c506522aa491281410c6a064a0cbd04102ce18ec0c9400182362acc0ba8aaf208202dc0ca8d1f000218cc55a863f032721e4395417582362accb6d80b6824f0654000411b82ea046c0cb8abb02ea064c55b812705fa0a54a0480b709ae2dfc5564197822e05d40c98ab70e82065c55788d3052b115c55a41978e82049c17e88df11b611142258aad156a13ac2f2935116ea4d54326864912be0b9c90a872b052a481a093c457156a049cb88811a824f1d1c0934193832e064c093c127016d065e97e819682eb05d40cbcabb0327484405b4175816e237c46d876b02ea049cb739519156d05d608b8aa90ed602dc093862b0325049e0c49390816f28340ba8ab3089a2ab422f80b715760d5c0938aa9230a11f408b4127816e2aec1ab81751566113455684d7032e2adc50688df11b65024c60835905f902de506817515661134556845f032e2adc46d81272386045c1a8847d155202dc450447d85d259ca093c197156e217c093444da30a065c55b84eb024e0e9422688df11b613342468a3f2d3911360cb8ab70df62aec1ab86f102ea2acc50688df11ba236446d844d155a135c22f96cf247e630441f884105fa2ad48ce88190ee61dbc320864309e613e439889f30e5647f41c484090b061da2226c197156e1bec55d83570dfa1be4378812711be236c226883f233a4d2c3b9912905fa18d455a92bf0bca119c344444d82ea2accb808a0c86b362ec55a419782ea2acc0cb87550e56443442592452ede1d3a0cbc19723c62aea0cbc17515660d5c525811706b23c920bac175141a113455b819700021d14820851b0d5e11541c49359077d11360ba8197024e139c8208747225611f20bad04102ea2aec8e38ab70e8a135435789da82eb2834093817520821d1c8fd88a9104e0634c338001156a11843a5990882eb410455b874506aa0bc4bf0412782ea2aecbb88ab3155e28340628127156e2e24178873282eb2abc50680c50c8a05d4559844d2dea20fc0939715156d05d6820872f02ea06340004175941a1914062876d0de62adc093cb89141a1df455980c50e66) (ReplayFast.packedGroup 6 0x129451a87b8894b0634397874a854b180c8c283410ed22b5c3b684a50f724b6c1a782a50ea1129656b80a701aa6194b7b8d8d04d6379a138c52509ba021459186d32922627c3bb84230ec2012439c889704e21292205c40b00011dde042946b0dba547224acafb009a302a1a0c341230a12540ec476f865a220a24ac603230a5f1c4f086b5092a2b5c4cd876d825e077224ad7c713c206540268b0f0716077499d849487171ad44cd4341a30a07641c58603032a461430187b90a4e44ec3b68c1f17ea5b6c3798c0106820d5c92087728edb01345878ae50de65b6c4ee8af08717461430189e103b21ee41c58769983e0134587438b832a1da474b92db2dee0d3c07a838b24c11da699d879e8eab00d4301d1850c0502de4259375248a02da3a7c6f7009a4c0cab58af08e9701341aa88ff2ec65e5409d817f0dda2bc43a2c44302f212e4c40473d80aa5bda399c04d0f3a2a82393c65f0e4d1cae65d8cbf03f232c238ccd691a8a07fc6834713a0de080480145f1945600d45054011802217c220cc0110831102e008840a8c33004430c4271802209c2388c01112b11bb60089440830b00440c246e5802228fa09ac011026904ae008812a80ef004403b464b8022192a363c011109d0d6e008835a8d8700443f445f5802217d212ec01104b91b06008873c865f004419746bd8022277a2a6c0110a991ace008878a82d300440b446a780223ffa32fc0112371195e00898688c930044a91464380221c4a320c01113c918ae00893408c53004495f462580223642307c0110d8112de00884b68bcf004483f45ab80225d3a2c1c011272515de008954a878b00441e2457580224b222b9c011242901c600880708ae300448da455f8022219a2a9c011249914de00887f08a37004489844a98022444220fc0110aed0096008802487675c1cb5581fd0d790cce5728b0316162c3c57885112fd1006600c8b04864b34d458585c915cd096e83790510416377a00cc27b0031079e199832515b5064e8a1809c829b0ec42f540e784b6039c270819281cf0ecc0a69185069a08bc06380e6832700441d9859704b6031c00b86c7032617ec20f8576832705348c2834d045e61b42a9918504b60ecc3638597029a0d3411780c72b3e18a42ff84a92e1a143c0c98487018e0c8c2b48161010a08bcba58229018e5264006808d0a36079a0c9c0850a6e1ca40c991a32a825efc08594950f06524a29bd23102c112a61d9825b090e1274ad540cb8952270406544a99cc2398c13f8e58876705348c2834d045e3a8a12dc14d230a0d3411780c71d465d2c2cb96d0829b46141a6822f018e12a412d84ef029a1ba47988299860e060212dc4a90a6e46141a6822f018e0a642af825b0765157e06386e927823cc214cd185069a08bc11484a9018e14dc39486e9053112a6008857109c214dc06380170e4612a412d87290abe46e22b8d185069a08bc063958d2b3215b68828f3085d70ba41758a968acf5a9cb768a568ac33dcc824827f207114deac680c7220a46141a6822f0a6d157e06388c50cbe5b0229bc0c71e6250a4b6087190942256a14ccf7320920a6483d452d9e3214b47694295ae6a0a547b0829b05324414736451b83962e32278ccc31276326a244ce0f1f5607ec812447d83020c1c091445f802236549a0444d903a5cd43ac82950f7e0a6c736444b88963e546dd820b1f61112e22587772189112e10382051c2510d61478f16884702148e24413a01a42b41018dec852b37947b841a783f63e220a1c6250001005e8c280170d86050a00bc1a7034a2b4c00b8295009a5b2c48543858a2a136443f4017802e10d2010cefb1da607ec6d5401790e2104c2258295009a050c010800f003a005c485838505d20d4c1b38801243a4434211871088970a540268143120601340d281a708962b4c485444b85ee06940d3873b31560c84191834f2ced108e14a81a1034e1b4c591860f0845104e8c286b308260ca402681a5034e23fc569994f1215104e2098435809a241a211c1a1034e105e7698f11051a3d0a209c871009a06940d388ff052a242cc5583230aa90fde43796b0878701344814385834a0684007801d06460c9451780008703076c69342b18d0a02720a1c359230a1acc0c6933b010a0684010800f034e050c158809e86bb540c98d4359a30a10d217ec1a50342104c9ef8000846f08dc7aa8000856315cc2b086ed23821baa14ad1850d650776563804d230a2eda0c8c6f707ed062e2ac9436828f00d45634129802206949d040b591e2008e01191851769008e0268ac4803f00443b0825b0a4e139c2d54019866204a2008c0190912461400880b5131d00468c280110562008c01a801f305d004617e8010816b01344844011a30a008c0a3856d0ace157c31480110316179c05a8967131e2c844c140b5809a157c008818b0ada18a448089090c2202d20c5c019028e108c0c840b58046051c2b3855f0bce51d48794011a30a008c00c81472a1a0ac4008804d1212007e47a8140802346140ee8011003e02d42af856d0c52263c4c1932111d5008e8c2835c80330d64011804d0ae2051c2af818b0dca159c14a89050032179ca3a90f680330d640a3801903221194c1540238046062c8c2898e8047461401181472a2a261a1acc01905fb0644124c46b2619008e2af80230032)))) (q (q (ReplayFast.packedGroup 6 0x240c13fc90504fe37a4201908a920b42942018dec9207031c38d8901a30a0c1246bc8d7004523fe114907291ab053c694485790ae039c3408fef01ce19dc340821d21da0914810485781ce08a4306954520c91da650b8459088630f227ed74b0045120656e8adb15aa13f4568429981b233f206dc0db0ed106b642b8e4082af0d7401140e791fe1204073822f0452008c14c815302ae06b446f80c70eb2165c8e39156835b183401180c7064615a446f87590b2e455c183818711aa02fc0d648ff890223f6117822911eb024401148ef80461d641ae48eb9f563ad415190f691c74f9488148e19ebe3a1c151902a91bf3dcc74982a320f5237606383048903039c0a582291e1506b60088085064612045538a9f0a2a06b22a2c22f0a89234e01180c711a65c5a46dcf7320f60a3481c48d791ae3ddc146900b048a3f3a46ccfb311af424c14690fe91ab06f40da48d399660a3467a40e780460d2407348cd84fe429a048c0911d25232e1ae84178296105a2a2c41700450d761ae8f7d0a8a4252445d0d11f2e0a8c757483180461f968578ed28d7b3e9487782a31d6515161518e9a8a6b14d452b845b0c0514d622c845714b107f60fe8f5b041237420fec1fd040636da210c04d0a89037e0268ae68047031c04280df00451046426850b11a5037e01a918501bd0fde01a8abc81bf037c0638abc81bf0134063808506461f94565883103ba0fdc06f841087ef031c02687e507ee2b2456584211062077429a8abf0df655ec560804d2ace48445074535818e20c40ee83f7009a2b243f28acb09ae14d4566835f0df61dfc31a823c8a6b031c41881dd009a1f9456585150d7a14d2418c3f7018e013456487e51596145404291c708221cbc4188abf09ae1144c3c4831818e0fdc0268ac90842138400b85e510622b043a98a89074a0e441c5483187ee031c0268ac90fca2b2c04291c712fa10423f2c3f7018e01345648017096210821fbc3f7018e01344188aca87ef031c042832307ee0b9420843f7818e0bc4026832307ee53a456143f7818e0d7c17884d9009a0c8c51981dd07ee5f145074421806a031c042888b09a210848c28349157a2b2c8e3894d0821108601a888b08421f9426880c7010a2af456591c3259e1042210c51109a2031c042832306c20d348c384210821222e01a80c715851f960638343157917d6257966d10d10cf60d292bd0bea4e7c30385530ef50cee19e804d06751da672080d71bb91d3e0c481628e671f946b6470da21a1af6c86883e8d6b13bc35e445f8cea51c429740a195160284604438b8cbe1a821c2c04d006a305a091c2c10552048a1b4cde91b1e0a3c70b43339d2640e4147907a854b594426741f78c6a09520a3c48d02e65cf2008d185002104de73e8e7103ae3a7a008c01115ae02840fb4011854a076402686b5026e004403b8afa802301341528341026e1da40ec8355002214cc35a956b026a0cca09bc769054a07641aa838b00230a941a08147009a1da40088b0b009a0e1458682f709b21bcc4459665235e1c341b48afb0e76255a008c2a50682051c026876900225b2c5864011854a0d0422f804d0e66481c57d8b232922012415281d90d6a04dc0c4801102fd1cce3b482a503b20d04191873b009a1d3c3998afa8e9f443441f919d0e9d1cce2948ba088bf0ba40a342a583ee397439941f78c065fe4152419383ee064a000c45f000123260fb94568db31b6400044198832000230cc61900010b860fb82e09187280c00048bdab060002095c12b00011e460fb8790917707dc92942db83ee0b6a45bc1f731350a9e0fb82a68d5b07dc35648b583ee486a0d8c1f70361226e0fb892a912707dc98a442b88560002197c32f0001021e043800091233604000416982d20002441c1f716d921fec93800090f364ec000486f83ee4602433c1f7210121860fb8e9090bf07dca36485183ee5042427c1f7206d21260fb8f36907b07dc82340b383ee02ca315c62b000120ee0fb96e0906b07dcc03483383ee60323c7c1f70f1d20b60fb98d6904707dc8c847a183ee1e8240dc1f7231d0dc60fb8370902b07dca6f481383ee47e2406c1f711211e963d28000900b205400047f183ee46923f5c1f728b51fa68b280008fcb07dcb9847cd83ee4e223dfc911000107060fb81c08f3f07dcadd479583ee4e0a3c6c1f72b7115de2bb80008f1707dcaa3478783ee20323c2c1f729c11e0e0fb93068efb07dca2a477783ee549a3b6c1f728951d2e0fb93da8e734f84000463183ee4582317c1f7233516e60fb85b8895312a4000461f8c3e0002313c1f7220d08be1178000846308c40004225844a0002114c229000108861108000846708cc000422d845a00021a4c3490001085e10b80008447088c0004227844e000210fc21f0001087610e8000843308640004215842a0002106c20d0001084e10980008423084400041f183e20002107c20f000106ee0fb81ba837307dc0dc426383ee098a132c1f704c9099e0fb82668c3b1874000425f84be0002311c1f70c5d133e0fb8630817707dc05d423f847e000211cc239000112963138000892b188c00041b7836e000211ac23500010d360fb834c815f02bc00040b1816200020f7c1ef00010a968c28603054a200c4f042a5a30a125430183410ed20a9425284cf03b9129696d834f0ea2) (q (ReplayFast.packedGroup 6 0x38140ff901c8fc71f8c46248d58b36011c32341f9b0263bd46d181f928c63b32468c8d11ba2082c81148d1840207fc70648c59b0a360c0fc8d8890fb0214293951085630ac411a44cf8c02166c26747a78402384a326c1f7157905c60dc81bb001a05c2312c88300165bba29dd0570a76379a2e6cd1903f2345205ad185016912d63438681047d10763b885e508ce13ac8f0803f10fa597205ac0b507ef07dc1fb8bb4816b10740fb80b5096a2ec205ac41d112a02d406281f7157a2ebc4ae882110325f3c2e697f9176510760fb8625176a200c0fb80b50c9a2ec45dc8bbb083a2ef445081f70c9a2ec405a8bb9177610745de80d500465cf48f8952d239119360fb8625176a14fc5de846b1006492c5dc8bbb0fca2eca25bc65104b902d68c281f7016a2ef455e84b7006a2d645da40b5a30a12dc0fb864d176a02d45dd93b51a3e2ecc3f28bb8816b193405a84b68c9b07dc8c283f68c4b07dc1fb4517887e2de225bc1f7230a290a1a2c1e11965081e7918f3f040e3b4a19ed34f25e659d2115c0d5301107de11581f703ba005c011804d0a2e0d1456687a723c60d7c6b691f10e66228488c8891067a1a7407c864d0c490d16026834515921bd44688ac5045655acbd78ac0868b145c02688d1158a08ac0fb81dd002e13bc25b956b068a2b3228bc04d0456145c56584ef03ee077401190cf037a3f9c4628fca8a2f01345648acb11a22b1446a8ac30a2e050246ac22b002e01da468c22b03ee3d440ee422b809a283c026822b11a22b12115c04d03ee07741158acd03220924560422b83ee07740268351004614fc560844306be35b4450911920b608ac86648d18a26634c54a43af8dee0eba0c1c35f030507de02681f7141e234456280b52db62b2c56098330fb9234602681f7141e23449088acc91a301340fb8a0f2ad60d164a18ac083ef01341a28ac503ee5cdc56641f7809a0d441a28ac5092e2b248c3804d158a118c1a8802315965b741af8d6d114220fc88c81eb017e1f5c0fb42cb914248940f582ca868b01340c6834523c62b321a2c04d06a244a44548827068a064456043458c7a1dac06a866316522b2cc2c91c1068923362898a548e4f1114b4c949e88931cd439343ff88922342072c44f01c901de8c28076866317741ff41e78662079a42bc7a1000118760758d8c806f00dcb17442b8c3a10aa40ec81d04711cd65038016896f1cd48d48a6f096e4d4437d92628c83005c320432fa85a0cba29ec5b10a792036503880c8ff723cc0084235ad6608d239bc09906aa1bdc0bc40999ea2013442b80990602283c4018363ad96287a04cc04d1ea222c442b84e7010a365404c8a1f0a4e1cdc36286d10ff502667a88361261a11c44a9804d08d6285442b80850e5e23345078979142e02641c490a5216e0d8c15548cd810a0ca4174909e90af3d4442b48c5865a097a42bc04d143a13a440187ef25b6063450f8525069e06b450b473789ce0214211876119321cdc314484f8d0a418a3fdc6290aea1d9211fd47f047d1fde282831e8fcb13a40c687cba5b60d3c0d64775a3ea06b23afcbfb17f22fdc9308bf08e432fbc0268ade8cab0acc32a8adc8d2b32ec65f8201198919e606a95b08cef013419b83311775037e06f8bf6825f09ec0974655809a04bc5de464995d201345fc4335866a2d122e7caa506522a5a2d5cd691afe1d246bd45a7959e0cd45fc45a3959e04bc5fc429980aa04a206dc0db053235ba036c06d25d10a6614c8d08835b5f844d5926081b7036c0d64561806a2a5a2a5c0f304d5151656c80351829113608480fd08990dbe1b7884e8967295c01a8a1089371d7c1b7c52910cd091e8c280232f2600d456c406780a6019a11dcdb501360582117c10901fa08e2114c1ef004908764e88f18835f091c72340e78046021458396cb1611000610e81af0002039c24a8143045e08a430680c7002e4614324823b028a060419180c70ad2008c175836f0ff6476c24d8d2902a62e3224dcaa50eea2a9a11dc323018e15a40428add15b62b5428a84b2846713bc390421d860e00020d7c001060e08a410e80e70cee08ea0cdc1530fc9017e2a99224802723545c64001800208bc1148f728003004c47e814b00021512009c22f00023cc40114001835e000406380e711fa44bc00985810336050c10e82330452017c3e087cb0fee126ca1486950a96402483190790bf20df49cd454b818e039c0a18581045208cc897805f0f961fdc24d86e9091e19e42a5865520c5152e83183b720d9126e07386630e0a173c2d181ca835f08bc11481af04ff158401141af800223f4073912f002616041198229018e461402f87cb0fee599c33185cf0a9616942d38fc91f8219e41db8fc280bf06bca518dda8003031c07388fd118a004c11481d71f96050c000827f2b6900066a48143002e53142b2937b09de0002009c8570026017c011849b051a43da24dc8570026423a02fc05f10ad09fe38e849b0dd1017e462862d0392017c07384950286031c13f96c10d421b9a13fc565039505466ef840320bd004e07380c7002e16bc315848b11fa08bc01180131e620544ada401381ce050c2d7868111fa08cc0638017004644bc13f871b0dd25bc40a594c5039a1284b159549002616aa13fc27f119a423242bc8fd01ce0874119802310ae23fc33b88d7225e) (ReplayFast.packedGroup 6 0x9cc52d830114be22e449781810d7205fc01d834f017e1bb41b28a528ac302ac2b0457f816a1e3c0f345779c4a03646d5456181522842284c50906cd153e0ed8f448a13013455291a1154d13c62788fb903aa350a278c1e103ae34ca260c1e103ae34ea1e0cd3b03ae35c21cdc4712d750e060ed8ec08263287c0988a20859f0b3c05a43678ac22cfa1b1cfab1ea6076c698436186d2080c87e9091051e3aea19bd00b1d0e0a3c81542ff8256297a166c0170cbe08ca0fec2d9059a07f410183811e890b667a78fa703b634b2166cdb71b5a076c2bf42bf8776216c3cd80a9078102ee04580ba857707fc77d42b7820e60220dcc085123d05be6438cbf040a32c2099c907009a262a098c04d06a65b2ca0492fd03ee134450e8915142d04ae0958035026246145084131809a008c1b18023009a0ba41a986f7069204ac1b0808506461dac2aa836700221fe4400919d243a1dcc9818635142a62d44a985f104c606ac0e1813110b253240be8fbe8263031c00b818102fe0c1c3639817138a3d1a095c0850ed60aec50c40bd8c0e1a2a04ac02d0256025407f813105fd02560958043012a60f4a3482b5017904ae095802d090e453415f412b8256025427f983c8257235411240bd8446010c0d08509091a131c460831f017a37cc045855b004a205440d8060812b025444c822311920aa402186470ab602f628480bd063d02560958133012a008c11097052cd606e40b780230916123413c89108373122c2468279121d05be04a812b044206e40058daf0ab6080c0fa8cba812b04ac0998487091a05bcb3c809482df1424280859f1209025609581330916123413c809482671db4112412b8a12031c16082a9058602543f3831e812b121c016914d0a1204ac0b7402db07e142404a80c7005a0ad409982b7059a330c2038c87042e0c7a166c095005a0ad40638509063e0254099802d056a0b0410c8cd3199e32dc26384c12996530c1f542b7812a04cc01682b5018e14240b7c20d063d04ce04a802d056a0b3416084c709820adc1c683eb09fe025406382d90266082cc224133812a0adc0b780c719b20cdc0998df319750e362ca880c866f025401682c119a60ad465b8cce85b3025401680c7056e05bc15a82c1191a32246458133197637cc16c8c84856f05bc0168095018e23546438cbf041633120b7c095018e131c26082b7066e1a548cc816f0202202c1f54337898e1304a7683eb07ca0404c0442b791aa00b2099c20103fe324a016c095005a0b0c8968095005a0adc0638509066e04cc016859f10290cde016859f102a0cdc65d820d28ee330c6628407190d0cde04a80c7005a0adc46742298d0251e2016c02d04523322016c02d098e1304a7682230aa20faa114c02d28ee025406384f10452518c34a4229a30a031c65f8509090e14041188767198a1d2419b416f8342123426384c107ce0f943c280730aed00b604a83b104520e34643854f193605bc016438d8982131c1c683eb0b2a0f9c04a80c70d0e0e6c6738c9519b6101c3d78cf0873708a404a80c7230a1304263838d07ce0fac343827b07620e6c48585952b2a08943d787470f16327430b8cd687373204647839b2b2a08943a3878b0c2f1c14019439b890e14048c285090ece324c30b833795fe013460742298982131c1c683eb0b2a0f9c04a84f10d0e0cdc11480950982131c1c683eb0b2a0f9c2788687018e0e6c3d7918512150cde27880c7073632543d7833719c91ebea83822503fe32ea1c6c09507620e3427f890309e213fc016413384320c7a016c27b190e332464d8cc31dde00b440487af0265240e04a838d09fe153c643816f1935153e0638cbe871b02540638509090e14043b39185071a013448b89030c2e303c11485090a02031c3b38487009a303c27880a70a9e043452e4903992633640b78ca0871b025406385090a021d9c243838d15fe33cc30bc617080e339c3a48cd68c2f32343a48c94866f339c2038c948257142428087670256185c1cd8ce5066e082c64a4617890e2bfc5458617065a3362095c5090a021d9c48b8337230a04aa19bc39b19ca082c114cc810922323a095c487009a02ac607833719190256486803d03720684481890d007a04ac10a85090a0e122c2468075004a0254484817d2cb504ae486803d2b46240c095890d007a0684246817500ea08a248bcca3192a05bc66d490980022422486c917230a243248bc4c1098e1fc41f5490db07644b4486891704321424245848d04f20c7a48bc4c1098e0fac486812b120605d424585950c321774182490d8982131c1f5983b1206008c3f88001225a60dcb5e890d121e101c488cc81192a0a3c644490f994233c41478cce921b339c64f828f199904ae48184c7098204ac1f583e70d0e1fc48c2822512172424087826a825700f444f850912061ddc10681a10a0e123403a8025012a242c0be812a9217240c27f8909990632b42038caa9207131c2609829120653b4111877707d5240e02184c70982240cb9c49058eca5bea481c4c709825cac1f28101301208b49e395d50a1214043b38487193632fc66295d709e233241508bd691ff02ac0548a1891fb2c4c01a8c728e0f3e247da87071f55220e005888291e711642288a12813f0b5404f80b485230b5c14880b483f307e478e48d79c6e38d43348e32918b))) (q (ReplayFast.packedGroup 6 0xe2c9fe881d04d610ac3de406780ce01ae14a801280cf055c063801300ae0d0c3ac80c729320d2418682630166207202bd86327ee08ea009c0c702ae004c2cf81bb042a026c6da97051132015c035830309de0d240338321238e1b740ae40678a0a1a6c1f040138046004c08d80a50026055c035871b06060d2427780c7037a0214191815300ce471c2844013814a0d2403580130182198c0a58ed302ca36aa0d5c0c70646471c2b4416582ae1c6c27780c70e0a3cec0de871e818301ac060814b00ae0c0c011826b0121019e01183631a6e019c14581d71d6903060358057060609ac00980a5000208e4184818080270304052822702ae01ac38d830309de031c1a491c7037a02141918509018e005c69480130bce05fa060c06b0296029411388f4814b015cc04815700d60c0c02b82630ece01ac181834c80af13bc063801700ae1c42033cd3705163a040f08d0e80af015c03581570e2a4724181834d029e052c0ab8db50e36000406a80c706465f14be0956b138a0c24052865d0ad21fec7d98ff91afa43ec5c38066814b097c2c3881c80af031c00b80a500d613bc38880c702ae0d243f587590e361b4c011814f312e072402b80132f8a5e0c18481fc80af031c00b8157060602143638a6f0da60c8cbe2956b00ae15a41a78a99154e2a7454d84d70dee144422280c0814b055c3ac86d300d60c0c27780c706921fac0d593870c5e0592035c0a504ee07cc03580a502ae13bc063823b0002215411c41f3814a13bc3a78071af8255ac3c4406b814a46140ab84ef0046031c3f5834d0da61d6c3ac824100e2219c0358e8480e3031c00b821b054e07cc24688c100e20582120c0a5048209de18497c4848313bc0529185018e055c3f5834d0eb2215440e416584ca1b22052d18509de05946ca81cb014a055c277827702c236d48e3808506460902052c15709de09dc0b08db5238e04ac01180c70da61d641a4938704c6224c6f389d5014a0baa13bd18504ee098c1a491c7018e055c04d84ef02ca3654a6284fd00765c940a480850646273c2844277818e055c04d80232e96059406381570136005c0a4827724025d6c3218467230a05fc42b877284ef00ec0a4807d00aa05fa0b2d18502ae13bc0b281611b6a09ac13f4241822e14220b2c1650692461406381570136021419184fd048209ac2538508848300ec0ab80c70df612f42c896fb01190596011918504c61df20abd18502ae059413b802302e3105c798415782ca09dc0ab4165818e090411986fd09de607400a81cd0e4605940b883072f5609dc0118085064623ac0c081530a120d8c83e82a303c2344a14ac3072f8909060b883072f56031cb5e834d000213bc14a8011048244142ae85650ad61be42f587250296211c32d83cd219509060118277060e222c18688e1018e05141208e831ea60a8c7fd42958bca05c41a6829504be0b3406383072f561a1c13b802306461af42b484b311e6039a166c0c7060e13bc88286f90e4a052c0c04295861a0c1cc5440a18646031c2b48011010a155446780a084ef05c41a68221018e457c44c8001087906ae06380170e2105c606381ab069205c416d88990046031c3b6966b0f0906ae13b83430046031c39d834911a606ac183830906ba09941b78dca8357008c1a4829503560d0c1b08f72852b0a5417382cd018e5eac1a180850d8e005c19184b10ad20d9ca748a9c859b008c18388ca84ef0cdc063801709de32641a489f906ca186c3108629059a23e413b8823061a372cc0488670d690d96063801713f20d241b2980910ce218435a436586920cdc1a183b30d920c241b0d7c504c50cde01180c711320d243b681712cd60d8416d8336852b13bc06380232e1e1c8c37c82952e5215b214ac3430046031caa081612e563a5418682790692113400d836504c60a52481c14904391b76095817d2c091b2e0eb8fc6886b1b2c36e841e8507082c67e4281886a0a0c73482811e1d0a0e141829b1cc1080e6a082031a0107f60d581fc9193031c46448cfa9d22a7457f88bb8a2a634a259c08509662b7456a98fb15b522e606388b88aab008c042832315aa155458440a18022028456a995915b91fbe3f78ad89173189c42d44359e1a10d4731485b83ea226c9c3485990b219ac3348fac90b33e843328fa2847713bc11d481b82061f0a049d1090a1a024c1d9480d8046021421083668ef7070c1b342ff818e0484183952d0ef504ae095804d05fd1dce3b980d28fdf008c0428a8b0fde2b723c0c5530f0101ae131810300d5202617482ed15b11fbeb318ad48f5f021460a824713cd19de57e804d1819077605a81dc83cf19dc0f3864c8f1f46141a6478586c20cda3b9c08f011220723b3c7590d9104ae0958a208e3f1c7c773473d9d46008a363cb3f009a2a7a35cc6070c32197c491469580065cea30bc58b0b1a436228ec1a1034a08da1b2c4c51176224c0b0431f95ae11045684273a00a1dca0b1c163100612ca0b1c6b914be284434a8a170a3a12cc0428035117229740978a430fca296c27386172dee4c3496d8273060261943f7816308760d3c39e813b0a0a4d2c3768129063e0d944528a5305720ad41f98a5910320ab49dc88048d735dc42594695aff212ca1b2c6630ed60d9230bc18d09650d9652c8a11006a04bc52184b3142e297c397818d0fca) (q (ReplayFast.packedGroup 6 0x486241af80021cca0d3c1c71df9066e0268a210132063402681d91416013451083f502fd066600092aa82eb3da4142903282cb0004245872b034a180420f415780025a7a095c0011e3903ae07f94ed10f60fa2073d8090109031e00087608127000413e82ce81230004103408980021c22042c001089501c600087610a5500f6000809d0fe206842ca80710bb200f415480010a3501c6000826502e900e601c90270416375201ec00102ea21ec1568538807307fc3d34023800214ea00ccf811fa6075c850401388b611643014001800204948c28019007206240ab815a8003004c0448071012200f4011834900020064063801700ee5f14ab597c10dd20c1c18580850c6a1fec12f868b2e52236a042c03d00320214110825f0cba06ea042c085199610b483c4091803206247354089818e0c8c2b48071a422006201ec01903124614038803d0046031c19191e3002615a440481570126031c2098ded201a1e7c0d34071811201c4063876d011200f40498020811346141a680890eb2008c04881571d450246063876c811300f400c8093018e0ecc0f98813039101c604987c2807b23240388019012600f2038d1850eba46141a68759018e4f1c00c8093004623bc183888b00e203ac08181ae80e346141a680c7278e1d64418403d9036066a00cd18500e200f404980c70646004c044856901220d3400c80e70fde226c1d9875923ae052c2b08dec81cf004c0638323011215a440480228033031c19180890ad2004c0118809011204ac048801900463974aaf401981220d340388085018e0c8c0448569002600f4049802300322b5458482f72abe1bcc3fe883914d62be444d83b30eb2475c0a588ff1bd902461a480c7064602242b480130046202404880c70646021404485690026039c0638323011215a4009816505660b9456d416586461e4c12340e795b223f44e989e6812302140738ad481131d0401c809315a6472417f84c502ae0582038c03d0072024c6d58efb1a4a461404480d71c4a01c40108ed300023cfc2fb87d30f8a29f455c966922963cea038cf0b00e20882044d1e3025501c68c282631e1500f6038803d3012089c7854071b01208b201ec0711f9a00f4c0482270046031ca4c809080e360241139185010a004c01c832300e100f6c048227230a02140098039064600f4038c14b0c3a629c0c385f10d8e0d9c1a7880d110900f60119809044e237a01cc03d0382052401c808902fd00e601e81c1220200f40e0814900e2066401c81650046031c0578641024208720e0c1c100e2059401e8227209107060cc803d00e2089c7b9803d00e2089c01182971d2501c601e8071301200f20ccc165113e412401e822d018e227c424907b00460a6c063803d278e227c1168849230a05940118e930efa0d34187849a807b05940cc80c703ea00f4abf8e17038207f20fac19902ca37b40118dbb052e363c0e0c1491b55066e04981f5201106660b281990046066c481974a833707041a481c10336004c34e80c70dce16741078001215a101c852420fa30a008c406842105f21eba0cdc1990046083c0a7819a841f06640118ea3029214b20e0d185012e06640498dcb04c6083c0cc8097012607046e581fb02123b4a0e0c20f0382066404b8093000208e40798e57049643eca5c82431fed083e0e08199012e024c81380011b96042401041c18332024c04b860d103a0ecc086822f080a3cd20ccc1c10332031c8af889f02a6083c82441c1812e227c01e81c103320524063957f0002008c87e8ebb0536054c8244199913e031c04b803d038200048af81988383031c0e081f2841f00f4063957f0292101c01190e305363ac20fec0232f16363a0fad8d91ee507ce049907709ee379a0dec603006a2b5a0ddc8d90045024e063918500260c14049830d042a083c13f4165a30a055e06380130609032e0b29072815700bc4714093812646143d080aa812706ec18880c70f9a024c41a859f001607d42b580130dce1bac3ad900105c1024e06580130eb61f34188830d018e5f34a0581f5270e055c04940cb869a031c1a1830d037a0dd41bb883300261ba424383110046032c250883c837b06ec8c287a1037620cc3649185015606f406380132816086a0dec4870f1e1d6c15341bba30a02ae00980ab061a008c46e82810376085445c834c8157031c0dd82150156189c42d834c815706ec10a80c70c4a06f404b8813061a008c19980ab0393043c29c40ab8376085406381bd10260d340558023010a0c8c2568561301623fc40494e8837b06ec186802328ee0da20ddc30d004605c60b8835c830b181c0c241ab8b66157a0b2d0770cca41e20abc023028f3344659828b1949030675d8ebd0cca3ad205ec265044902ce82798ed20a90296262937281431cec211408d817a05d2035c20506c5019e3a1841e80af1cf4148401b86f2231410582011b9d004e0ab801309de031c02b806b00ce0ae4a4c96bd060e061c8c291c7002a11f4a10834d0002006c38a871b02a61334046973d028e10bc344408d810a0c8c13581b50a11006e0338157018e004c8c2830709de526415c91c700d6008c0b080c300365b442ce808d03560bac050408d8ee21ef200dc06b02ae031c00996bd2932003427782b9230a0c1c0b0808d2346019c1a6800100360c3402b80170dae) (ReplayFast.packedGroup 6 0x199c08f8aa527165b2c45581f7243a266c3d196dc823f461404c804d01ca2a9c03786c7023e1d4489488ab243a233208fd185013201340728aa700de1b1c33389f9153a144c8868943107e210454d919d1032175420e91e5153213e422898a307121a8c204860d018d039604c8351023e03948c286fb244a09041af84ef2422061c135805d1239047e8c28099009a2a8c072875100de1b1c1b58351164e48442f840e5a30a02640268667238e2a8c07286f506d6113454e806f0d8e144c26c9153235e212c0fb924525121b7a072d18500de1b1c04c804d154a14548e3977b154502668c2836700df4614037804d0132200c5a24099a30a01bc026818d023e2ce4072879901321dac299812f16564cec59e811107121f945a198652dee3634700411fa30a01bc026811f168213a404c92b708e22d140928b43031a18cc3ba8b3c824b4614037804d023e22545a0411f823e46140b4866309d201bc02680e5144e09ac092941b074a5d54b7b416988ca04968c2809900de013459d863b01ca1e643318a270ed609ac32e80c51bc6508c722411fa30a01bc02680e5144e2ce42308099023e2d0c3cc818d230a013459c876b0a6647045a28611025e2cac4bc8301167a3bac1c49007067a3cac6cf86a3024a518c16b411fa30a198c38285ef00de013459c84db14120264290829702d22d1419a86112c822cacaa98b3d0a4a047a0b4d18500de01340728a27014e383c59c8169167a108486d41698a4e13a42e180e591e24614037804d168a02640728169032a4b7c8c2804d167a2d143f28b4282d34614037804d168a4e9c072d185013201bc026847308da11dc59c8b3b02da1d4204cc18d230a01bc02691e3168d01be072852700de5d44505406fa30a01bc55391c71546069c3a880e50372183444e85970cce116c05c81690c3e18d42a98671164a21d41a79245230a471c54b836b06d901be072825d08364614072852704ba4a8454c806f08aa03543338099154609c454e84210712109204cd1850ea22a644328a9680df4614072852704ba4a8454c876b152e14cc04c8a0b068211b422992f7154617bc03790e684bb46143b580e50a4e2a5c2998a9b04ba02645058341251a231c54c425d953602e48c280e50a4e1cec1ae860d0f7e4fd43a840b9a30a035413180a90171069e8c280e5256e2a64333889d0372113412e84b70d4609a454e40e5a30a5dc45538aa5152e0e1455191fb115220942e780e52db6069a2e7c53313d22a64c2596f730ce02fc4ae8a9a834f461454d8aa5154e1cbc3a88611034d0396299984b230a2a941c28aa3154e2a5c505875106a647ec45692452eba07dc45487a92f2a4614180866730ca24bcb7b813b00c61bb40728a9a870b46145528a9705e25dc455391fb06a64b3218cd185070a2b6a13fd18504fd06f68c281bc852b0a5418c4335a30a173c02683348b9f46142e745eb8bd6179a14ac2a3052904f609e81cc8b4f46142d383290c9117de6af8d13050e083a2f5c29f053a3afa2f3cfb503e60a8473d44f3a30a1f62132d18504c90b7e1aa863d06da0b7c40084f32c6516ae8c294d08123040c04841e7a30a079a25ec30109790616c9c835f030a09021bcc57506f1167e1f9949a8b0f08b40cbc207032e41da2bfc7230e521bf42b9456d9016008a059c1bb052e19941a14001800202ca2b4c0010e7d0ac600082b0811b00040464565800215fa2b0c0010fc51476000851c8abf0004352416f800205ba00dc0010035027e000809e83a700040e944b5800212d220ec0010839155600085aa83f300040fc453b80021fda296c001124d14ae00087388a37000438c41938002064a00fc001003d096e000825a85fb000417e450980021b6220cc0010831102e000840a89fb000446144f7800222f2259c0010c950f4600083d0836300040d844b180021a5a197c001065d12b600096b2894f000443f44a1800262aa24dc001316511f600091f0889b0004307444b8002201221ec0012e8908fe000823e885b0004b4b4423800250b2210c0012b89105e0008f8288270004a3543f580023d721f0c001273d08d60008234879b000473b43c3800237021d9c0011e950e760008f8e86f300043b14377800237ba1bac001216d0dbe000900e86d30004826436580023c6a1b0c00121690d760008764869b000485e4349800237da1a1c001218d0cde0008f56866700047c5409d8002027211bc001046d0c8e000908486430004745431b8002420a18cc0011d590c460008ea6861f000466f430d80020c6a185c001205d0c260009050860f00047de43038002413a17fc0011b350bae0008f8c85cb000468e42e18002352a16dc0011c4d0b3e0008d88859b000418c42b9800238f2156c0011bf10a6e00090be852f0004860429580024322148c0011c950a2e0008f2285070a0c6aa4039800200e4c584281a04207fc705427f97e600d4567427d809a00d45ff40278002009a13bc103048f0004a2c4241800235b211dc6e1060908e6000871b0ec108be1e189848133013404c8aa6845b0004c6642279af643cc0ed8ff6844338040ff9018843b40940ff8e0e843741b483183b91ab508568c28162841f00046b442078002415a0fec00113da3e520fac0011fcd07ce0008f94826304c450c41c7809a2b8a0e0c3b10739051615481448377))))) (q (q (q (ReplayFast.packedGroup 6 0x6b68c282630419069e1f4805a8317140c285835c82d7062c0b581a72db6062c0d6818d038d06b68c2826b0f7206b40268a1d031605ac0d3845b031a01bc78084650bde0c94781425db22601ba0e3c18b02d6069c2358e96831706b40e383fb03160966b808255909649140dc41c782d655ac0d341c5b24a01da0dcc79d00dd05ae0d6804d02d610541c183de82d706e412a9185031610540d681c50f7205ac0e341c5838a062c23a825907f505ae331816a84b303142914255837209540c5843f035a0d441af90cc84ab06b40dc818b038f250c47e41c5831606b402d8077088a135c47e83550e4e520c29741b9a61a46140d6804d087606e40e387b9038a561c50e41c7835a013423b847100ee287402d89c3162506e60d6804d037211dc2388077143a064458941b9a30a10ec3dc81c5230a06b40268a1d0f7206b402680c50fba2c4441288a9103e21a4447860d03720ebc58941c5835a0134239805b00ee231c58941ada30a06b452d81c5034e071c2a2847308ee016c03b87b9184653e49b0822f904a22a489441c7a30a071c0d68a5b045e149c0c78546845f46142a241c7a30a15148c289e7035a296c11781c700f624bc09a8304838f46140e281a700b601dc7798c22838b46140d68a5b2db615120d6d1850a8a06340e281ad034d07168c28ad9014e071423586330cee299c3d6805a838b461456c80a701aa1ee422d81c509ca54ac23283a50a063684baa8432838b461456c80a7230a016c99d8dab0cee4d949f341ada30a2b64c4587b90f5a01dc35f8c22834f4614579804d1805062e8c2879682db05b4c7e943082db3c2c79a81071b5504ee9b7805a81c71cec1ae40b790ba01ba03bc05b01c6013403b835f027602dc0b68a33257a06bc44886350ca2317c3518aef2c122be20b6c0b7205a04ec071807700b6180c37a82f1163a62f444640b78276038c02680b72ee22c1a09dc13b01c601dc02d804d016e48440b68a1e82774844071807700b6136c02681250316286c2e2845d291204ec421412586be108c092418b80b6038c03b816db20e5b3a0b5d9450481038e8c280e32422058a071d18510e202dc02d80d506be5dc40c38319024a461c0de85670a8a038c241816b16aa461413e8ad082d746141af877f0e021bfc2659771230e15140de82410e8210c428186090f9a017c2548509264a1a8cb0589b881c746148c38545037a171405f86350ce621cc90e87ab2d9e038c0538ad4824b11f41af86df105a4af40e28890816f484405b9771024904ee41c819e824b0d7c09291c9027644620b4d18500de1dec41b413ba30a132445084c53092058c05f805b0c6a04ec5ff97f5105201bc5c883fe8277461432884270ace1dec7f7412580ee047e23e826f06a25dbc3fc9251068e01ba06fc35f084644644508185019a062a05bd1852422016c8e380b702c65b5c8c28035108620e456c853326ba0d9a05bc07700b658a4421806f10724d7204cc3510fbd01de8e3805b2ee248440268351048207ac1af8b0507f62284b6780bf107e1f5c4a0405b80b6026403b804d035e2baa02dd185023e026403b804d15ca2bac05b81690a7e471c574805b01bd047e8c2813b12a605ac08f846300ee02640268aeb06a2125c06f86fb024a2ba428a96dd2cde20fc2d3832d0fae1934165887882d701dc04c804d2ee22baa09dc09900ee01349088aea824b01dc0268099230e2baa04cc09902d6540403b804d02d22b940b5817f017e039615e806e816f01dc62f80b6813302640b68077009a2b940728125023e04ec0fb81a70e1a2b820d3c16b10ed04ee092811f0b4e04ea092c077009a0264572806f14460af2072d18502da01dc06f80e50249026603b816902d63a5c2358737013105b603b804d15d1007e39a801e82d706348c28077009a05a4572812501be047c0c4895305be62fc17485150a2207dc574813915c104ee03b804d15d21cbc299816927d22b9203bd18512c609fc299807712a605b40d3813b17ee266c0e3413ba30a069c5fc816d17f60d5c03b895304fe06542748acf12c609640d68baf17e214942a64077a30a05b45fd827f0a662b3c4b1816b034e2fe4397812f175e0634bca986525b65bdc09d834f0dda01da0b5c27f1006461412a8bf101be2fe4357816d17f61cbc2988acf06ae4e2c3af832b02d6229212ad185034e09fc9258bf902da2fec56780a70322026423583f917e9071e2d18bae834f200c13f416daee209fa0b4d185009a02dc574812501be05a432691c72d962baa0b4d185024a037c8e39185009a049406f8169145a2b820b4c11f016e0134574992115d502de8c28125009a047c47680df13f2144c5708933230a013432691c7016e2baa0a0c46f04be050c259868e816f0d5426880b722190496026812506a209040f5835f023e228405f976f0ff220043eb921d04aa58a431a92bd15d10496026811f14962baa08fd185038e2fca03bc7450131016e072804d00b62bac49b8ae280b70134571811f15c213644768705013258a40a0979310861a8c0fb8839027e3be40cf914f0b7a0b5c120835f00ee478c0c3843f08f6054c02d858500dd047e02687bb15c5039602697f915c25dc40c684e9009a1f2c5754099a30a1c82037d185013201340728aa700de1b1c08f8a4b1545047e8c28099009a0394553806f0d8e) (q (ReplayFast.packedGroup 6 0x4ac05041db82b2083c0d880bb0ac2035c04c81fb00520dbc103840307ea073e08798208363029410394a502b204ac05d826701ee60820acc20702b20b3c095826701ee0bfa0acc12b040e056406a826682b3081c04c81b100520294103821529960f0c3c8824f0691029601480bb03760564052840121d1029605d812b040e029413341b1821e0bfa0acc37704120cca095c0bb010a02f6014812b040d02ee0148207017602f4095c6850d06085205ec0bb017a081a05dc0bb004e02ec0148159042a081c095805b08e6099a095c0bb02b2081c1338029042a081c087812a817700a40ac8215040e19fc0dd80bb041e076c21f8375052e0ab40fa8343057e15ea0acc0390176081c2ca826302b207d41a1824f08420a4205dc2071be6098c05d81b1021e12c20d8c0290f0e085205dc207005209943c386850429028610380270c4656f40504029805221ec0d88045017602220d8c87b00520212052c10f098500a60d885990052374c23581cf07d602941e380df05ca01241c98b2300b624a40b585c509110b9601481cf08d60ba41728896836311ac2cc80290f1a21442ba81b088d700a4311445d8ff601341b343eb8b32081c0149506814b16641cb80290c460ba417280a4839f00a4052c267040d00a61e382070d0a1a0c92a802908ba4d2412340298d0a1a0c01482970536083c1de805b014a137c0e743c7840e13ec1e383eb0d0a1a0ca0c43eb8c4621443ca878d05d20b9436143c7a9fe121c27d80450b32081c1d483a707920f1c1f586230f1a0ba42ba886e87d70734014437387d6016a1b2c45708820b8e171804d15dd0ba62938026854b14142fe857505490b96946802682570b9409583bb06c9094617082e906110866161825083c7133c10c402983b600a402d8297041e0ef414d41db852e083c0ed81f480530ec410a866303c6035412f887b052e07cc107802903e9078e1318099052e083c0fa829b01ba0ab411181e303e60dcc0dd445d910653f221fc3b1229e14b2014c5810052205a210c0f70515107611f859702710d8631995d8863b076c18342e987760da210ac3e90ad2016a0fbd2df27da17ba0d9c29f036507660dc809710f60d840ff820b202e435c27f94a5022506e60dc826310f6383c08380ff02060fa402d81d903ee0ee479441f78372098c707810702063cba0ecc1b904c6383c07f81031a4106e61118e0e8337092c6c5416f846a05bc1534139847e568411a40c3891a1332051c3a500b5026610a80a303360262051d7710133026406181b90132085402688b1027207644fc8a17144228644a18a15083a016c21088f3014647f486a86a3109e031a09cc099042a013451081b905d207dc50c813932b2285a174c099042a013451086f706a60ba410a804d128e28820dcc16b013208540268a2114962862092cb1f00dd026610a804d143204940ec88a10e820d7c12080bf03d606e437d98c70c6a017404c843e837308540268a190e8222c40b581b9142e0c740fb9793035e06142848a1e863b085409286e1063906e610a99072219049610a804d1432471c092816b143e58a442592450371114619481f6837306e410a431d80ee121c228816b0df60c74bd3824122664892228c1d9009a286450f807711621364a21884123b655640fb8185027e1b8a0e3c613038d1136272805a888b114c09d443fa79e443402d9171142d07660ec80df81be004206ccde714c60364723420395ee013418241318a3e04c200dc569003623441db83bd040635aa13ed18504f908ee8c2823a833746140cd43f7a30a0fda01ed185007902f68c280bc885b46143bd4425a30a5952211d1850ac90c7e8c2831e82674614099441ba30a152a1ffd18512610fee8c2864c8567461415943f9a30a12021efd1850ca90ebe8c28534875746144f04385a30a278a1c0d1851ee90d9e8c2880683b346140ec435da30a1ed21a3d18524b10d068c28b3e867b46144734335a30a25da131d18504c50cc68c28ad0865f46145fe432ba30a2ec2192d18518010c168c28c0685c746145ff42dfa30a3042169d18518110b2e8c28c168577461456a4293a30a2b6a13cd18515b907468c28ad6837f461447441ada30a23920c5d1851325058e0bd81479a5201ba098c72f2a3e4c7a08ecd5d03c20e0208dced31a4a59a40f094bf1e75045e21690ee818746140b1804d0261026e15d8daa811b09e40a18293002e13bc06386d10d8a062c04d8117023a1c5411c80c322be0cc4b5d85750ae202340d6867f0c15030e05a8143018e14ac04e811b01860744ada8a4f028d030e30c83a730be16ea04dc1430526005c06386d10d8a026c04e80c3083a01d4c3082cb02a605fa061c143018e0a4c04d80c2823b050c06386d10526045c38a823905a606fc006917f023a1282169c143022e08e40638715013a047662f81430fd2140406386d10d8a18642778293002e133435c83ab0239045e2778143018e1b4c1498d9500de05846da9897039a045a13cc143018e1b44149801704be08fc6da81bf001a1ad208dc31304f25af419784cd07561ef2061c143018e1b4c14980c310c613bc0a180c70da21b1414980b50236365430c411b818e054c8bf811a85970b8c30c427fa30a1b32138c30102d508f631f823d0bea0b4a135d18515ba00d460c426980f6016a0e3c32d0375) (ReplayFast.packedGroup 6 0x26e1238199294a006c06f83652602026a06bd809048e0664a5281870626099c04f814b012502a601985270a0602a40cb40c98b0e00cc21d85270a06032406b801b01be0d9404d936f26020dc445a80f308260fa206bc0993012091ca528576819300cc29385030153039c21d801b01be0d9404d936f2602032407681928137114c02d40338256039404d8033021e02a404c403381ca04ac04d80d70052082c0198f3e81af0434131409b81ca00cc04b8022806704ac0728097013600cc06b859b1029035e0cc8685021a099a04dc12b01ca025c29493490826066412386852a0d00ce0728029040a04ac04b80330332091c69894a51c5a035c04c810f1b9900ce072802903fe1d5c09580970e8e04cc04d86810452214481585e925aa1fc438283b111aa09ec0198e8682670884831868528f1026e07287570256025c294809b095a41ec6ad907328f20eec046805b02d611d4b91980b092234bc785409b8b360394014812b012e1a14a838263021e026a095d06d024f098c092c01b04c903960b698091bce05b413140e1824a013418c812501c20eac0728385024e622c04c412781c2049c07283ab070a197422082b30c760564239818f1e6503960ac911f02b20384095812702666064072911b0a06141c32b97a681cb02fc07083ab024e0394159415982b20e140c0846d024a27ec07083ab024e0acc0268381032a016c229863d1e660654c0c83971e4d06060c0812705660384ad783aa830303841d58099024e0acc31e805b08c221a412e415980b603841d58127056608bc69e40e18256049c159812504920e140268d1f0132110c05380c52b122084414881917225f3c1c380e12ff20e02070c0e1073504ae09382b3024a013409582cb02b200440c08249070a05ac379801b08ee0fcc12484e9032a4b6c0bf85ab069e02fcb7983a10746016c03d83612809060604c8125009a04ac165812702b200441248385056605ac37992db069e05e20acc127056604940268159013204ac165816b0d7e0e1422d80a70302016c27281e48303116c96e93d682b3049c3318125009a04ac16582b30c7a063cb6d9656825700d40924127824a5dc40268318824b049c09291e3056504960958127024a2c1c4f4933b022258f47964125824a0e144a1829280735e5401c976300761bb2092d56b01320a4c1a981252e0104ae09383ab02560e140ac9659056505668e3816b052604ac1c283ab02b2026422798530c7e5dbca0f87f882b30a4c1a8829302b22c1c1d588cd024b212c922812482b30eac095812700ee11ccb0d8f34825704ac04c96db160e0eac149812b0132056402d8255279d05662348127110d04ae0ac812b160e0eac159863d05260d5489488a92dee1f6c05f971300dd05660958b070756049c03b846531210506232805a825704ac159812723c504aeb9b83aa824f0a4c12a818d160e0624b8080988227065404c40eb85de01ba05ec1e7005102562f385eb05290236046812b022603ac09386d5002e0254253408d8256044c05e82390d26049c04680eb0da625acb3e810100b64d8c01e40bd8256049c08980eb0282023436a80bd094d05060958127011a044c07586d5094e5754037808b27fa629a095c127011a03ac36a80b50da6006c1118fcd09ea526421e4127822603ac36a81070b0e2124011411381d61b540a18113024e161c31284ac824f041c0a141138286518c11681078036098a075c0c7028603acc0480eb018e050c13180c70286161c256835b254e1892075c0c70286006c2c39463095a031c30d86210342197c1ad8232817b006c28e8141238e031c36286d103e251dc30c86a731421a2c08094ab028d02560a180c70d8a1b4404681f103de51dc10886190d4e4ff40a385b50d1502460db823e80e313b402d406b87820b62033c59d2df5011e2b9865f00cd00f64db8d2480730c0488b402b877a0edc6b582011a81008626c84d515f1006e015825f10f6008400d8103039100ae010801b0206021412f4021803601bc081810904be1a0c01087e70d5a00a4035855680431a0c12f801b021200a4081810f004221ec1f4805b043a0a041de851a8043097c13b801b84be006c015867b0d0600e4010855101da00a403785cd007a07840fc403d9c3a3b441258ec2804300e400d802104bd00e6015868504be20ec9dd80bc8057097c00d84c30122097a00dc25f10f6006c083946329da51dc075802b00b5006e12f801b0eee108c014401b84be068403797c101f603cc0148113003605ac01c8631026a016caa185cb03b206e410590e5077235c201cc03904bd006e09582c302265f0407980fb008e025412f887b024e016c0388159007a006a0acc7cd062a0602038c7b11a3e01c2095d7c101e6011c0ad411384be5f0407980fb10f6068434194a507d2016c037899b02d6172c0fc404784be21ecb3588d5056a0b04023874b0c8e0e342ad817f01f603cc31883e90036016a05ed77d022502eec1a805a814b41741dd90648143045441d84ac805300a410380a1014a53b405d40a5840e028401480a501770adc10a40a5840e098c0508207014a02f404840a5840e0284083810303ee009a050c0bb0362029416d80a1066e04ac12183b2825700a409594cb042904ae05280bb0142056410781b105b6035c04c81cf040d02960ed80a1814a))) (q (ReplayFast.packedGroup 6 0x1361b185d703c20f8a01ac05b08e60262009c013006a01344f48076809b004c01a84e9031a148405a84151ea25bdca118099009a029c06f933b05be03140718820818b110c8d880e1018a4d6caf7805b074211c44158c9102d6133435795b71c11038e22180a707e62064891840f070e18341c4805b08e24b2a06fc0db00ba2c6c4a84035806a004c05a804d066a038c193835701be229c45488390fb601bc2df809901da05ac046899b022103b6382935d00b604d413040e3870602d49088099018a105402684f3014e4fe44148b9101d9037e32293948027004c02681bd00265dc400840b58026013406f805b016a0c9407184652619038e0098755016b037c02d8103024a02d413e40b981c6038205ac06f03860e94233804d04fe55ac04c80b5014e05ac2f2968b0dca530c7e68dc8816b1c14026827f2ad602641358035151213b405a8023028602e42ed85830916211c38180c681731d4c00c93b2816b029c03782f306ae070c02680e1269604bcbf080b9114e02d416988392456121c09f82dd10a656d4137931d1b923f2c351822305a9049608180df00b613b4026812508222a2423383a5324a21340b5850700de56d40e182f3242209fc04c9755108e029c6df86ff0b060d2c8f1412584fa040e06f89e900b5037e00980df020604940088249040504961d88076822b471c0b5410381be0ec4026807704d5037e06f810304f90446070812f07ed040e009876b00220134ab5809902060d5c070934b11521ea4026956b013200d44fb834082070234078c16902d5037e009876b0022013412480df0132347c0ca93b502d648f419787e501c1037e02680130ed6004412480a701aa0ec40c696f728464cec197811126fd036e396872f01c2008c3df405d88865622009c01300ba200c070405d80265dc406d805d0132004c2998663031a5bdc06f825681b7036c0b580130a66471c02e8099031a5bdc06fc2af0e8e01340c583df0072559c18240db8d5e036cb05805a81b71abc382874700ba0264009866301be036cab380f081b71394950911f0a02036a078c04d06ce03c206fd77100250176009975300265b6c0c7805b00ee01740b591c101be172403740df81c201341b380df04061bdc1ab84530c2209ca06fc8bf01bd03c607082030c221bdc09840df81c2111c917405d80ee016c00996db009a1bd42e284db00ba2204afc80132db6016c03b804d00ba171426d86f511021c3c17682e7101e1cd406f84472522018c49740dfadb60cac274853680bb0d9c40f919d22524d8418240278cc6009a009c0df0cc6013400988730f56017404c83af014e03b649c809880bb484406f4013802618d4c9c80de8027037c331805d002664dc1b2405d80ba05ac33980e78b8e01ba072c6a3018d037e026826b00ba05ac162806e80bb00d4331804d00ba09ac894863d06ae22a43d487db104e0d0421682bd04a602fc0f584ef02fe06244f580990cc601341d789f7165219cc338929500b603842de860d00c61214019823680bb484403b84eb0df6198c026842d13d6228412092252992017465a84cc81b745acb5b884681b3008c20c40d781b6028608a809880f711740084033a692012c2d08032803300fc00c85a1269200cea3786e107f90066a3d803f004600cc897859d25c251bc1cf807b07ae0f6c1e58b2300de1cec00c81430476492c00980a11f490066011807b09fa1b8459180d7068e01ec591816b0dc2005c037848702a6055421483f7013a5d2c17c850d0c1210d4c4685b103a60c4c00c8137053a3d241268f8481af01ec95b89ea806751ec01180c70c3e12940a198391146475c271807b07ae053c0a4806f006618cc0b580130e0e028685381df21cd010ecab8f3080671b4c224402d9a363c0406e8d968047008cc0480d8804700cc093802301ae161a011c033004613ec02d80df01fa0414093821a804700cc05080230bba176c3c54023824e00cc050858f005a0394011402d805a0592011c1270086008a072c0330142163c09385750342161a011c02310dd028601980df0142041407e80e509f653fc0228599283249541d3885f09be008c152886e81cb037c05080fd024e0414052c3e900b6039407380a51aa1039e1db83bd1a9d03961f480e500b5028609380a1004605ba050c0330b3620540738033024e12b4050847528f1028601981270141039e02d80330b36049c44d8815229a41cc83183bb1ab503968328d530772417a021c0430b0d038e046816a81bf049c78540d9824e008c66582a70959032687383bb21a902a68798d7b0776437a04dcfa503aa3fba019c02301c500ae22c82ba8027004c04c402380460494054852901364d2401980c901ca00ac02d825b076e03641b4402b8066026c29493490152032401580230a06149c78580f108764c041b2869301bd03960548033013614a49a480c90056008ca3b80fd124900ae21d802907d2016c072947700561c4a072c02901b20ee414140d99bb6082c83040c9813602a42b64023815260241318022815314a404d80330a4e140c3ab80a90132602422a805b04c602649a484ad28f2032440888d50ca61da2064c4ad0f060362054c527013602a428180330b36032406bc7e70959032621d801b06e2037c22283648153518c04dc0330a4e140c06480a90eae035c04d81030459) (q (ReplayFast.packedGroup 6 0x36402282b12bea002a06cc37f0332167429284dd267615540a49222801706940708009001600fc02485550b3a06c4243852501b21acc9d5816a81b3026418b85f681af016400881d10492007406b849506fe00240058045007e034cb0240d7847e08dc022820880eb0154069405980b201d4070843b003a0e1c06b80450092040c0e980fb00de1724308851f0cea21ac40c91db08124cb41f986a30466244c19481b11d3215e42cc80d88207083c02c40e98b8a4da443640d99c1a3e9c12a8e5081af0dfc2ce819909ba1494911859901c20074bcc8611082e04fc04c40598cc6007406585990b2608fc11b8045011652d40e980590202051c8ea8f0481970dfc022813880eb038421d838700de172430888b32be50166082810f047e166409c404b8446059c119401d803a457a019c18b002100769a4801d041a2454019804b29420362025c13f0402056a019d349003a08342d0804b06fe038c019813f04020582019d349003a08942d0804b06fe038cc1f81a128f652840a981d900b200cc08c813f00ea245411296b70d1101d636780e880671bfc08c8a730d1100769a4813f0b42012c1bf80e3006660fc0d0801d05861b3c24e815f02c20624a3d94a100b2099c0ff869122b5007610c9349027e1684025837f01c600ccc1f81a1213a140c282826300ea078c0818181026e5f5c8c981610552048c06b81292892032c2b5801d0cc104a68b68a730d1d035e2d0804b06fe0604081934901c608c406b4075a69204fc2d0804b06fe038c0ae815f02fe01d409181290401078ec1f803326921684025837f01c6086413180e100de04fc0c4825f29420584ada82a9040e41f43a482270462078cb02817d0599097e0c49349213a141409f85a100960dfc071983f04c2097c265869f00b6054c168425f809660fc12f805902c1098e13180e0843324549a44201855214ec10c40cb8402032a133c6050b62107a132c01b0021098e0b5806f00223d342e3829720e60894ace426183421a4c348862b0b6616c4266425fae12174206bc25f02fa035a12fd4fb29620c3212ec06f01c205ac2e3959c84a70dac129425b802e02d2015c5d3002100860158443049208ca009c0130041095e00994d284ab004ca6a402b802600aa055c0130155094e0098424849f004c18f424d80260ffa123c01307f105de00981768487004c163423b80260d7211cc013067902b600980ac8467004c198422f80262be2116c013160108a60098a8a8447004c13c422180262c2210ec01311f506fe00981be835b004c0d641bd802623da03bc077034d030e061802482af03840de815684370924008401d8dda10ca007c01d001e52d417e420f8cc60462102cd770cd635ca0b2c0c900b501de23080768197032c3458010820f3b4479c81d71dc9037600982ba81b33c2c102801101b2041c6578f350d0601bc79f80dd041e1004796810302ca56d4b34420f840a004479a84550035037600886831e7e006c1118dab0aee03742038d251e5a00fc02a807d0205041e0838f0a81b33c2c10280111e6a006c10780e102861bbc34481431e7e031c22c8443080a10041ac82e31b563cb4327841301b2564a107c2050022006c79a84590886004c1028011041e0aec1248330841f01bc0b582fb23c64c34ab68b08840b05ac10d82050dde008c3318f35041e0d9410e8f0b2312065411280a300de10dc20d9668843b081433183e122cd083e10283e10cc60872102c66302d6038410d8205041e08768b390ca841f03840b5821b040a198ca4b97a10bfe083a0cac6630329086e0738f3a841f083c79a83650862609c05142058516163c2c88204841f3cd42a484530899082e00983388133004c1fd402d805a0262104c08b2969081679f87491e8508063478f4c827b15742ac813c83ff1704346801083f7028c0b6818e826b04d400841f98146062c91341f78326006402d40b9af465a4c05c41f182b2133206ac44d01a9055601a863280b30164266807d02a9079e008813503cd07ae1dd837283cf062c08fc0a303250456051843681ab00d42a140a780b654ec0c7401180220454008811f014d01f606a807c83cb03544d841df81aa0b220edc0d508fd034e06a80d2823303544f54099823202620b6c16d013101ce039809883b309a404c41d388da0262077c0ef013103e607c8098820b041404c410f821e026207dc0fb013103de07b80988213042404c41d188ee026207ac0f50131042e0858098821b043404c40ff81fe0262080c101013103360668098815f02bc04c40b18162026207ec0fd013106260c4809881e703cc04c401b803602620bac17506050476031811c839f144c28b41c98b02185a043c023010d02f601180bc837b008c0f341b98b2a57020dbc0230c45050e011814280fb0ec403e41b187620e5a0ccc3b1073106561d885ee80b70fb402d419387ca016a0c7c3e700b5062e233805a83030f5402d416f87ae016a0b6c46900b505961ec805a82b30f3c02d41558796016a09bc3c900b504d62f2805a8267176c02d41318722016a097c39500b504ae2f0805a824b177402d41118bc6016a081c3dd00b503b61e9805a80e701cc02d407580ea016a03cc07900b5038e26f805a81bf0ea402d40c9874e016a062c4eb00b502d6011840a80530cb401440a78026074203bc0c91add) (ReplayFast.packedGroup 6 0xcc008821b04be010c078401b8022008412f4013802a0044111825f002608cc12686452dea20fc00d80dd048e561404684d902d5006e00880150446097c02e88251152036c96e949e8027004c00d80438022086c06e98b5107e467400a8223011a010a00dc0110436004c078825e8027086c00880dd002a088c05181d1003614bc41f919d0026010e9c580e08037028c008821b01ba08e426c84d102d608a40f381310715004e038801101ba144c00a8223011a07dc0b585bd0de6093c9e14011802601bc12f801108aa011c032906d1ade06040a4947b298243b429c943d1c9d004e023825f0022115400981dd00de0bd405b816b0b96439a009c25f0022115402380131f0e01ba009c06f05de09ec037825f00221154023826d0386530c01f8fd48023011c03a8015012208841aa825f00da110c17180a300e200440fb80e123f601bc45682ef250d0046048807500e2097c036844305c6028c02381d106b2005409a812b01ae05ac03782f1083e070c24584cd0e06004400981dd12025cac021401180ea02441ac825f00da110c17180a3008e074409580d7083e01c42458135099a1a7c00a87030052063c00e801127a6027a009c06f02d616f403185ed03d23be43e78013003501b60388087012201d403682e3008e02e406b818100de04540d1958a817301d4048804700da0b8c051819300b604cca6180e900dd021e023906c80db01d400a809104420d54036825e808f01d400a809104420d5412f843b008e00cc171806d8c8a05e425c8260808f01d400a8091044201b40b5808d01c20d54023808706d9011e048806d02d602340708075002a08841aa872f04be07943b784ef06b20b9c05c81dd0432011c2bf40b9812201d404680e1002a5b2c11040b780ea00540488221011a03841aa83292ee9021e49e87f880db024403a801504420d5437984db00da08bc05b92e901c21b8429481dd010e0bdcaff40b7b17a22b2036c0b700ea0054048822106aa01b407080230712146421d821d037a246405c84f90e62034cc5183bf105e45a4afd40d38286039205bc25f114e4b1405b409189d20634b7b8caf30920924773407580de01d40b5808d11760382023c15d008d01d612f99072e01005603a812d04be228423e824106be64e40c281af264607bc0b780d30cf20054a5a80912a5901d612f81af00de2284120835f0e8264e427b84bf02de060403a8166825b5dc4096825f04b20d62096d77123c6471c0b5825f02d2097c11c91c7004201c40968033014605bc0e281f903a205f406885070a161e04a10812b00b6093c21681531fa904b68e3816b01ba136412f80210a5e20fc40f9251049a08cc90784bb00de057c09640a780e2029a130d7d50171097e13281891e1500a6011802901c1057e137847c8123057c04841e7818a079a129c6b106521c2cb2180dc849f094c0b54167a99e0132023c167008d09260e1806e826f11340c941298cc604da049c6630251004604980108197198c06540218042004206dc0db002102e605c8010829b198c0a641df8cc6077a0edc66303b507e60fc801080f7198c03d412b82560042046c08d002108c6331841c8273198c09c41c5838a0042113c663049d027e04f8010810f021c00841b78cc606da10cc42b0021050e0a180108413198cae141778cc605da100c663133907fe331916683fb198cbd041e38cc646520e8d30f0021073633195c88383198cacf41b18cc6572a0d0c6632b49067e331958c8333198cac7418b8cc64b8a0c0c67d002105be328801082cf176400841658cc619620afc495002105762ef801082931a0c008413fab3a0a5a09bc5ad029904a69a88128826721ec00e412980f641e2091c1fd03e904760b585c7052d046e02d8165170e037c0e641198c5a4892081d4cb1f663fe40ea8d7c81f703f478540ed80e207640c740e99f4a3fbc0eb90e681271a7c34c809f0126127c84e890081af04cc008402b8d2200aa04ac23314f2088a03ec63f046501863e387f50675010e13d80431d450026004806e801b08dca7f8234801300240c0816f003a0034026405789e2349c2a78f5a801b007400480ed02de0604006403f84e20262006d5b519de0d1463f400b9aba047468b4009801a062400581990012002c01f801d1d3206c42ac80d6801700fc005801d090e138c02b8009008a077c25a806f01ae16dc0264057807e002c0f2837f00fa0eb42ac80d10396018201fc00d003a00fc0a4815301f63a8c16b8098801b0074006803f0012046c037400d801a05ac952937700dd006e444819e801b006c00e80570b3a0dfc0d8800d0db65264081405781d2007400d80570602025404c40e9801603a40bf80cd08f1040e21e80990db60b5206bc0d700dd03a600581de80b34fac0b5401b80b2006a03ec37f0ab24a9400e806f00fa035e0e6804c80b3012424f819880370124c0a81c1003a4c9407092a5003601bc0328555029e0fbc03e401b8092066424c92a5302a007402c801b047e040400e801b028e01240cc8499090e56d202cc48700b2121c11f81012b6a051a02cc011021a01bc2e495b51ab9002e02c8011001610ec1c380d70c1a16641bf81b100922c8c489816b0d4603a207dc59d06fd036631e822281af21f4005405998be002e02c801103a20924070801d01ae1a14343806f00ca)))) (q (q (ReplayFast.packedGroup 6 0x361c07c8d96800706dc3f386010426007c2de802f000a001c18180a51aa200842cc8ab903c2000c06b87c70f921d1c3fa879b00d20dfc19d80490021001e00285810fce06dc10985bd0012001c00a80218b02090c05582571a920a74142829f1a22351c6ac812122fd0056002807f00de1f9c0db82130b7a078469494c91a11001e1e882e104a20da434a80aa800b06dc10982070fce06dc10f8213000a08c43a38601002a007c003807f004200940308036804b1f9c0db8213053a0a1401280291c823a3c01d8298805303d47234025804a03d471c81211c3100960ba81211d1d001e0db8581000d00162c081b7000a01fc003c0ab00c60762002c1b70426007c00282b901ea0c0a002c01f036e084c3008015004216040028e410216387a002c02f036e084c0d280f5011e41ac14f81b304ae1f0400180050fc201540038e8f0076009409094e52065008682e80f51c7d007e00f8021036e084c3008029002a418a014c021036e087c3f38213016e10ec2de8033014200a46f18f6f1aae090c001808080531f9c0db821302c5008605c90770066007c0108211041a019405c80291bfe3e742c0803901e652e47268fe900fe075c0554039817210ec2de80391ad500a6010801f0422083403280b900d636e40148d050102013c02992d71b8900a6010820d042202e40358db9003e00a4032406b8042007c108820d00ca02e4035807f00e61604055806303b2533c26040738042083405c8fb080d7008400f8211041a019405c85bd00d638ac079817b05b201ba035c021003e08441068065017206ec035829d053e01cc079817b098201ba039ce1b225e3952035c5810042007c108820d00ca02e412b8003010201ac68581091c4501ae05c85bd01e605ec035806e80cb02dc05c843b0b7a4374708821d00661604032825504ae394c00180f301020812032c1bb053a0a7c75b912f21f10086093802080730ef40d34021803e02e421d81f920c216e443d823e803f02e421d801f004200e40fc84030b72378201cc1270043007c2de838708760edc0d380b70172100c0108211041a38446dc8029a97237140eb806e804300cc00f80b9076e100c6f082171eda10ec0fc85bd070e069c039806f25ae1b2a00fc1b7043e084c30a4019814604da00ac0190b32035a008d2171ee5003e014806f001e5bdc05f81ee801f00a400a91c700220384107800f02f2080c0c6806f2dee070c4e2803908a20c1a00ac011002a0382008c01100de0d440148527006605ac096928b0ffa1ffc41c8827035e010c351860d26490056037816b025a00cc1a8928b0ffe209c06d8042802300a4037802116e64bdc04c800905ea2dcc00b852709d2007c00a8065049231fc1f08010802b026c00a8111024a0de204dc09b06e5007e5b980172382149c2748153003e33543a686d10d8a02d2063c599030a057409d409bb03e032436a86d10d8a096a048c5252a3a00242a0402982ce024403780eb005205ac09680c6805303ac094802902a6037a014c70501d6077409481670122008404d81db03be00a405181610e361c5c0a5926b007e009c65282a119e9058607580df841e412204dc06f0402019406f81a9031e007404d81610296429a0b0c16119da0e3a0d4c20100de019406f870503524d3438d803f21de0a6c1508eb28353052c107903e81bf01bc0d3805b003a131c06f9421035108061078d5083bb13bc0b5807100ba059c04880c783ba0d3cb8a8845104e210c41c84d90402011c387870b0c1a18d437886f30d461dfc06381768043008c01080e08053077c01480ba82cf0d44037879d03860bbc3fc9251233a0b740b3826f08fa088205dc1db0012028c05d4129841e3c2a008c12900210926b63801080b3016400840938126004208ec11d0021025604a801080fb01f400840d981b20042065c0cb0021012e025801084830974008414d829a00420efc1df00210006000801081cf039c00841db83b600420abc157002108f62cf8010840b0814008407b80f6004203bc077002106560ca8010841f083c00842318462004209cc139002108be1b28010844f08f400840b381660042060c0c10021087642c80108437089c008421991ae0042104c8cd0021080622f8010836f06dc00841ff841200420fed913002107e62d4801083df0af4008417782ee00420f5c9f5002107a6a92801083cf22bc0084027804e00420f2c2010021078e99f801083bb2c9c00841d1acea00420e6d7df0021071e0ff8010838b4c5c00841c183fa00420dec1e3002106c6b5c8010835f57dc00841a1ad5a00420cfc7b7002106660e6801083230704008418b836200420c2c1a1002106060cf801082fb06640084179aace00420b7cb29002105a60c5801082cf44a40084165a06a00420afcb8100210576a59801082934a5c00841438fda004209ad4a9002104c631b8010825b171c008412b8c720042078c66500210396309801081b7184400840d7a2ea0042069c453002102e63358010816f19a4008409f88ae0042048c463002102363368010810f19bc00840758ce20042036d1730021018e2e4801080bb171400840478ce60042021c675002100ce22d8010804300440db81c680370594008401587c21b1409280b48027131c63f8ce903d633ba008c011002a088c12f8013032208ca009c01b0026) (q (ReplayFast.packedGroup 6 0x4240bf400b804a3e7c0e48038800f0014005800701a607640d3400b803601bc0028191021a043c0e5800a809b01bc04c83290935001e00d806f02fa001400b819101c2001c04c86b1065200940b5834d00c6031408f982c800f006c0be81b70426005c13d800702ba434c7d1901f1c0e1624016400784f606dc037817d042600142bc803900c6001c0d34039a036380c7cf802d8106095a00dc005002e06dc07080110036087c09c8599005a026401c804d00060544832404d801e3be4180823a807300440708191002e001400d81b7043e04e42bc85990c1a10ec01c804500962114413816e8097147c007843b004201bc0098063238e050404a40458a3e003c0468873243a00848e382230dee071201cc02d036e087c0018038807b1abc01f40399bbe41c47b581e504aa390a016c1b70c1a1aec358816b004e10ec00a8003011a21a4439881f243a00ac1948308805710ec114951d01ba522ca17816d095e474c1194015801e08a4a8e84e10956053c00a40278d6205ac35d81b7043e0094001800f04521384255814b029e00b2012c025053e36dc7cf84031f35009601c83cc803700140db80e1046a006c015800f06520094004859902ba0002012c005004a03ec10a4025804a0404013402b846a006c01280e1002e1ac40b586bb000a0604008822901ba138404f802b095600ee91095a90a7500be0028017005e00e60a78214805f0a7c7d2402b836e00242cc815d00020a7c7d1402581c2005c358816b0d7606dc00891c7004a08a4025951d008a0024c0a80c6804b038400b86b102d6139c35d81b70c1a00441948091238e147c4e6822c803708d4002809900360094017802b0072029400780fd1e6900e60078005020a040401e402b805e08d404c801b001e0014015810501de05fa017c025036e00242cc815d20d1009611a81b70132006c00780af0162001421d802f0b3253fcc0a80c702ba038c1178025076a046c037402f8876034c015c00f01f6069a00cc0d3013e086c00c80dc8053051c0808fc48037006c0ae8599002e004418080e11df208ea00dc0e10a3e08d404b8005002e06dc3068011005200cc015801b10321034225838707e20fcc11980a3027610e40a0943d002a0dcc071823a803700cc00d402b806600ac40c886b011a018c037402b806607442068229070e3be2014c235012e06dc3068011016200a4c0a802b1032074477c82288057034c43581fd00dd00a6070851f000a00a40b6802a805306dc306823304360fcc2258819003721ac03a4005832207042c785fb0bfa17fc00d817d000a06f4049814d005100160e0801b02fa025c2fd856f0b1e16f400b81910c1a0384008800f0066147c021886b10e6206490e840d070e0014360802182d608ecc49951d01b900160029078803707042ff85fb0c0215bc2c78017032206dc0de814d0d82006c112820f004200a403d90291c2a0d0c7d990e10106163414f8256805305b409d402180de0024a3d813b00f6040a00dc191038218040de858f029a005c0db8011027206e400e87b10036379c10390091d26418c0418eef22925c2a00dc00f0ca608a200bc06f0022005c0e081bd0c0217ec67a90ff20560e3c7554017836e004401090f720f63fec11281d71f69004e007820901b9004600d8011002e164435182e7032a01b4037801326f616bc16181d90369006e35182e7002e16f4008816b0e1622244138591037a065403681c700de004c9bd85af058600a407080db010e010c21d801a8053004400b81ff0b22071c0c5805e803701ec7d88ff7022a07540798d7a802f005c00882e701c201bc0b5812d003600a404c802f04a6009a017c011002e01bc17386a30026006c01486e9013203840b5812d0e16222441381130a4a18cc1fe843b03a6157c023832900f900a6161804c804b0dec004863280371a8c17380e1002205ac037812d0e1622048ce8017067e0d3c97489010586006c0bb9529004306440e5401b8022533c0b5806f025a33bc08c401780221a8c1738013002207640a9805880270384037816b025a1c2c06d8033251e010a008c0110e361c5425e40118e361c74017801100ce004a008c09901c2009438d871d002e5144008801b0166030414e82870072036cb699090803714f48e3801a802f00bc07080250e2a1c6c38e86d70076057404c80bd0e36005c2518021004e00a40d3816d065203741138232802f005c38a871d093a06ac266403b813202f4070803b0012492c0138329244a037406c809f21d900ee070950909461414287802700521de419480dd01b2091c03781eb03f500e67d58fb301e23ec2017c0390dae009401796870e2a1c6c38e80e1013201bc4d0803b0c1a05a40c8815d01ae5314091832901ba088c28f809f03d225f4074823302b205ccb9f403b80de0264070803b065256d4091403b81ba147c06d815f03d207c201cc0252d0e1c6ca28801101c20264037843d2da204f409180db1f620a7475d402fad0e32cc1878ca5053a0262012c71b0e3a44bc012814f0025009638d871d1b6a0092014c01500ed0096ada806f029e0132010c0db015100560ef80ba8023165c06b400782123cd2002c00f01b1000e0db87e704263dcc0db821f0006084c00f8ddd000a33f40858d96800b06dc1098003043e007c6ee80091bb60eec0f0973b00a2) (ReplayFast.packedGroup 5 0x121c037851f001a07a410782270466028c0b68192801b01bc11f823701160104a5a95b50051002e03787b104820472001c0e100020044001800782d60384002c06f025a04fa001c70501b606ec194803e800303840db8017000a00042cd82250006002cae08006801700040db8225000a05ac0a4806e800f01bc00382a9028a02642b1832905c20c741844007860202641948321051e0c2a001c0010b3606dc00e82250022000c11495c10ca5000e00081b7003a166c00280112b82057425587b1098a038c0b5816900ba036487a4001800a005c0c08191036e001c31a8003001600242cc80d70c0200341ce800102fa004c00c400d836e002c2cc80d70c0200240018005002e004400d800d01963dac83280c7053e08bcbfb80988037002c2cc80d70c0206dc00380090006001400b819102fa083c00d829f0031006e7ad824b1c5203dc7664019841e01bc31a858b003237440cd80f30346340c0ea8dc28033095412b8083043203cc0d1805680270f3414695a90645002e0058003000a41ca005c00b02fa06dc1098003000a005c0c080e100221aec358802502d6005400c400b82fa06dc1098017000a000c00d800b000e0644009401b8b1616247cd401380263e6c6fe802d202d004e00d8db71eb6020c018801322a202b200dc0370f821f4481280138bf2091412581ed0106362c0d18dc28017000c0038017036e18340708011001e00cc28f81ad037e010c435887323b6487401080132a3a471c11482230d6e1aa435d81310256079c3d987f30415000e00180e702d5000e00183010131000e00380b7000a005c0c080e100221aec358816b00161664001801500320bac151828d062256a418d4019803607ca00ac0e1002200aa001c00b0b32038400b86b102d61aec00281b7002206640018015004d002e07080170d6205ac35d8007016e00140c0801101ae18040058019003607cc015c3290452138401d87b0803706dc358816b0d76005413d829f054605c4ad487b1064208a4086804c8033001c05b800b01ae18042f9801701c21aac2d2857d000a006414f82a3042a053c1884019836e18347b48f991eb21e941be819d01061f52005c017030206dc004800b05d60a841448e752b523de2005c29f0535001e003859902ba006c0028191039601bc1078b870212041a003c01701c20044003800f006605bc28f8873243a0084382803f002203843068017000e05bc439921d001600cc28f800f00421aec114802f0f61002e019804b0089001e00d817d036e084c00280170c1a03840088007001610ec03a886910e6207c90e802b0d7600f2005c06f0032002c03181a701e6))) (q (ReplayFast.packedGroup 4 0x1d1c00884e90226001c06a854303c6074c1194011a5ba002c3a38011031a001a008c03301ce050a005c76b01b2038400080db0e5e002c96e96931152209c0b781130022076401a815502b609d40768049014d004608980d305560684119816b03a64b7a005c0e10e5e1dac06e8247000663ec005893f3169002e0ec800a801b037404f85130361002e062816d03f6031c0af400781c247040b54005a22e07640698f0b021a3cd2001c16b00061d1c00280db215a06f4037812d215100160b582f101ba05ac04f851f01b6624c422882700de04b402140038e8e0006001806f0002038400894cb038607d47fd87491fed000e0018005000200cc0708011000e0004070822b09250016001813300220384000800500de004c001813f303e018c005800d0012045c02d801f01fe0272006c0e50112021445b9528800b00040708011000a05aa005c0e1046e065c00f80078012045a001c06f0002004400383010022038400080130006036c0dd81570132003400b8229090e002cae0855d002a0834ada84d2802f026406d933c801b0004070800301b606ec008806f001a123c00b830101321aec7d790f103c20a746bc814f1d71005e06d816b047604b48784013818a018c09f400d800608a4008800101c2036c0dd951d0482138406e809f0016) (q (ReplayFast.packedGroup 3 0x1f40e6400981ba027c2898009000e461c111400982d613640044005800e088c450800101ba001c1118239000a03440678635084e002c038800d0df6426c061848b00f20f14097818e801b027c289816b0006624c070884503ee209c2de80468017144c0f5806e800b001c11180dd000a4d4c0054009b126210c41c819f00dd0016003822301c25da4001400187420374104883f103e0004119807d2689000600880a3001a037404f81891e6a0024000800480230374104883f103e132c0038223047a08cc1af9225085e061a004c0070446008c4f7800927ce08a2006c0dd0017144c0b5816500dd001e006800b0a4e) (ReplayFast.packedGroup 2 0x1031205fc8f180cd00f604d47a04001801e001c11191e3031a001c11180dd013e0004002800901c2000c37d800d00164e343508228801b001411980dd00fa47a2005c0db046603744208819039e0e1c4228827000e088c00180c50016064c1b981db01ea042c0c1400b8b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38304 : (runProg 6 (evenMask 217) (s38304,get4 s38304 0) p38304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h38 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7569 u24 24),(R u1 Z3 1)⟩,⟨Z1104,Z4724,Z1104,Z1104⟩,⟨(R u38 Z1955 38),Z5770,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u113 Z2714 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3858,(R (R Z7696 u64 64) u128 128),(R u1 Z199 1)⟩,⟨Z1310,Z4895,Z1310,Z1310⟩,⟨Z2100,Z6034,Z2100,Z2100⟩,⟨Z2878,Z7210,Z2878,Z2878⟩⟩,⟨⟨Z392,(R Z4176 u78 78),Z392,Z392⟩,⟨(R u76 Z1455 76),(R Z5182 u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2314 109),Z6724,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),(R (R Z7337 u16 16) u24 24),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),Z4575,(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5471,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6885 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3263 u111 111),Z7445,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R (R Z7622 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1132,(R Z4767 u78 78),Z1132,Z1132⟩,⟨Z2022,Z5786,Z2022,Z2022⟩,⟨Z2771,(R Z7062 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z258,Z3880,Z7743,Z258⟩,⟨Z1326,(R (R Z5084 u78 78) u84 84),Z1326,Z1326⟩,⟨Z2200,Z6218,Z2200,Z2200⟩,⟨Z2942,Z7255,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5322 u84 84),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z6774 u16 16),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R Z3099 u128 128),(R Z7368 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4608,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z5501,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z6926 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,Z7475,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7647 u24 24),(R u65 Z66 65)⟩,⟨(R u23 Z1159 23),Z4812,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u38 Z2052 38),Z5840,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R u23 Z2802 23),(R Z7112 u24 24),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u23 Z303 23),Z4031,(R (R Z7790 u64 64) u128 128),(R u23 Z303 23)⟩,⟨Z1347,(R Z5120 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2226 107),(R Z6462 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2971,(R Z7293 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z505,Z4360,Z505,Z505⟩,⟨(R u93 Z1547 93),(R Z5378 u84 84),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2482 u111 111) u128 128),Z6811,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z934,Z4672,Z934,Z934⟩,⟨Z1859,Z5622,Z1859,Z1859⟩,⟨Z2637,Z6950,Z2637,Z2637⟩,⟨Z3488,(R Z7505 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3813,(R Z7669 u24 24),(R Z139 u75 75)⟩,⟨Z1247,Z4870,Z1247,Z1247⟩,⟨Z2068,Z5858,Z2068,Z2068⟩,⟨(R Z2839 u87 87),(R Z7177 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4138 u78 78),(R (R Z7831 u64 64) u128 128),(R Z375 u16 16)⟩,⟨(R u27 Z1383 27),(R Z5159 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2271 107),(R (R Z6599 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2991,(R Z7315 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4553,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨Z1625,(R Z5413 u84 84),Z1625,Z1625⟩,⟨(R u113 Z2510 113),Z6839,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3206 u128 128),(R Z7423 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1005,Z4701,Z1005,Z1005⟩,⟨Z1881,Z5646,Z1881,Z1881⟩,⟨Z2666,(R Z6978 u24 24),Z2666,Z2666⟩,⟨Z3553,Z7534,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R u38 Z1964 38),Z5774,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2726 113),Z7025,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3862,(R (R Z7704 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1314,Z4899,Z1314,Z1314⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6058,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2887 u128 128),(R Z7228 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z396,(R Z4184 u78 78),Z396,Z396⟩,⟨(R u93 Z1494 93),(R Z5186 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z6736 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3073 u64 64),(R (R Z7341 u16 16) u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4581,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u38 Z1742 38),Z5477,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2530 49),Z6892,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3323,(R (R Z7452 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R (R Z7631 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1136,(R Z4793 u84 84),Z1136,Z1136⟩,⟨Z2034,Z5797,Z2034,Z2034⟩,⟨(R Z2781 u102 102),Z7077,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z3884,(R (R Z7762 u64 64) u128 128),(R u38 Z263 38)⟩,⟨Z1335,(R Z5089 u78 78),Z1335,Z1335⟩,⟨Z2204,(R Z6258 u16 16),Z2204,Z2204⟩,⟨Z2952,Z7260,Z2952,Z2952⟩⟩,⟨⟨Z476,(R Z4302 u84 84),Z476,Z476⟩,⟨Z1532,(R Z5326 u84 84),Z1532,Z1532⟩,⟨(R u109 Z2361 109),(R Z6781 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3103 u128 128),(R Z7378 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z883,Z4618,Z883,Z883⟩,⟨(R u107 Z1819 107),Z5506,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z6930 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,Z7480,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u23 Z1163 23),Z4834,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2056,Z5844,Z2056,Z2056⟩,⟨Z2815,Z7128,Z2815,Z2815⟩⟩,⟨⟨Z330,Z4036,(R (R Z7796 u64 64) u128 128),Z330⟩,⟨Z1351,(R Z5124 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2233 107),(R Z6486 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2976,(R Z7297 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z602 76),Z4430,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1554 93),(R Z5388 u84 84),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6819 u24 24),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨Z3176,Z7401,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z4686,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1866,Z5633,Z1866,Z1866⟩,⟨Z2647,(R (R Z6958 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3495,(R Z7509 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3826,(R Z7675 u24 24),Z164⟩,⟨(R Z1251 u87 87),Z4883,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2082,Z5862,Z2082,Z2082⟩,⟨Z2846,(R Z7186 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z380,(R Z4151 u78 78),Z7837,Z380⟩,⟨(R u27 Z1414 27),(R Z5163 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6650 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2995,(R (R Z7320 u16 16) u24 24),Z2995,Z2995⟩⟩,⟨⟨(R (R Z639 u15 15) u29 29),Z4562,(R (R Z639 u15 15) u29 29),(R (R Z639 u15 15) u29 29)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5417 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3210 u128 128),(R Z7428 u24 24),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z1014 u24 24),Z4706,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1886,Z5650,Z1886,Z1886⟩,⟨(R Z2676 u84 84),(R (R Z6991 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3561,Z7548,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,Z7599,(R u65 Z23 65)⟩,⟨Z1124,(R Z4758 u78 78),Z1124,Z1124⟩,⟨(R u38 Z1968 38),Z5778,(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u38 Z2748 38),Z7031,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R (R Z7729 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1318,Z4903,Z1318,Z1318⟩,⟨Z2175,Z6078,Z2175,Z2175⟩,⟨(R Z2891 u128 128),(R Z7234 u24 24),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z400,(R Z4254 u84 84),Z400,Z400⟩,⟨(R u93 Z1501 93),(R Z5190 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2330 45),(R Z6752 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z813 79),Z4585,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R Z6917 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,Z7457,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R Z7635 u24 24),(R u1 Z42 1)⟩,⟨Z1140,(R Z4797 u84 84),Z1140,Z1140⟩,⟨(R Z2043 u111 111),Z5803,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2785 u102 102),Z7098,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z285,(R Z3978 u78 78),(R (R Z7775 u64 64) u128 128),Z285⟩,⟨Z1339,(R Z5096 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2213 43),(R Z6302 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2959,(R (R Z7277 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z484,(R Z4306 u84 84),Z484,Z484⟩,⟨Z1536,(R Z5348 u84 84),Z1536,Z1536⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6792 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3117 45),(R Z7384 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z907,Z4655,Z907,Z907⟩,⟨Z1837,Z5610,Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z6934 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3418,(R (R Z7485 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R Z7655 u24 24),(R u1 Z89 1)⟩,⟨(R (R u23 Z1169 23) u24 24),Z4859,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨(R u38 Z2060 38),Z5848,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2821,Z7163,Z2821,Z2821⟩⟩,⟨⟨(R u79 Z344 79),Z4046,(R (R Z7817 u64 64) u128 128),(R u79 Z344 79)⟩,⟨Z1356,(R Z5150 u78 78),Z1356,Z1356⟩,⟨(R u43 Z2243 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2983,(R Z7304 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z607 76),Z4449,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z5403 u84 84),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2496 49),(R Z6823 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3182 u64 64),Z7408,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4693,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1873,Z5638,Z1873,Z1873⟩,⟨Z2651,Z6966,Z2651,Z2651⟩,⟨Z3517,Z7522,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3830,(R Z7679 u24 24),(R u76 Z172 76)⟩,⟨(R Z1279 u29 29),Z4887,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2092,Z5866,Z2092,Z2092⟩,⟨(R (R Z2864 u24 24) u64 64),Z7192,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z384,(R Z4164 u78 78),Z7844,Z384⟩,⟨(R u27 Z1420 27),(R Z5174 u78 78),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2299 45),Z6694,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R Z7325 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z692 u16 16),Z4567,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1653,Z5441,Z1653,Z1653⟩,⟨(R u113 Z2518 113),Z6874,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3235 u64 64),(R Z7432 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4712,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1890,Z5755,Z1890,Z1890⟩,⟨(R Z2680 u84 84),Z7003,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3578,Z7558,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R (R Z7617 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1128,(R Z4763 u78 78),Z1128,Z1128⟩,⟨Z2017,Z5782,Z2017,Z2017⟩,⟨Z2756,(R Z7041 u24 24),Z2756,Z2756⟩⟩,⟨⟨Z249,Z3876,Z7736,Z249⟩,⟨Z1322,(R (R Z5079 u78 78) u84 84),Z1322,Z1322⟩,⟨Z2196,(R Z6122 u24 24),Z2196,Z2196⟩,⟨(R u113 Z2921 113),Z7246,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z405,(R Z4288 u84 84),Z405,Z405⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5317 u84 84),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6766 u16 16),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3092,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z823,Z4596,Z823,Z823⟩,⟨(R Z1779 u102 102),Z5497,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2554 113),(R Z6921 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R (R (R Z7642 u24 24) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1144,Z4807,Z1144,Z1144⟩,⟨(R Z2048 u111 111),Z5810,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2792,(R Z7107 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4010,Z7782,(R (R Z297 u78 78) u102 102)⟩,⟨Z1343,(R Z5100 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2222 43),(R Z6402 u24 24),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2964,Z7288,Z2964,Z2964⟩⟩,⟨⟨Z495,Z4330,Z495,Z495⟩,⟨(R Z1540 u29 29),(R Z5373 u84 84),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6797,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R Z7389 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z930 u84 84),Z4665,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1850,Z5614,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6942,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3454,Z7496,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R Z7665 u24 24),(R u65 Z118 65)⟩,⟨(R u23 Z1174 23),Z4864,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u38 Z2064 38),Z5854,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R Z2835 u87 87),(R Z7173 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z357,(R Z4129 u78 78),Z7825,Z357⟩,⟨(R u27 Z1362 27),(R Z5154 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2248 43),Z6586,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2987,(R Z7310 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z611 76),Z4458,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 (R u79 Z1601 79) 93),(R Z5409 u84 84),(R u93 (R u79 Z1601 79) 93),(R u93 (R u79 Z1601 79) 93)⟩,⟨(R u113 Z2506 113),(R Z6827 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3202,Z7417,Z3202,Z3202⟩⟩,⟨⟨Z998,Z4697,Z998,Z998⟩,⟨Z1877,Z5642,Z1877,Z1877⟩,⟨Z2659,(R Z6973 u24 24),Z2659,Z2659⟩,⟨Z3539,Z7528,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3843,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u76 Z182 76)⟩,⟨(R Z1304 u91 91),Z4891,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2096 u102 102),Z5870,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2869,Z7200,Z2869,Z2869⟩⟩,⟨⟨Z388,(R Z4170 u78 78),Z7849,Z388⟩,⟨Z1428,(R Z5178 u78 78),Z1428,Z1428⟩,⟨(R u45 Z2309 45),Z6716,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3028 107),(R Z7330 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z696,Z4571,Z696,Z696⟩,⟨Z1668,Z5467,Z1668,Z1668⟩,⟨Z2522,Z6879,Z2522,Z2522⟩,⟨(R (R Z3258 u111 111) u128 128),Z7438,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z1100,Z4720,Z1100,Z1100⟩,⟨(R u109 Z1931 109),Z5759,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3614,(R (R Z7565 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R Z7573 u24 24),(R u1 Z8 1)⟩,⟨Z1105,Z4726,Z1105,Z1105⟩,⟨(R u38 Z1956 38),Z5771,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u113 Z2718 113),Z7022,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3859,Z7699,(R u1 Z200 1)⟩,⟨Z1311,Z4896,Z1311,Z1311⟩,⟨(R Z2101 u102 102),(R Z6038 u16 16),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2879,(R (R Z7214 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z393,(R Z4178 u78 78),Z393,Z393⟩,⟨(R u76 Z1458 76),(R Z5183 u78 78),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2315 109),Z6726,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u91 91),(R (R Z7338 u16 16) u24 24),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z4576,(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5472,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),Z6886,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,Z7449,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7623,(R u65 Z32 65)⟩,⟨Z1133,(R Z4784 u84 84),Z1133,Z1133⟩,⟨Z2026,Z5787,Z2026,Z2026⟩,⟨Z2773,(R Z7064 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u38 Z260 38),Z3881,(R (R Z7747 u64 64) u128 128),(R u38 Z260 38)⟩,⟨Z1327,(R (R Z5085 u78 78) u84 84),Z1327,Z1327⟩,⟨Z2201,Z6226,Z2201,Z2201⟩,⟨Z2946,(R (R Z7256 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),(R Z4298 u84 84),(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨Z1519,(R Z5323 u84 84),Z1519,Z1519⟩,⟨(R u45 Z2339 45),(R Z6777 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4612,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),Z5502,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z6927 u16 16),Z2575,Z2575⟩,⟨Z3378,Z7476,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R Z7648 u24 24),(R u65 Z67 65)⟩,⟨(R u23 Z1160 23),Z4828,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u38 Z2053 38),Z5841,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u23 Z2805 23),(R Z7113 u24 24),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u23 Z306 23),Z4032,Z7792,(R u23 Z306 23)⟩,⟨Z1348,(R Z5121 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2228 107),(R Z6466 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2972,(R Z7294 u16 16),Z2972,Z2972⟩⟩,⟨⟨(R Z510 u78 78),Z4362,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1549 93),(R Z5379 u84 84),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2483 u111 111),Z6813,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z4674,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1862,Z5623,Z1862,Z1862⟩,⟨Z2643,Z6954,Z2643,Z2643⟩,⟨Z3489,(R Z7506 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R (R (R Z7672 u24 24) u64 64) u128 128),Z141⟩,⟨(R (R Z1248 u84 84) u87 87),Z4873,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2069,Z5859,Z2069,Z2069⟩,⟨Z2840,(R Z7178 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4140 u78 78),(R (R Z7832 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1384 27),(R Z5160 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6630,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2992,(R Z7316 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z4554,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨Z1626,(R Z5414 u84 84),Z1626,Z1626⟩,⟨(R u113 Z2511 113),Z6849,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3207 u128 128),(R Z7424 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1009,Z4703,Z1009,Z1009⟩,⟨Z1882,Z5647,Z1882,Z1882⟩,⟨Z2668,(R Z6979 u24 24),Z2668,Z2668⟩,⟨Z3557,Z7535,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R (R Z7587 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1115,(R (R Z4752 u78 78) u84 84),Z1115,Z1115⟩,⟨(R u38 Z1965 38),Z5775,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2731,(R (R Z7026 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R (R Z7717 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1315,Z4900,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6062,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),(R Z7229 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z397,(R Z4186 u78 78),Z397,Z397⟩,⟨(R u93 Z1496 93),(R Z5187 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6744,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z809 76) 79),Z4582,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨(R u38 Z1748 38),Z5478,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u49 Z2531 49),Z6896,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3324,Z7454,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R (R Z7632 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1137,(R Z4794 u84 84),Z1137,Z1137⟩,⟨Z2035,Z5798,Z2035,Z2035⟩,⟨Z2782,Z7078,Z2782,Z2782⟩⟩,⟨⟨(R u38 Z267 38),Z3885,Z7764,(R u38 Z267 38)⟩,⟨Z1336,(R Z5092 u78 78),Z1336,Z1336⟩,⟨Z2205,(R Z6266 u16 16),Z2205,Z2205⟩,⟨Z2953,Z7263,Z2953,Z2953⟩⟩,⟨⟨Z477,(R Z4303 u84 84),Z477,Z477⟩,⟨Z1533,(R Z5342 u84 84),Z1533,Z1533⟩,⟨(R (R Z2381 u78 78) u102 102),Z6784,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3104 u128 128),(R Z7379 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z894,Z4620,Z894,Z894⟩,⟨(R u107 Z1827 107),Z5507,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3397,(R (R Z7482 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R Z7652 u24 24),(R u65 Z71 65)⟩,⟨(R u23 Z1164 23),Z4835,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2057,Z5845,Z2057,Z2057⟩,⟨Z2816,(R (R Z7144 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u79 Z331 79),Z4040,Z7800,(R u79 Z331 79)⟩,⟨Z1352,(R Z5125 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2238 107),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,(R Z7298 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z603 76),Z4432,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1563,(R Z5397 u84 84),Z1563,Z1563⟩,⟨(R u49 Z2490 49),(R Z6820 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3179 u64 64),Z7402,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z4688,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1867,Z5635,Z1867,Z1867⟩,⟨Z2648,(R Z6959 u24 24),Z2648,Z2648⟩,⟨Z3496,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3827,(R Z7676 u24 24),(R Z165 u12 12)⟩,⟨(R (R Z1252 u84 84) u87 87),Z4884,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨Z2852,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z381,(R Z4152 u78 78),(R (R Z7839 u64 64) u128 128),Z381⟩,⟨(R u27 Z1415 27),(R Z5164 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2276 107),Z6658,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2996,(R Z7321 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z677,Z4564,Z677,Z677⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5433,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6865,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3211,(R Z7429 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z1042,Z4707,Z1042,Z1042⟩,⟨Z1887,Z5651,Z1887,Z1887⟩,⟨(R Z2677 u84 84),Z6992,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3570,Z7552,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,Z7601,(R u65 Z24 65)⟩,⟨Z1125,(R Z4759 u78 78),Z1125,Z1125⟩,⟨(R u38 Z1969 38),Z5779,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2749,(R (R Z7033 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R (R Z7731 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1319,(R (R Z5073 u78 78) u84 84),Z1319,Z1319⟩,⟨Z2176,Z6086,Z2176,Z2176⟩,⟨(R Z2892 u128 128),(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z401,(R Z4256 u84 84),Z401,Z401⟩,⟨(R u93 Z1503 93),(R Z5191 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z6763 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3080,(R Z7353 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z820 76),Z4586,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1772,Z5492,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R Z6918 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,Z7459,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R Z7637 u24 24),(R u1 Z43 1)⟩,⟨Z1141,(R Z4798 u84 84),Z1141,Z1141⟩,⟨(R Z2044 u111 111),Z5805,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2786 u102 102),Z7101,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z294 u78 78),(R Z3979 u78 78),Z7776,(R Z294 u78 78)⟩,⟨Z1340,(R Z5097 u78 78),Z1340,Z1340⟩,⟨(R u43 Z2214 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2960,(R (R Z7282 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R Z485 u12 12),(R Z4307 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1537,(R Z5349 u84 84),Z1537,Z1537⟩,⟨Z2435,Z6793,Z2435,Z2435⟩,⟨(R u45 Z3119 45),(R Z7385 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z908,Z4656,Z908,Z908⟩,⟨Z1841,Z5611,Z1841,Z1841⟩,⟨(R u113 Z2613 113),Z6937,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3447,(R (R Z7487 u64 64) u128 128),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7656 u24 24),(R u1 Z91 1)⟩,⟨(R (R u23 Z1170 23) u24 24),Z4861,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u38 Z2061 38),Z5849,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2827,Z7167,Z2827,Z2827⟩⟩,⟨⟨(R Z349 u87 87),Z4048,Z7820,(R Z349 u87 87)⟩,⟨Z1357,(R Z5151 u78 78),Z1357,Z1357⟩,⟨(R u43 Z2244 43),Z6554,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2984,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z608 76),Z4451,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u27 Z1579 27),(R Z5405 u84 84),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2499 49),(R Z6824 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3184 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z991,Z4694,Z991,Z991⟩,⟨Z1874,Z5639,Z1874,Z1874⟩,⟨Z2652,Z6967,Z2652,Z2652⟩,⟨Z3521,Z7523,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z174,Z3831,(R (R (R Z7681 u24 24) u64 64) u128 128),Z174⟩,⟨(R u93 Z1286 93),Z4888,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2093,Z5867,Z2093,Z2093⟩,⟨(R (R Z2865 u24 24) u64 64),Z7193,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z385,(R Z4166 u78 78),(R (R Z7845 u64 64) u128 128),Z385⟩,⟨(R u27 Z1422 27),(R Z5175 u78 78),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u45 Z2300 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3005 43),(R Z7326 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z693 u16 16),Z4568,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1659,Z5442,Z1659,Z1659⟩,⟨(R u113 Z2519 113),Z6875,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3236 u64 64),(R (R (R Z7433 u24 24) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u93 Z1088 93),Z4714,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5756,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2681,Z7004,Z2681,Z2681⟩,⟨Z3598,(R (R Z7560 u64 64) u128 128),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7618,(R u65 Z28 65)⟩,⟨Z1129,(R Z4764 u78 78),Z1129,Z1129⟩,⟨Z2018,Z5783,Z2018,Z2018⟩,⟨Z2762,Z7049,Z2762,Z2762⟩⟩,⟨⟨(R u38 Z251 38),Z3877,Z7737,(R u38 Z251 38)⟩,⟨Z1323,(R (R Z5081 u78 78) u84 84),Z1323,Z1323⟩,⟨Z2197,(R Z6186 u24 24),Z2197,Z2197⟩,⟨(R u113 Z2924 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4293 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z5318 u84 84),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2335 45),(R (R Z6767 u16 16) u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3093,(R Z7363 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4601,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1780 u102 102),Z5498,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2555 113),(R Z6923 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,Z7469,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7643 u24 24),(R u65 Z63 65)⟩,⟨Z1145,Z4808,Z1145,Z1145⟩,⟨Z2049,Z5816,Z2049,Z2049⟩,⟨Z2795,(R Z7108 u24 24),Z2795,Z2795⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4011,Z7783,(R (R Z298 u78 78) u102 102)⟩,⟨Z1344,(R Z5101 u78 78),Z1344,Z1344⟩,⟨(R u43 Z2223 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2965,(R (R Z7289 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z499 76),Z4332,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1541 u29 29),(R Z5375 u84 84),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6802,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z931 u84 84),Z4666,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1853,Z5615,Z1853,Z1853⟩,⟨Z2626,(R (R Z6945 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3455,(R Z7502 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R (R (R Z7666 u24 24) u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1241,Z4865,Z1241,Z1241⟩,⟨(R u38 Z2065 38),Z5855,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R Z2836 u87 87),(R Z7174 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z360,(R Z4130 u78 78),(R (R Z7826 u64 64) u128 128),Z360⟩,⟨(R u27 Z1365 27),(R Z5155 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2250 43),Z6594,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2988,(R Z7311 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4459,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u93 Z1602 93),(R Z5410 u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3203,Z7418,Z3203,Z3203⟩⟩,⟨⟨Z999,Z4698,Z999,Z999⟩,⟨Z1878,Z5643,Z1878,Z1878⟩,⟨Z2660,(R Z6975 u24 24),Z2660,Z2660⟩,⟨Z3540,(R (R Z7530 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3847,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u76 Z185 76)⟩,⟨Z1307,Z4892,Z1307,Z1307⟩,⟨(R Z2097 u102 102),Z5871,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2870,(R (R Z7201 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z389,(R Z4171 u78 78),(R (R Z7850 u64 64) u128 128),Z389⟩,⟨Z1431,(R Z5179 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2310 45),Z6718,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3031 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z697 u16 16),Z4572,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1678,Z5468,Z1678,Z1678⟩,⟨(R u49 Z2523 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7442,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z1101,Z4721,Z1101,Z1101⟩,⟨(R Z1939 u102 102),Z5760,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2708 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,(R (R Z7566 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7574 u24 24),(R u1 Z12 1)⟩,⟨Z1112,Z4728,Z1112,Z1112⟩,⟨(R u38 Z1959 38),Z5772,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u113 Z2719 113),Z7023,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,Z7700,(R u1 Z206 1)⟩,⟨Z1312,Z4897,Z1312,Z1312⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6046,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,(R Z7215 u24 24),Z2882,Z2882⟩⟩,⟨⟨Z394,(R Z4180 u78 78),Z394,Z394⟩,⟨(R (R Z1461 u84 84) u91 91),(R Z5184 u78 78),(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R u109 Z2316 109),Z6727,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R (R Z7339 u16 16) u24 24),Z3052,Z3052⟩⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),Z4578,(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5474,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z6888,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3319,Z7450,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R Z7626 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1134,(R Z4786 u84 84),Z1134,Z1134⟩,⟨Z2029,Z5788,Z2029,Z2029⟩,⟨Z2775,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z261,Z3882,(R (R Z7753 u64 64) u128 128),Z261⟩,⟨Z1333,(R (R Z5086 u78 78) u84 84),Z1333,Z1333⟩,⟨Z2202,(R (R Z6230 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2947,Z7257,Z2947,Z2947⟩⟩,⟨⟨Z459,(R Z4300 u84 84),Z459,Z459⟩,⟨Z1530,(R Z5324 u84 84),Z1530,Z1530⟩,⟨(R u109 Z2356 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3101 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4614,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),Z5503,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R Z6928 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3392,(R (R Z7478 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7649 u24 24),(R u65 Z68 65)⟩,⟨(R u23 Z1161 23),Z4832,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2054,Z5842,Z2054,Z2054⟩,⟨(R u23 Z2807 23),(R Z7115 u24 24),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u23 Z310 23),Z4033,(R (R Z7793 u64 64) u128 128),(R u23 Z310 23)⟩,⟨Z1349,(R Z5122 u78 78),Z1349,Z1349⟩,⟨(R u107 Z2229 107),(R Z6478 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2973,(R (R Z7295 u16 16) u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4364,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1550 93),(R Z5380 u84 84),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R Z6817 u64 64) u128 128),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7398,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z4676,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1863,Z5624,Z1863,Z1863⟩,⟨Z2645,Z6955,Z2645,Z2645⟩,⟨Z3491,(R Z7507 u24 24),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3818,(R Z7673 u24 24),Z160⟩,⟨(R (R Z1249 u84 84) u87 87),Z4874,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2080,Z5860,Z2080,Z2080⟩,⟨Z2841,(R Z7179 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4149 u78 78),Z7833,(R (R Z378 u16 16) u24 24)⟩,⟨(R u27 Z1385 27),(R Z5161 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2273 107),Z6638,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2993,(R Z7317 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u45 Z625 45),Z4555,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5415 u84 84),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3208 u128 128),(R Z7425 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z1010 u24 24),Z4704,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1884,Z5648,Z1884,Z1884⟩,⟨Z2671,(R Z6980 u24 24),Z2671,Z2671⟩,⟨Z3559,Z7536,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7596 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1122,(R Z4753 u78 78),Z1122,Z1122⟩,⟨(R u38 Z1966 38),Z5776,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2734,Z7027,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R (R Z7722 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1316,Z4901,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6066,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,(R Z7230 u24 24),Z2889,Z2889⟩⟩,⟨⟨Z398,(R Z4188 u78 78),Z398,Z398⟩,⟨(R u93 Z1497 93),(R Z5188 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6748 u16 16),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z3075 u64 64),(R Z7343 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z810 76) 79),Z4583,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u38 Z1749 38),Z5479,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u49 Z2532 49),(R Z6901 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,Z7455,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7633 u24 24),(R u1 Z40 1)⟩,⟨Z1138,(R Z4795 u84 84),Z1138,Z1138⟩,⟨Z2038,Z5801,Z2038,Z2038⟩,⟨(R Z2783 u102 102),(R (R Z7081 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z268,Z3886,(R (R Z7765 u64 64) u128 128),Z268⟩,⟨Z1337,(R Z5093 u78 78),Z1337,Z1337⟩,⟨Z2206,(R Z6278 u16 16),Z2206,Z2206⟩,⟨Z2956,(R (R Z7264 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z478,(R Z4304 u84 84),Z478,Z478⟩,⟨Z1534,(R Z5346 u84 84),Z1534,Z1534⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6789,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3105,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z904,Z4652,Z904,Z904⟩,⟨(R u107 Z1828 107),Z5508,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6932,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3399,Z7483,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3765,(R Z7653 u24 24),Z87⟩,⟨(R u23 Z1166 23),Z4836,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2058,Z5846,Z2058,Z2058⟩,⟨Z2818,Z7154,Z2818,Z2818⟩⟩,⟨⟨(R u79 Z335 79),Z4042,(R (R Z7807 u64 64) u128 128),(R u79 Z335 79)⟩,⟨Z1353,(R Z5126 u78 78),Z1353,Z1353⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),Z6506,(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨Z2979,(R Z7302 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z604 76),Z4444,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1571 u78 78),(R Z5399 u84 84),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2491 49),(R Z6821 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3180 u64 64),Z7405,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4690,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1869,Z5636,Z1869,Z1869⟩,⟨Z2649,Z6962,Z2649,Z2649⟩,⟨Z3510,Z7517,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3828,(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z166 u12 12)⟩,⟨(R Z1253 u84 84),Z4885,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2084,Z5864,Z2084,Z2084⟩,⟨(R Z2861 u64 64),(R Z7190 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z382,(R Z4154 u78 78),(R (R Z7841 u64 64) u128 128),Z382⟩,⟨(R u27 Z1417 27),(R Z5172 u78 78),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6670 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2997,(R Z7322 u16 16),Z2997,Z2997⟩⟩,⟨⟨Z679,Z4565,Z679,Z679⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5438,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3232 u64 64),(R Z7430 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1067 u29 29),Z4708,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1888,Z5652,Z1888,Z1888⟩,⟨(R Z2678 u84 84),(R (R Z7000 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3572,Z7554,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R (R Z7604 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1126,(R Z4761 u78 78),Z1126,Z1126⟩,⟨Z1996,Z5780,Z1996,Z1996⟩,⟨(R u38 Z2750 38),(R (R Z7035 u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R Z244 u77 77),Z3874,(R (R Z7732 u64 64) u128 128),(R Z244 u77 77)⟩,⟨Z1320,(R (R Z5075 u78 78) u84 84),Z1320,Z1320⟩,⟨Z2177,Z6094,Z2177,Z2177⟩,⟨Z2893,Z7238,Z2893,Z2893⟩⟩,⟨⟨Z402,(R Z4262 u84 84),Z402,Z402⟩,⟨(R u93 Z1507 93),(R Z5192 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2332 45),(R Z6764 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3082,(R Z7357 u16 16),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z821 76),Z4587,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1773,Z5493,Z1773,Z1773⟩,⟨(R u113 Z2552 113),(R Z6919 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R (R Z7460 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7639 u24 24),(R u1 Z44 1)⟩,⟨Z1142,Z4803,Z1142,Z1142⟩,⟨(R Z2046 u111 111),Z5806,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2787,Z7102,Z2787,Z2787⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z3980 u78 78),Z7777,(R (R Z295 u78 78) u102 102)⟩,⟨Z1341,(R Z5098 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2217 43),(R Z6354 u24 24),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2962,(R (R Z7286 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z488 76),(R Z4310 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1538,(R Z5350 u84 84),Z1538,Z1538⟩,⟨(R Z2456 u64 64),(R Z6794 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3134 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z926,Z4660,Z926,Z926⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6940,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3451,(R (R Z7488 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R Z7657 u24 24),(R u65 Z115 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z4862,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u38 Z2062 38),Z5852,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2830,Z7168,Z2830,Z2830⟩⟩,⟨⟨Z353,(R (R Z4126 u78 78) u84 84),(R (R Z7822 u64 64) u128 128),Z353⟩,⟨Z1358,(R Z5152 u78 78),Z1358,Z1358⟩,⟨(R u43 Z2245 43),(R (R Z6566 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2985,(R Z7307 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z609 76),Z4452,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u23 Z1581 23),(R Z5407 u84 84),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2503 49),(R Z6825 u24 24),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3193,(R Z7411 u24 24),Z3193,Z3193⟩⟩,⟨⟨Z992,Z4695,Z992,Z992⟩,⟨Z1875,Z5640,Z1875,Z1875⟩,⟨Z2653,(R (R Z6970 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3525,Z7525,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3832,(R Z7682 u24 24),(R u76 Z176 76)⟩,⟨(R u93 Z1287 93),Z4889,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2094,Z5868,Z2094,Z2094⟩,⟨(R (R Z2866 u24 24) u64 64),Z7196,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z386,(R Z4168 u78 78),(R (R Z7847 u64 64) u128 128),Z386⟩,⟨Z1424,(R Z5176 u78 78),Z1424,Z1424⟩,⟨(R u45 Z2301 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7327 u16 16),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R Z694 u16 16),Z4569,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1662,Z5464,Z1662,Z1662⟩,⟨(R u113 Z2520 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3237,Z7434,Z3237,Z3237⟩⟩,⟨⟨(R Z1091 u87 87),Z4716,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u38 Z1898 38) 45),Z5757,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u49 Z2682 49),Z7005,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3602,Z7561,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,Z7619,(R u65 Z29 65)⟩,⟨Z1130,(R Z4765 u78 78),Z1130,Z1130⟩,⟨Z2020,Z5784,Z2020,Z2020⟩,⟨Z2764,(R Z7053 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u38 Z256 38),Z3878,Z7739,(R u38 Z256 38)⟩,⟨Z1324,(R (R Z5082 u78 78) u84 84),Z1324,Z1324⟩,⟨Z2198,Z6198,Z2198,Z2198⟩,⟨(R u113 Z2928 113),Z7248,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4294 u84 84),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5320 u84 84),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2336 45),(R Z6770 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3094,(R Z7365 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4603,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z5499,Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z6924 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3363,Z7470,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z7644 u24 24),(R u65 Z64 65)⟩,⟨Z1146,Z4810,Z1146,Z1146⟩,⟨(R u38 Z2050 38),Z5838,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u23 Z2796 23),(R Z7109 u24 24),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4012,Z7784,(R (R Z299 u78 78) u102 102)⟩,⟨Z1345,(R Z5117 u78 78),Z1345,Z1345⟩,⟨(R u43 Z2224 43),(R Z6454 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2968,(R (R Z7291 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z500 76),Z4344,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1544 u29 29),(R Z5376 u84 84),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6803,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R Z7393 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z932 u84 84),Z4667,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1856,Z5616,Z1856,Z1856⟩,⟨Z2628,(R Z6947 u24 24),Z2628,Z2628⟩,⟨Z3456,(R Z7503 u24 24),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R Z7667 u24 24),(R u65 Z127 65)⟩,⟨Z1242,Z4866,Z1242,Z1242⟩,⟨Z2066,Z5856,Z2066,Z2066⟩,⟨(R Z2837 u87 87),(R Z7175 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z366,(R Z4131 u78 78),Z7827,Z366⟩,⟨(R u27 Z1381 27),(R Z5156 u78 78),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2269 107),(R (R Z6597 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,(R Z7313 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4462,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u79 Z1608 79),(R Z5411 u84 84),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u113 Z2508 113),Z6834,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3204,Z7419,Z3204,Z3204⟩⟩,⟨⟨Z1003,Z4699,Z1003,Z1003⟩,⟨Z1879,Z5644,Z1879,Z1879⟩,⟨Z2662,(R Z6976 u24 24),Z2662,Z2662⟩,⟨Z3542,Z7531,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3848,Z7688,(R Z190 u84 84)⟩,⟨Z1308,Z4893,Z1308,Z1308⟩,⟨(R Z2098 u102 102),Z5872,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2873,Z7205,Z2873,Z2873⟩⟩,⟨⟨Z390,(R Z4172 u78 78),(R (R Z7851 u64 64) u128 128),Z390⟩,⟨(R u76 Z1451 76),(R Z5180 u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2311 45),(R Z6719 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3033 107),(R (R Z7333 u16 16) u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u79 Z758 79),Z4573,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5469,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7443 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z1102,Z4722,Z1102,Z1102⟩,⟨(R u38 Z1949 38),Z5768,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2712 113),Z7017,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3616,(R Z7567 u24 24),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7576 u24 24),(R u1 Z18 1)⟩,⟨Z1113,Z4730,Z1113,Z1113⟩,⟨(R u38 Z1962 38),Z5773,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2720 113),Z7024,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z218,Z3861,Z7703,Z218⟩,⟨Z1313,Z4898,Z1313,Z1313⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6054 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R (R Z7226 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z395,(R Z4182 u78 78),Z395,Z395⟩,⟨(R u93 Z1493 93),(R Z5185 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,(R (R Z7340 u16 16) u24 24),Z3067,Z3067⟩⟩,⟨⟨(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),Z4580,(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111)⟩,⟨Z1731,Z5476,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z6889 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3322,Z7451,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R (R Z7629 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1135,(R Z4789 u84 84),Z1135,Z1135⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨Z2778,Z7073,Z2778,Z2778⟩⟩,⟨⟨(R u38 Z262 38),Z3883,(R (R Z7758 u64 64) u128 128),(R u38 Z262 38)⟩,⟨Z1334,(R (R Z5087 u78 78) u84 84),Z1334,Z1334⟩,⟨Z2203,(R (R Z6246 u16 16) u24 24),Z2203,Z2203⟩,⟨Z2949,Z7259,Z2949,Z2949⟩⟩,⟨⟨Z466,(R Z4301 u84 84),Z466,Z466⟩,⟨Z1531,(R Z5325 u84 84),Z1531,Z1531⟩,⟨(R u109 Z2358 109),Z6780,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3102,(R Z7377 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),Z5504,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6929 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3393,Z7479,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R Z7650 u24 24),(R u65 Z69 65)⟩,⟨(R u23 Z1162 23),Z4833,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2055,Z5843,Z2055,Z2055⟩,⟨Z2808,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R (R Z7795 u64 64) u128 128),(R u79 Z328 79)⟩,⟨Z1350,(R Z5123 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2232 107),(R Z6482 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2975,(R Z7296 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4366,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1552 93),(R Z5381 u84 84),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z6818 u24 24),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨Z3158,(R Z7399 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z4684,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1864,Z5632,Z1864,Z1864⟩,⟨Z2646,Z6956,Z2646,Z2646⟩,⟨Z3493,(R Z7508 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z7674 u24 24),(R Z162 u12 12)⟩,⟨(R (R Z1250 u84 84) u87 87),Z4875,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2081,Z5861,Z2081,Z2081⟩,⟨Z2843,(R Z7184 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4150 u78 78),(R (R Z7836 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1413,(R Z5162 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2274 107),Z6646,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2994,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u45 Z627 45),Z4556,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5416 u84 84),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z6851,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3209,(R Z7426 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R Z1011 u24 24),Z4705,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1885,Z5649,Z1885,Z1885⟩,⟨Z2675,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2675,Z2675⟩,⟨Z3560,(R (R Z7538 u64 64) u128 128),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,Z7598,(R u65 Z22 65)⟩,⟨Z1123,(R Z4755 u78 78),Z1123,Z1123⟩,⟨(R u38 Z1967 38),Z5777,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u38 Z2742 38),(R (R Z7030 u64 64) u128 128),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R (R Z7726 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1317,Z4902,Z1317,Z1317⟩,⟨Z2155,Z6074,Z2155,Z2155⟩,⟨(R Z2890 u128 128),(R Z7232 u24 24),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z399,(R Z4253 u84 84),Z399,Z399⟩,⟨(R u93 Z1499 93),(R Z5189 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6750,Z2329,Z2329⟩,⟨(R Z3077 u64 64),(R Z7351 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z812 79),Z4584,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1755,Z5480,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,Z7456,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R Z7634 u24 24),(R u1 Z41 1)⟩,⟨Z1139,(R Z4796 u84 84),Z1139,Z1139⟩,⟨Z2041,Z5802,Z2041,Z2041⟩,⟨(R Z2784 u102 102),(R Z7083 u24 24),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z276,Z3970,(R (R Z7768 u64 64) u128 128),Z276⟩,⟨Z1338,(R Z5095 u78 78),Z1338,Z1338⟩,⟨(R u43 Z2212 43),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,(R (R Z7271 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z483 u12 12),(R Z4305 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1535,(R Z5347 u84 84),Z1535,Z1535⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6790,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7383 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z906,Z4654,Z906,Z906⟩,⟨Z1833,Z5608,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6933,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,Z7484,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3769,(R Z7654 u24 24),Z88⟩,⟨(R u23 Z1167 23),Z4837,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2059,Z5847,Z2059,Z2059⟩,⟨Z2819,(R (R Z7162 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u79 Z341 79),Z4044,Z7812,(R u79 Z341 79)⟩,⟨Z1355,(R Z5148 u78 78),Z1355,Z1355⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨Z2982,(R Z7303 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z605 76),Z4445,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1572,(R Z5401 u84 84),Z1572,Z1572⟩,⟨(R u49 Z2492 49),(R Z6822 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3181 u64 64),Z7407,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4692,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1870,Z5637,Z1870,Z1870⟩,⟨Z2650,Z6965,Z2650,Z2650⟩,⟨Z3512,(R (R Z7521 u64 64) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3829,(R Z7678 u24 24),(R Z167 u12 12)⟩,⟨Z1254,Z4886,Z1254,Z1254⟩,⟨Z2085,Z5865,Z2085,Z2085⟩,⟨(R (R Z2862 u24 24) u64 64),Z7191,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z383,(R Z4156 u78 78),(R (R Z7842 u64 64) u128 128),Z383⟩,⟨(R u27 Z1418 27),(R Z5173 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6686 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2998,(R Z7323 u16 16),Z2998,Z2998⟩⟩,⟨⟨Z688,Z4566,Z688,Z688⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5440,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3234 u64 64),(R Z7431 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4710,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1889,Z5754,Z1889,Z1889⟩,⟨(R Z2679 u84 84),Z7002,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3575,(R (R Z7556 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7613,(R u65 Z26 65)⟩,⟨Z1127,(R Z4762 u78 78),Z1127,Z1127⟩,⟨Z2006,Z5781,Z2006,Z2006⟩,⟨(R u38 Z2754 38),(R (R Z7036 u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z247,Z3875,Z7733,Z247⟩,⟨Z1321,(R (R Z5078 u78 78) u84 84),Z1321,Z1321⟩,⟨Z2178,(R (R Z6098 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z7239,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z404,(R Z4274 u84 84),Z404,Z404⟩,⟨(R u93 Z1510 93),(R Z5314 u84 84),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2333 45),(R Z6765 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3087,(R Z7360 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z822 76),Z4588,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1778 u102 102),Z5494,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2553 113),(R (R Z6920 u16 16) u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R (R Z7467 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7641 u24 24),(R u1 Z45 1)⟩,⟨Z1143,Z4804,Z1143,Z1143⟩,⟨(R Z2047 u111 111),Z5807,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2789,Z7104,Z2789,Z2789⟩⟩,⟨⟨(R Z296 u102 102),Z4009,(R (R Z7781 u64 64) u128 128),(R Z296 u102 102)⟩,⟨Z1342,(R Z5099 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2218 43),Z6386,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2963,Z7287,Z2963,Z2963⟩⟩,⟨⟨(R u76 Z489 76),(R Z4312 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1539,(R Z5351 u84 84),Z1539,Z1539⟩,⟨(R Z2457 u16 16),Z6795,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3137 109),(R Z7388 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z927,Z4664,Z927,Z927⟩,⟨Z1849,Z5613,Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z6941,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3452,(R Z7489 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z4863,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u38 Z2063 38),Z5853,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2834,(R (R Z7169 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z354,(R (R Z4128 u78 78) u84 84),Z7823,Z354⟩,⟨Z1359,(R Z5153 u78 78),Z1359,Z1359⟩,⟨(R u43 Z2247 43),Z6574,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,(R (R Z7308 u16 16) u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z610 76),Z4457,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z5408 u84 84),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2505 49),(R Z6826 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3201,Z7414,Z3201,Z3201⟩⟩,⟨⟨Z993,Z4696,Z993,Z993⟩,⟨Z1876,Z5641,Z1876,Z1876⟩,⟨Z2654,(R Z6972 u24 24),Z2654,Z2654⟩,⟨Z3536,Z7527,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3842,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u76 Z178 76)⟩,⟨(R u93 Z1299 93),Z4890,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2095,Z5869,Z2095,Z2095⟩,⟨Z2867,Z7197,Z2867,Z2867⟩⟩,⟨⟨Z387,(R Z4169 u78 78),(R (R Z7848 u64 64) u128 128),Z387⟩,⟨Z1426,(R Z5177 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2307 45),(R Z6715 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7328 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R Z695 u16 16),Z4570,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1665,Z5466,Z1665,Z1665⟩,⟨(R u113 Z2521 113),Z6878,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,Z7435,Z3255,Z3255⟩⟩,⟨⟨Z1095,Z4718,Z1095,Z1095⟩,⟨(R u109 Z1930 109),Z5758,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z7006,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3613,(R (R Z7563 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,Z7620,(R u65 Z30 65)⟩,⟨Z1131,(R Z4766 u78 78),Z1131,Z1131⟩,⟨Z2021,Z5785,Z2021,Z2021⟩,⟨Z2769,(R (R Z7056 u16 16) u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u38 Z257 38),Z3879,(R (R Z7740 u64 64) u128 128),(R u38 Z257 38)⟩,⟨Z1325,(R (R Z5083 u78 78) u84 84),Z1325,Z1325⟩,⟨Z2199,Z6206,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7252,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4295 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 (R Z1517 u77 77) 93),(R Z5321 u84 84),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z6773 u16 16),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3098,(R Z7366 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4604,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1782 u102 102),Z5500,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2557 113),(R Z6925 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,Z7474,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7646 u24 24),(R u65 Z65 65)⟩,⟨Z1147,Z4811,Z1147,Z1147⟩,⟨(R u38 Z2051 38),Z5839,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R u23 Z2797 23),(R Z7111 u24 24),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z300,Z4029,(R (R Z7786 u64 64) u128 128),Z300⟩,⟨Z1346,(R Z5118 u78 78),Z1346,Z1346⟩,⟨(R u43 Z2225 43),(R Z6458 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2970,(R (R Z7292 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z501 76),Z4350,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1546 93),(R Z5377 u84 84),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨Z2479,(R (R Z6805 u64 64) u128 128),Z2479,Z2479⟩,⟨(R u109 Z3145 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z933 u84 84),Z4668,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1858,Z5620,Z1858,Z1858⟩,⟨Z2635,Z6949,Z2635,Z2635⟩,⟨Z3458,(R Z7504 u24 24),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R Z7668 u24 24),(R u65 Z130 65)⟩,⟨Z1243,Z4867,Z1243,Z1243⟩,⟨Z2067,Z5857,Z2067,Z2067⟩,⟨(R Z2838 u87 87),(R (R Z7176 u16 16) u24 24),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4132 u78 78),(R (R Z7829 u64 64) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨(R u27 Z1382 27),(R Z5158 u78 78),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2270 107),(R (R Z6598 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2990,(R Z7314 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z4466,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u93 (R u79 Z1614 79) 93),(R Z5412 u84 84),(R u93 (R u79 Z1614 79) 93),(R u93 (R u79 Z1614 79) 93)⟩,⟨(R u113 Z2509 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3205 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1004,Z4700,Z1004,Z1004⟩,⟨Z1880,Z5645,Z1880,Z1880⟩,⟨Z2665,(R Z6977 u24 24),Z2665,Z2665⟩,⟨Z3543,Z7532,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,Z7695,(R u1 Z195 1)⟩,⟨Z1309,Z4894,Z1309,Z1309⟩,⟨(R Z2099 u102 102),(R (R Z6026 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2876,Z7206,Z2876,Z2876⟩⟩,⟨⟨Z391,(R Z4174 u78 78),(R (R Z7852 u64 64) u128 128),Z391⟩,⟨Z1452,(R Z5181 u78 78),Z1452,Z1452⟩,⟨(R u45 Z2312 45),Z6722,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),(R (R Z7334 u16 16) u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),Z4574,(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5470,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3262 u111 111) u128 128),Z7444,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z1103,Z4723,Z1103,Z1103⟩,⟨(R u38 Z1953 38),Z5769,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u113 Z2713 113),Z7018,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3617,(R Z7568 u24 24),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38304 ok38304)
