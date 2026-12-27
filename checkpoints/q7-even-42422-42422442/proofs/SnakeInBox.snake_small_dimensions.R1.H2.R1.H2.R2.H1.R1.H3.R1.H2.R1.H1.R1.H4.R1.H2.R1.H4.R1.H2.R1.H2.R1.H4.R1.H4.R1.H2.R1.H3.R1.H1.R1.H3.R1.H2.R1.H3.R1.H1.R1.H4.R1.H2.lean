import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s31707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 936838887815708708) (lf 90117)) (node (lf 1400995) (lf 131955221356622) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 7822257249148155150376) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1004410480183771174) (lf 1990851) (lf 1990851))) (node (node (lf 4899086345) (lf 3318163) (lf 4899086345) (lf 4899086345)) (node (lf 12550774955) (lf 7084360451406527102992) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 1080966177230372916) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 666607514862911496) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 89620801110044) (lf 9731956871) (lf 9731956871)) (node (lf 133603213615283) (lf 1144008871808172060) (lf 133603213615283) (lf 133603213615283)) (node (lf 942163) (lf 1080977173152120896) (lf 942163) (lf 942163)) (node (lf 7986896947) (lf 801717702841729036) (lf 7986896947) (lf 7986896947))) (node (node (lf 116560313360516) (lf 1008913530189774888) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953493677) (lf 8264916051025648255006) (lf 12953493677) (lf 12953493677)) (node (lf 1810587) (lf 1004400582834143244) (lf 1810587) (lf 1810587)) (node (lf 1148555359906676926) (lf 1044925284241702948) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597575) (lf 3162419) (lf 9002812842170206535722) (lf 1597575)) (node (lf 125906229436549) (lf 1144037461594194016) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485877828) (lf 9371864816135868874792) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 1062965521945559082) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 9298023783451228373008) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 8265096207105371308084) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 7674584199774221926408) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175837705) (lf 116559171977244) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363446580124630417428) (lf 1135009369000722460) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9002984002601856041108) (lf 1080987069293789256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576181) (lf 8707800029585975410702) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261056277933621256) (lf 131954483036212) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1432213954964701214) (lf 8264979101420431556638) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 6241820749) (lf 950349691261059092) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 10737877040) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3244351) (lf 1062947375842525234) (lf 4630683653)) (node (lf 15503515783) (lf 918813493921284112) (lf 15503515783) (lf 15503515783)) (node (lf 8560226109437932765320) (lf 7084387488397454164012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 122607492333618) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040419495) (lf 9371954874934276915216) (lf 16040419495) (lf 16040419495)) (node (lf 44535523155985) (lf 9298023806540972556346) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298226494919463764140) (lf 9002947931467330224136) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114909770817677) (lf 878294296917508126) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819161239) (lf 131955086163996) (lf 12819161239) (lf 12819161239)) (node (lf 1777863) (lf 1080987069696442446) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 765693303735009300) (lf 2056315) (lf 2056315))) (node (node (lf 10478164980977407000588) (lf 1144021520219095098) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356228145) (lf 9371846796239801221150) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 14966587440) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 127554087092280) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128457) (lf 1080950781651435536) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 1062972120760156228) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918813498284261508) (lf 107212987195422) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416572945) (lf 774711497837576220) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595473) (lf 9372080998813587701818) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 936836692819181580) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 954849988058832926) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 6641584558137745408030) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368585) (lf 1004392885984198664) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756252) (lf 882786895388934164) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191210140627843072142) (lf 927851487487967304) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412128261) (lf 6862963506918730334248) (lf 46734412128261) (lf 46734412128261)) (node (lf 827459) (lf 122606552743972) (lf 827459) (lf 827459)) (node (lf 3375389) (lf 8707628904894762926116) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3227943) (lf 9002893903664964468772) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1008922871206674499) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 9371783751342576058408) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1099000915765919782) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499207) (lf 3473761) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550758539) (lf 9371756716550672252944) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 7600923348458071916596) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 8707529810309797806088) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480971) (lf 98960543219740) (lf 10671480971) (lf 10671480971)) (node (lf 8929061900174174208146) (lf 927840484519739420) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 9298113881832055013440) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 801717703244398604) (lf 2007157) (lf 2007157))) (node (node (lf 188423) (lf 878307491996762156) (lf 188423) (lf 188423)) (node (lf 105565599989932) (lf 7084360459103108497438) (lf 105565599989932) (lf 105565599989932)) (node (lf 1728715) (lf 1004410478438940684) (lf 1728715) (lf 1728715)) (node (lf 2089201) (lf 765703206855852070) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1335443) (lf 3309875) (lf 9003056036550084984874) (lf 1335443)) (node (lf 8412526037914533249156) (lf 139654083887139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485861384) (lf 1080987067146305576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 1099000916034355242) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403029131) (lf 3342701) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 9371846788543219826704) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 1080987067951611956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 801715504221143048) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389073414974177288) (lf 123156241842204) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12148170901) (lf 927847081589604380) (lf 12148170901) (lf 12148170901)) (node (lf 974937) (lf 9372081006510169096264) (lf 974937) (lf 974937)) (node (lf 16443547861) (lf 801728704534691860) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378251) (lf 864793387331960867) (lf 1946378251) (lf 1946378251)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 116008409235476) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 127554087092272) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 1098986069003108408) (lf 11074084997)) (node (lf 57727112241189) (lf 131951059238928) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 8264979109117012951084) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1099000916571226162) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819161231) (lf 756691601501437980) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395977) (lf 7822338323837052616762) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 666609713886167052) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 936828446616682632) (lf 837756396002107422) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12752044182) (lf 1144027563506122780) (lf 12752044182) (lf 12752044182)) (node (lf 1827015) (lf 9371954912317672259668) (lf 1827015) (lf 1827015)) (node (lf 8523833403) (lf 8560054943508725055508) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 175926222979120) (lf 1080977170870419486) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843297) (lf 122608298491966) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 1098982773421408318) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 7527028265980833103888) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 8265096202707324796972) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145129) (lf 1071979320820219984) (lf 16175145129) (lf 16175145129))) (node (node (lf 918828891648401540) (lf 711647908310794256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381414416) (lf 900812289282998300) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 132506252353741) (lf 8265042170506912530496) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1098966279404814348) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3557007381) (lf 1008893184392585246) (lf 3557007381) (lf 3557007381)) (node (lf 12550824107) (lf 7527028273677414498334) (lf 12550824107) (lf 12550824107)) (node (lf 1777865) (lf 1004407179635572744) (lf 1777865) (lf 1777865)) (node (lf 16980599021) (lf 8707745989688981749780) (lf 16980599021) (lf 16980599021))) (node (node (lf 105563922088080) (lf 1144024269602144328) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111747322053) (lf 8264916056523206393896) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 1004407181514620964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 1044925280483147812) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1044926379994775590) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 131955624009812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 1080969474959999016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 950357389318963242) (lf 7047258149) (lf 7047258149))) (node (node (lf 756683911430455428) (lf 3162467) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 9297996761853464100880) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9298023803242437673012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 87970057420808) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 102259078152220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864371) (lf 1135006070465789980) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 9371954901322555981888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300533) (lf 1098955282677432332) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302679) (lf 131954482970668) (lf 1302679) (lf 1302679)) (node (lf 138550948823212) (lf 1080962877219045406) (lf 138550948823212) (lf 138550948823212)) (node (lf 1663131) (lf 122606285078542) (lf 1663131) (lf 1663131)) (node (lf 2072817) (lf 93469226237994) (lf 2072817) (lf 2072817)))) (node (node (node (lf 872488965) (lf 3522869) (lf 1098976173398310960) (lf 872488965)) (node (lf 1324114368224616482) (lf 1144052856904466556) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107132035269) (lf 1144046258022760488) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 116011630624816) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 8265069165716397735952) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 1144046258828066868) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 855758700152291336) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724190736521) (lf 16107462684) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148056213) (lf 1135012667535654940) (lf 12148056213) (lf 12148056213)) (node (lf 679959) (lf 1080980472492359756) (lf 679959) (lf 679959)) (node (lf 134705544077493) (lf 936836693356052500) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3959676955) (lf 900827140340645946) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 8265006123018195828766) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 950373880517230612) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 97867272749106) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 6346391609265000529936) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302214667) (lf 7527136367765052981292) (lf 5302214667) (lf 5302214667)) (node (lf 13282128667113555558440) (lf 130856849883192) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743115) (lf 3506557) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465014505614) (lf 864777994168942620) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858317001) (lf 1080980471284400186) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 9002677717688710758412) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 864780749256523806) (lf 1543675923) (lf 1543675923)) (node (lf 3825639465) (lf 1144030862041055260) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 1135039062526099552) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 81367618945044) (lf 16980598971) (lf 16980598971))) (node (node (lf 10551960982613777399822) (lf 1008913531800387648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 9298113863140357341214) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 127558315409512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178773) (lf 1099008062188847212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 127554691580040) (lf 6641602564839673528336) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344237589254090412032012) (lf 9298167914032467279916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794827) (lf 878304191582781456) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289668610479358230546) (lf 1144006672784883740) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 132505178546321) (lf 7600977398250670227520) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194321) (lf 738667308461096972) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980840616371454885892) (lf 1134996726899245086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16845856939) (lf 1080956280149180446) (lf 16845856939) (lf 16845856939)) (node (lf 1007691) (lf 1004380791624548364) (lf 1007691) (lf 1007691)) (node (lf 16980549869) (lf 9003074038853966594068) (lf 16980549869) (lf 16980549869))) (node (node (lf 1008911880453079184) (lf 954875276826345539) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377247941) (lf 7600869298665473605672) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1044957720103157796) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 7010564478907416199204) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1062942977795948586) (lf 1597573)) (node (lf 125906229469349) (lf 131956429316192) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 7600959370658021179432) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 950367284923760682) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812294115631238) (lf 3211625) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 24741897609229) (lf 7600923328666862616592) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 8265060178308352278580) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 1062937482117349384) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44531361898509) (lf 109964249595932) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 927843783054671900) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1080976074177347656) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 87970460073998) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1261038683465875464) (lf 927848737702264884) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 69823350956091) (lf 7379535385880762466334) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 122605076414478) (lf 6510321749) (lf 6510321749)) (node (lf 1974497) (lf 1062942981286101034) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1099005860212703280) (lf 1409392645)) (node (lf 11342766215) (lf 810727101253779472) (lf 11342766215) (lf 11342766215)) (node (lf 128107668971721) (lf 7822230229749414133804) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 129757338239024) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 9298113855443775946768) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092016033906830) (lf 7600923351756606799930) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 7674728314962298044424) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697059465) (lf 138551552344092) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098977826827436180) (lf 1144024264971190300) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 9298167931624653324364) (lf 974871) (lf 974871)) (node (lf 2007273) (lf 6567779561946705330196) (lf 2007273) (lf 2007273))) (node (node (lf 12550627475) (lf 954870335869190202) (lf 12550627475) (lf 12550627475)) (node (lf 2089151) (lf 7600959365160463040542) (lf 2089151) (lf 2089151)) (node (lf 794719) (lf 122606687879206) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 1098976176351641650) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 7379409277394614468624) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 1080969475228434476) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404841) (lf 1062972120357503038) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 130854635749518) (lf 1008893184392282140) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085573321) (lf 9298167921729048674362) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 801728703997820940) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 900827138461597726) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 138554572242972) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 1004379691844468744) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 1098959680723877908) (lf 16846315707) (lf 16846315707))) (node (node (lf 105014166282383) (lf 1135014321366990912) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 9371954882630858309662) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 1004393987374891044) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408153) (lf 8560036937906308562980) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2751537159) (lf 3359063) (lf 2751537159) (lf 2751537159)) (node (lf 10994520700901422022666) (lf 8264916043329066860560) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871749) (lf 9372080991117006307372) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960523) (lf 9002641686692668473352) (lf 7449960523) (lf 7449960523))) (node (node (lf 87420906365067) (lf 1008885487811190800) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920815357025861650) (lf 954857684640038940) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8855446076609906966672) (lf 9298077853035035983936) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175145169) (lf 6567806579146423091212) (lf 16175145169) (lf 16175145169))) (node (node (lf 116558232961156) (lf 878304193193394216) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980123835) (lf 6862963501421172195358) (lf 16980123835) (lf 16980123835)) (node (lf 1827037) (lf 1004392886252634124) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 90170691354660) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 9297969753449839362088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1099000915631702052) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8707664933691781955620) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 1044925280483213348) (lf 155653)) (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 8264979106917989695528) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 1004417077253636134) (lf 1990819) (lf 1990819))) (node (node (lf 4899282953) (lf 3375457) (lf 4899282953) (lf 4899282953)) (node (lf 11611234443) (lf 8264952072126085890064) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 9371783757939645825076) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 6567707497755597504520) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671497359) (lf 107212987154460) (lf 10671497359) (lf 10671497359)) (node (lf 12550824083) (lf 837768490630152220) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 9298086860234290741312) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 76969572433932) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1144021519011135528) (lf 1237015) (lf 1237015)) (node (lf 16980123829) (lf 1080958479172468766) (lf 16980123829) (lf 16980123829)) (node (lf 1827019) (lf 122604942196748) (lf 1827019) (lf 1827019)) (node (lf 2089213) (lf 1062939682751217700) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1204363) (lf 3195187) (lf 882798990016839722) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1144037463741677664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135164195684672269221896) (lf 8265096200508301541416) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1062972119015325738) (lf 15638241477) (lf 15638241477))) (node (node (lf 1812062219) (lf 3195245) (lf 1812062219) (lf 1812062219)) (node (lf 59926672416781) (lf 9371810759746200797200) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 1080980470881746996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 7674593206973476683784) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361882121) (lf 116553870237724) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716797751741530132) (lf 1144016568389681180) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002017000365523092) (lf 9298167929425630068808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 738678309751390228) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 1080966175753977886) (lf 12953575611) (lf 12953575611)) (node (lf 8389369941) (lf 1004392886789505044) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 104464342564912) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1098976173398360114) (lf 4630814725)) (node (lf 1384489) (lf 927820693310242832) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 7527109346167288709164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819193999) (lf 1135039057157390352) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412361) (lf 9371810782835944980538) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 8707502790911056789516) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114909770817673) (lf 878296495940796446) (lf 114909770817673) (lf 114909770817673)) (node (lf 12752142502) (lf 1008919572671741980) (lf 12752142502) (lf 12752142502)) (node (lf 1777815) (lf 1144046260572897358) (lf 1777815) (lf 1777815)) (node (lf 8523849851) (lf 6567806583544469602324) (lf 8523849851) (lf 8523849851))) (node (node (lf 1279072873654468628) (lf 900827140743299136) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028280) (lf 7822338308443889827870) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827023) (lf 122607493185586) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 129753110380600) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 9297870661063897497616) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 8265060173910305767468) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 1071979320014913604) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046280383705464964) (lf 107213658325027) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132547092496) (lf 810740295393411100) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556937) (lf 7527172407557188288576) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 1044923083876270092) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946329107) (lf 954870333990141982) (lf 1946329107) (lf 1946329107)) (node (lf 12819325107) (lf 6862945487022662680606) (lf 12819325107) (lf 12819325107)) (node (lf 1777877) (lf 950352988990685192) (lf 1777877) (lf 1777877)) (node (lf 1711436586065690716) (lf 936830091722686484) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140077751713934) (lf 954873085252239432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 7084324435803647606824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 950357388916310052) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 9002776810074652622884) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 9002947946860493013028) (lf 155659)) (node (lf 88255274414894044227608610) (lf 1008922877850550356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512007) (lf 7379562412976084877352) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 93464058789930) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772115115) (lf 7084387473004291375120) (lf 15772115115) (lf 15772115115)) (node (lf 130305886822541) (lf 7822284277342989189172) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 9002677715489687502856) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 107214463729692) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 954862082686615580) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 8707664920497642422284) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546515) (lf 900827139401121836) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671697354924) (lf 7600869293167915466782) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 2056403) (lf 1044957718492545036) (lf 2056403) (lf 2056403)) (node (lf 2089185) (lf 91270202916902) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1597587) (lf 3326259) (lf 9003074050948594499626) (lf 1597587)) (node (lf 8412526040113556504708) (lf 139654084190334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 9298167911833444024360) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 122607492284464) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 8265060158517142978576) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967755) (lf 9298167918430513791028) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823949) (lf 7674647250169005228040) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605750796) (lf 123151745310748) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16443154611) (lf 954868679756480540) (lf 16443154611) (lf 16443154611)) (node (lf 729111) (lf 7822347340931912024140) (lf 729111) (lf 729111)) (node (lf 16443547829) (lf 87970862792724) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 7527136360068471586846) (lf 1564859) (lf 1564859)) (node (lf 8389369885) (lf 122605479002132) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 129753110380592) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 1098992666072973368) (lf 13221568645)) (node (lf 31339370061863) (lf 1134986279256293392) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 1080966176693501996) (lf 5302231115) (lf 5302231115)) (node (lf 1621353597059760200) (lf 122608297689144) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583335) (lf 774706000279355420) (lf 16040583335) (lf 16040583335)) (node (lf 44535388905489) (lf 1080976073237823546) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648386740300103782) (lf 6567707499954620760076) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 936836693155233932) (lf 837759151492251678) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 104465551376534) (lf 1008922871206674460) (lf 104465551376534) (lf 104465551376534)) (node (lf 1826967) (lf 1135039061720793172) (lf 1826967) (lf 1826967)) (node (lf 17114833147) (lf 8707628896098669903892) (lf 17114833147) (lf 17114833147))) (node (node (lf 34636696870927) (lf 1008911876090232867) (lf 34636696870927) (lf 34636696870927)) (node (lf 1581247) (lf 9298086841542593069086) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 114359947386960) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 936856485370658884) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 8264898028930557345808) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 1080980470344876076) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 1062977070374420584) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 711647910458277904) (lf 1171471) (lf 1171471)) (node (lf 1369129474381381648) (lf 1008898681950502940) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 123709085556881) (lf 1080973874617188416) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194349) (lf 6272631652368769122316) (lf 16175194349) (lf 16175194349))) (node (node (lf 5704491029) (lf 1008913529518686238) (lf 5704491029) (lf 5704491029)) (node (lf 12550824091) (lf 7600815249972386922526) (lf 12550824091) (lf 12550824091)) (node (lf 761931) (lf 950373879711924232) (lf 761931) (lf 761931)) (node (lf 2072821) (lf 9002893894868871446548) (lf 2072821) (lf 2072821))) (node (node (lf 123156108132496) (lf 927853686511222860) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840344261) (lf 1080958479843557416) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 950367284521107492) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 1062939679261065252) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1044926379994841126) (lf 1138821)) (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 9298023796645367906344) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 116009885696042) (lf 7852630117) (lf 7852630117))) (node (node (lf 900799099506311300) (lf 3195235) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 9371783738148436525072) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 9371810779537410097204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 87970057486344) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 107214866432028) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1144013269854748700) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 1135039060378615872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 9003074034455920082956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237127) (lf 1144021519279570988) (lf 1237127) (lf 1237127)) (node (lf 138551351476396) (lf 9297969747952281223198) (lf 138551351476396) (lf 138551351476396)) (node (lf 2056347) (lf 1004392886386851854) (lf 2056347) (lf 2056347)) (node (lf 2072801) (lf 882798996190953514) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 127550328602672) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 711647907975233552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 9372080988917983051816) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 122608700391472) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3178869) (lf 11476885643) (lf 11476885643)) (node (lf 11611185293) (lf 1080977169930895376) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 9372080995515052818484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 936823494652919816) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 88520417992845) (lf 16106676252) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443154597) (lf 1144019866924613660) (lf 16443154597) (lf 16443154597)) (node (lf 778263) (lf 9298113888429124780108) (lf 778263) (lf 778263)) (node (lf 9298262528114529304756) (lf 1062937482922655764) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671579283) (lf 918841538850160698) (lf 10671579283) (lf 10671579283)) (node (lf 17114325179) (lf 1080969474288910366) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 1062965520469164052) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 855781796473192498) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 6641539514444890226704) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 7600923344060025405484) (lf 13893214411) (lf 13893214411)) (node (lf 1621353597059530792) (lf 134155384815672) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (node (lf 130854635782310) (lf 918821190502694940) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573325) (lf 9298113878533520130106) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 738678309214519308) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 878307491057238046) (lf 3422724115) (lf 3422724115)) (node (lf 4362543145) (lf 131956428505116) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 1144046261780856928) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 882786895388868628) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777367054) (lf 131954281570368) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 9371900839435329765406) (lf 614467) (lf 614467)) (node (lf 15101304993) (lf 129757338665068) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 747687701318516772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691563656) (lf 6862963493724590800912) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939109294114947084) (lf 9371954890327439704108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 720652915320127496) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794823) (lf 878307490117713936) (lf 43432789794823) (lf 43432789794823)) (node (lf 11289920815357093109794) (lf 810742494416699420) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 132506252353681) (lf 7822338327135587500096) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177961) (lf 8707601870102859120652) (lf 16175177961) (lf 16175177961))) (node (node (lf 117110136283283) (lf 1135014319085289502) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227823600260169882) (lf 9297915704756752678942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 950340894631034892) (lf 614427) (lf 614427)) (node (lf 16980484317) (lf 765702107344224292) (lf 16980484317) (lf 16980484317))) (node (node (lf 123158188531856) (lf 954875284275494988) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111747289221) (lf 7822230227550390878248) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 7231925407792333471780) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3260721) (lf 1098971775351783466) (lf 1138823)) (node (lf 99517413499013) (lf 1135030259721961507) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 8265042157312772997160) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1004410480452206634) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294115631236) (lf 3228009) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 59926403964965) (lf 7822284257551779889168) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1080976072835170356) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 1098966279136378888) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 26939175854089) (lf 112163272884252) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 954865381221548060) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 9371864833728054919240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101521842143284) (lf 936836692953399310) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1261056275651919880) (lf 954870335466537012) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 69823350956063) (lf 7527109338470707314718) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 1004417075643023374) (lf 6510321741) (lf 6510321741)) (node (lf 1974465) (lf 1071950180540858410) (lf 1974465) (lf 1974465)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 1099008059235991600) (lf 2483134469)) (node (lf 11342766215) (lf 837748699420655632) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035209) (lf 1080962878158569516) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 130856849883184) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 3309941) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 9371900831738748370960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 7822284280641524072506) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 8560226073697495678984) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114909770817679) (lf 139648916504604) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819259559) (lf 927853678659469340) (lf 12819259559) (lf 12819259559)) (node (lf 103367511432038938879508502) (lf 9371954907919625748556) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007257) (lf 738671706507608084) (lf 2007257) (lf 2007257))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 12550627467) (lf 12550627467)) (node (lf 17114325151) (lf 8265042151815214858270) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 116009886548010) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 104464342564920) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 7526983229984559317008) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 9298023798844391161900) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 1099000917376532542) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 131951998779420) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595529) (lf 9371954898024021098554) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 87970325921804) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 918841536971112478) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 139654083887132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 794713) (lf 1004380791356112904) (lf 794713) (lf 794713)) (node (lf 16846250171) (lf 801722101290909716) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191075032088930599054) (lf 1144019869408149568) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 1135039058096914462) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 950352990869733412) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 765702099828031524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1140924421) (lf 3359067) (lf 1140924421) (lf 1140924421)) (node (lf 10994736881380184383522) (lf 1080958478232944656) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 112713566560397) (lf 7084387492795500675124) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 720654014831771656) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956875) (lf 131954482741264) (lf 9731956875) (lf 9731956875)) (node (lf 12550840499) (lf 1008900880973791260) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 9371864829330008408128) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587536) (lf 765688906225369100) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 116560313360530) (lf 878307491728326696) (lf 116560313360530) (lf 116560313360530)) (node (lf 12550840493) (lf 7084324430306089467934) (lf 12550840493) (lf 12550840493)) (node (lf 1810643) (lf 950352989259120652) (lf 1810643) (lf 1810643)) (node (lf 14093884496544365527102) (lf 855774099891798052) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 417827) (lf 1144026468625399884) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 9371756729744811786280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 950352991003951142) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 8781451909986754379812) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 1062939679261130788) (lf 286725)) (node (lf 1351717) (lf 1144027568137027662) (lf 1351717) (lf 1351717)) (node (lf 6912811079) (lf 1080966176425066536) (lf 6912811079) (lf 6912811079)) (node (lf 1597603) (lf 1044957720237375526) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 1080962876279521296) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 7379562419573154644020) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 666607515399782408) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124972175) (lf 107213658325020) (lf 113810124972175) (lf 113810124972175)) (node (lf 16308986035) (lf 864790088797028380) (lf 16308986035) (lf 16308986035)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 1062926485121531916) (lf 16846315699) (lf 16846315699))) (node (node (lf 188435) (lf 878300894926897196) (lf 188435) (lf 188435)) (node (lf 16980123821) (lf 9297933719155262193694) (lf 16980123821) (lf 16980123821)) (node (lf 2056415) (lf 950363984375562252) (lf 2056415) (lf 2056415)) (node (lf 17114833137) (lf 1071946882005975076) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1335435) (lf 3227955) (lf 1062942977796014122) (lf 1335435)) (node (lf 8412526040113757855906) (lf 138554572562556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527523827993837576) (lf 1080980470076440616) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 1071972721200316458) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3244397) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 7527172381168909221904) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 9298113875234985246772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 7674611221371986198536) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44533509398541) (lf 116561319460892) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716797751741415444) (lf 900825483422728220) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 729171) (lf 9371954905720602493000) (lf 729171) (lf 729171)) (node (lf 16980549845) (lf 765699907515662356) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080612379) (lf 1144013272338382900) (lf 2080612379) (lf 2080612379)) (node (lf 1581247) (lf 9297996769550045495326) (lf 1581247) (lf 1581247)) (node (lf 6241820701) (lf 950352989795991572) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 107762877497392) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9002947954557074407474) (lf 9463472261)) (node (lf 26940786663461) (lf 954842291477118992) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 7600896322462261133356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1062972119552196658) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583339) (lf 1144046256412147728) (lf 16040583339) (lf 16040583339)) (node (lf 44535523123217) (lf 7822320309438543102010) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 720657313635139596) (lf 1957999) (lf 1957999))) (node (node (lf 720655664502898824) (lf 810737553727979550) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12752142486) (lf 131955220398108) (lf 12752142486) (lf 12752142486)) (node (lf 1728711) (lf 1080987070099095636) (lf 1728711) (lf 1728711)) (node (lf 8389615723) (lf 765693304271880212) (lf 8389615723) (lf 8389615723))) (node (node (lf 1279072873654468620) (lf 918841539252813888) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028272) (lf 1080976071358775326) (lf 175926223028272) (lf 175926223028272)) (node (lf 2089183) (lf 14966587448) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 134151156957240) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 6641584550441164013584) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 1080976072298299436) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241449) (lf 1099000917779185732) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891648401546) (lf 107214866432035) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369129474381414440) (lf 837761893560287260) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132505178579145) (lf 7600959383852160712768) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 1062937482385784844) (lf 17114718415) (lf 17114718415))) (node (node (lf 5704425491) (lf 1008893184392323102) (lf 5704425491) (lf 5704425491)) (node (lf 12819325099) (lf 7084306415907579953182) (lf 12819325099) (lf 12819325099)) (node (lf 15101272265) (lf 122604673695752) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347548) (lf 1062930883168108564) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 106113677910161) (lf 1008916280780783688) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115941660810297348) (lf 7527046293573482151976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 801730896981262372) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 9003074047650059616292) (lf 548875)) (node (lf 88255274378863047984037892) (lf 131955623100451) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 7822284270745919422504) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 116009885630506) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 15771984011) (lf 7822257235954015617040) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629901) (lf 8265006135112823734324) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 738678308946083848) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671480967) (lf 102258473984028) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579237) (lf 1008905279020367900) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1080987068756918336) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 9002812825677532119052) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237139) (lf 927848737165393964) (lf 1237139) (lf 1237139)) (node (lf 138551351525556) (lf 7822230222052832739358) (lf 138551351525556) (lf 138551351525556)) (node (lf 1728667) (lf 1071979316256817164) (lf 1728667) (lf 1728667)) (node (lf 2089153) (lf 93469226172458) (lf 2089153) (lf 2089153)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 97860293378096) (lf 7158066364012550996100)) (node (lf 1368103) (lf 139654083887171) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 9371954888128416448552) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 14965735472) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 1080976070419251216) (lf 11611234445) (lf 11611234445)) (node (lf 131405666967695) (lf 9371954894725486215220) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 8707664918298619166728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605750792) (lf 123158389325852) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573477) (lf 1008911876090232860) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 1080977173957427276) (lf 680007) (lf 680007)) (node (lf 16443416757) (lf 855771900063236116) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080595987) (lf 864793387533336634) (lf 2080595987) (lf 2080595987)) (node (lf 12819325087) (lf 7600923336363444011038) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 122605479067668) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 130852622024752) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 1099008059235991608) (lf 10000375941)) (node (lf 57727649128487) (lf 1143993478645252112) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996939) (lf 9297996777246626889772) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760168) (lf 127558314950712) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040386703) (lf 810734797835190300) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 9371864826031473524794) (lf 53331750395921) (lf 53331750395921)) (node (lf 1648378493627318350) (lf 666609714423037964) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 936836693155233928) (lf 837756396606275614) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953542185) (lf 131955623100444) (lf 35737953542185) (lf 35737953542185)) (node (lf 1630359) (lf 1144046260975550548) (lf 1630359) (lf 1630359)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551960965571011592206) (lf 1008911880586788928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581217) (lf 8265096195010743402526) (lf 1581217) (lf 1581217)) (node (lf 12986944728738600517712) (lf 116012436684880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457297) (lf 1044949473497514064) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 11208351879) (lf 11208351879)) (node (lf 92919873962120) (lf 1080956279209656336) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 1071986468652433516) (lf 15638012073) (lf 15638012073))) (node (node (lf 43431850270727) (lf 878288798419763216) (lf 43431850270727) (lf 43431850270727)) (node (lf 1466419) (lf 131952669949980) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 9298059838636526469184) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 738667307924226060) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5704687637) (lf 131952335372318) (lf 5704687637) (lf 5704687637)) (node (lf 16845856947) (lf 7822176178857304195102) (lf 16845856947) (lf 16845856947)) (node (lf 1007709) (lf 1004417075240370184) (lf 1007709) (lf 1007709)) (node (lf 2072813) (lf 9002947938064399990804) (lf 2072813) (lf 2072813))) (node (node (lf 123158188531870) (lf 954875276826345507) (lf 123158188531870) (lf 123158188531870)) (node (lf 112713432342661) (lf 9297933724652820332584) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1004410480049553444) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 1098968476816900132) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 801734195516145706) (lf 1204357)) (node (lf 95119098552453) (lf 1144030866671910996) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 9371810772940340330536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 122606955462698) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 7379562399781945344016) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 1080973873811882036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 882793497022201864) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9346855575561) (lf 105564055535644) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 864793387331960860) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 1144046259633373248) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936101522781798452) (lf 8707529813608332689422) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3825393673) (lf 864790095440904244) (lf 3825393673) (lf 3825393673)) (node (lf 1564735) (lf 9371756724247253647390) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 950352989393338382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072769) (lf 936842191719497770) (lf 2072769) (lf 2072769)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 129749620293680) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 756683904920027152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 7084360466799689891884) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 122609505796144) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3195253) (lf 13624500363) (lf 13624500363)) (node (lf 15906218149) (lf 8265096187314162008080) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125297806) (lf 7379562422871689527354) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 1098953083654176776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697059469) (lf 16107724828) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154581) (lf 1008916274136809500) (lf 16443154581) (lf 16443154581)) (node (lf 974919) (lf 9371900864724097204300) (lf 974919) (lf 974919)) (node (lf 8523800691) (lf 1098966279941685268) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671579275) (lf 927848738104918074) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866527) (lf 9298023791147809767454) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353229) (lf 1062972117538930708) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 936846589766008882) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 6862900443329807499280) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 7822284272944942678060) (lf 15772262603) (lf 15772262603)) (node (lf 1621353596925313064) (lf 1004410481794383934) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 130853293572238) (lf 927828389891653660) (lf 130853293572238) (lf 130853293572238)) (node (lf 132505178595533) (lf 9371900854828492554298) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 765699906978791436) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 900806791724818462) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937314856) (lf 1135030259721961500) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 5973385289) (lf 9372081019704308629600) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 1044916484390125588) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 131954483134528) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 1080987066475216926) (lf 1614019) (lf 1614019)) (node (lf 15101272225) (lf 130856850292846) (lf 15101272225) (lf 15101272225)) (node (lf 3293461) (lf 6567788577942053109796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7084324422609508073488) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 1135039059036438572) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 630578718380752904) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961376916589078724614) (lf 927848735286345744) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11289920812058490978322) (lf 837764092583575580) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8855446076609906966728) (lf 8265060184905422045248) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856721) (lf 9002749775282748817420) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136283269) (lf 1144021518340046878) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953542837) (lf 9371702681051725103134) (lf 12953542837) (lf 12953542837)) (node (lf 1007643) (lf 1004384090159480844) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 90170691289124) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 125907840311429) (lf 8264952085320225423400) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 1071979317867429924) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 7674647265562168016932) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 801734195918815274) (lf 1204359)) (node (lf 125906229502117) (lf 1135030259721961539) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 7822338313941447966760) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 950373881993625642) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 8265006115321614434320) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 9298077846437966217268) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 738665108900970504) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 113262784528412) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 1008908577555300380) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 1080977173688991816) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 6567779558648170446862) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261056277933637652) (lf 1008913530995081268) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 69823216705567) (lf 7600896314765679738910) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402717) (lf 1062972117136277518) (lf 8389402717) (lf 8389402717)) (node (lf 1843393) (lf 1098971778305130538) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 855781789896474674) (lf 4630618117)) (node (lf 1368199) (lf 864770297587531792) (lf 1368199) (lf 1368199)) (node (lf 8560262142083443769540) (lf 9297969755648862617644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 134154579509296) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559941) (lf 3342709) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819194023) (lf 1080987065535692816) (lf 12819194023) (lf 12819194023)) (node (lf 44535523156041) (lf 8265006138411358617658) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 8707800026287440527368) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520417976457) (lf 139651063988252) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819259543) (lf 954875276826345500) (lf 12819259543) (lf 12819259543)) (node (lf 1777875) (lf 1135039061183922252) (lf 1777875) (lf 1777875)) (node (lf 1908953) (lf 7231862348601457147924) (lf 1908953) (lf 1908953))) (node (node (lf 837756402512576650) (lf 131954483085370) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325151) (lf 1080973872335487006) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 122606956314666) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 107762877497400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3408201) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 7822131135164449013776) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772246155) (lf 9371810775139363586092) (lf 15772246155) (lf 15772246155)) (node (lf 15638257833) (lf 1004417079266902084) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055115281) (lf 1134993975837704220) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858284177) (lf 1135039059975962682) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485263) (lf 855771899526365196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 927848736225869854) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 1144052852273938460) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729161) (lf 116009215262728) (lf 729161) (lf 729161)) (node (lf 9372081034555501134010) (lf 8707664924895688933396) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8191210140627843104918) (lf 1144021520621748288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 1144046257351671838) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 1004396186398179364) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 6567806592340562624548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899020805) (lf 3391835) (lf 4899020805) (lf 4899020805)) (node (lf 10994736873683535806474) (lf 9297933711458680799248) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871693) (lf 7822257255745224917044) (lf 130305886871693) (lf 130305886871693)) (node (lf 7181262891) (lf 7674485120582419595272) (lf 7181262891) (lf 7181262891))) (node (node (lf 113809185431691) (lf 1135014318145765392) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148170899) (lf 131952938418204) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 7822347334334842257472) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7986913395) (lf 8707628891700623392780) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087049461892) (lf 900827139132686376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980074677) (lf 7379472335485979164702) (lf 16980074677) (lf 16980074677)) (node (lf 1810635) (lf 1004396184787566604) (lf 1810635) (lf 1810635)) (node (lf 14093884494345342271550) (lf 882795697656070180) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1351843) (lf 954876383787122766) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 7084387486198430908456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 122606686961702) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 9002812838871671652388) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 1098968476816965668) (lf 90119)) (node (lf 29140078370853) (lf 1008922871206674467) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893181639) (lf 9297996775047603634216) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1062972118746890278) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167038635) (lf 9297969740255699828752) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306960629957) (lf 7527136372163099492404) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 7674512142180183867400) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892722831) (lf 98966985670684) (lf 13892722831) (lf 13892722831)) (node (lf 16308920467) (lf 900818886352863260) (lf 16308920467) (lf 16308920467)) (node (lf 1990867) (lf 1080980471687053376) (lf 1990867) (lf 1990867)) (node (lf 1126034063570387122) (lf 1098955282677366796) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 253975) (lf 864785697394393132) (lf 253975) (lf 253975)) (node (lf 16980025517) (lf 6862999530218191224862) (lf 16980025517) (lf 16980025517)) (node (lf 1826971) (lf 1004407179904008204) (lf 1826971) (lf 1826971)) (node (lf 17114833089) (lf 1098968479770247204) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1597579) (lf 3277107) (lf 1098971775351849002) (lf 1597579)) (node (lf 8412490009117514285188) (lf 138554572824700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 9371900844932887904296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 1098994318964588586) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3309933) (lf 9597722763) (lf 9597722763)) (node (lf 11611234469) (lf 1080973871395962896) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465358) (lf 9371900851529957670964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 936823494652854280) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398537) (lf 123151745048604) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170917) (lf 918839882200645660) (lf 12148170917) (lf 12148170917)) (node (lf 729159) (lf 1144046260170244168) (lf 729159) (lf 729159)) (node (lf 16980549813) (lf 87970862727188) (lf 16980549813) (lf 16980549813))) (node (node (lf 1946378259) (lf 1144021519816441908) (lf 1946378259) (lf 1946378259)) (node (lf 12953575583) (lf 9371783745845017919518) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 1004396185324437524) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 114359947362352) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 9003074055346641010738) (lf 10000343173)) (node (lf 31338833174565) (lf 1008885487810871312) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 7822257251347178405932) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1071984270166769830) (lf 1098994319501459506) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040419471) (lf 9372080975723843518480) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412305) (lf 8265042167208377647162) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 6272559594774731063308) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674566190327676371080) (lf 878300893987373086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11946737814) (lf 1135020364117164060) (lf 11946737814) (lf 11946737814)) (node (lf 1728663) (lf 9298167936022699835476) (lf 1728663) (lf 1728663)) (node (lf 8389615675) (lf 7231889370199221420052) (lf 8389615675) (lf 8389615675))) (node (node (lf 1279072873654419468) (lf 927848738507571264) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1441187619047669808) (lf 9298077834343338311710) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 116011228725310) (lf 1826975) (lf 1826975)) (node (lf 3326221) (lf 882809991307231294) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 7084306408210998558736) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 9298086849239174463532) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 1044957723055947856) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891447050372) (lf 107212047613968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369121227708629008) (lf 864783491727163420) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912724066449) (lf 7822320312737077985344) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762366017742) (lf 1071944681640542220) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190509587) (lf 1008895937332641822) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819325083) (lf 7379454321087469649950) (lf 12819325083) (lf 12819325083)) (node (lf 1843417) (lf 122604673761288) (lf 1843417) (lf 1843417)) (node (lf 2072827) (lf 1098959680723943444) (lf 2072827) (lf 2072827))) (node (node (lf 123705863954577) (lf 1135017070347386952) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115943859833552900) (lf 7822194198753371848744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 122606552809508) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 90163711967268) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 91263223595046) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 131955623100483) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 8265006128515753967656) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 122606955397162) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 3539297) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 1080966174814453776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 1080969475765305396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 765699906710355976) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 102265520603164) (lf 13892837519) (lf 13892837519)) (node (lf 31339638579221) (lf 131953475354652) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 9298167925027583557696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329300565) (lf 1062926485121597452) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671546503) (lf 954870334929666092) (lf 10671546503) (lf 10671546503)) (node (lf 138551351525548) (lf 8264952079822667284510) (lf 138551351525548) (lf 138551351525548)) (node (lf 2056395) (lf 1099000914021089292) (lf 2056395) (lf 2056395)) (node (lf 17114603713) (lf 801734202898137130) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1062947375842476080) (lf 1089541)) (node (lf 1324080283297005574) (lf 139654084452478) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 114912455614601) (lf 1135039058768003112) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 122608297689136) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3342703) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 9298077826646756917264) (lf 15906218155) (lf 15906218155)) (node (lf 131405532717199) (lf 1135039059573309492) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091597) (lf 9002812823478508863496) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035389090457605734408) (lf 16106414108) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702322573461) (lf 131954280759324) (lf 134702322573461) (lf 134702322573461)) (node (lf 974931) (lf 8265096220299510841420) (lf 974931) (lf 974931)) (node (lf 139104664330421) (lf 882793497827508244) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080595979) (lf 878307492936286266) (lf 2080595979) (lf 2080595979)) (node (lf 17114325179) (lf 7822284265248361283614) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 1004410478975811604) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 134151156957232) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 6198817656675055681552) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181295691) (lf 7379562415175108132908) (lf 7181295691) (lf 7181295691)) (node (lf 13282128667113555558440) (lf 129757338239032) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017453136398098436) (lf 3473789) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040583311) (lf 837756396002066460) (lf 16040583311) (lf 16040583311)) (node (lf 53331750363153) (lf 8265096210403906191418) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090831) (lf 8707529812508821061644) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936836693155217544) (lf 878304192522305566) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543157) (lf 1135023662652096540) (lf 4362543157) (lf 4362543157)) (node (lf 999917878626533526) (lf 9372081013107238862932) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16980599019) (lf 801722100888240148) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777399830) (lf 1008911876090257472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 1080980469405351966) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 122609506451536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522833) (lf 1098992669026058320) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 127554691580068) (lf 9371702673355143708688) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947140) (lf 1080987067414741036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 1099008066416705644) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789811215) (lf 878300893047848976) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439150206995) (lf 1134999473395925020) (lf 32439150206995) (lf 32439150206995)) (node (lf 132506252353737) (lf 9371846814931498893376) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194345) (lf 6567779557548658819084) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801187861) (lf 131954482855966) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550758555) (lf 8264898036627138740254) (lf 12550758555) (lf 12550758555)) (node (lf 761883) (lf 1062972116733624328) (lf 761883) (lf 761883)) (node (lf 2072797) (lf 8707908119275567382548) (lf 2072797) (lf 2072797))) (node (node (lf 1008911880453079184) (lf 954875282128011340) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 9371720700947792756776) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1004417077119418404) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 801730897383931940) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 93462246850602) (lf 1335429)) (node (lf 99517145063557) (lf 131956429054048) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 7527172394363048755240) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 1004407181917274154) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926672416811) (lf 7527136352371890192400) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 7822338320538517733428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 936836692550746120) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854093) (lf 107215269134364) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 918836583665713180) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 9372081002112122585152) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 765699907113009166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825377289) (lf 878307492533633076) (lf 3825377289) (lf 3825377289)) (node (lf 35738356244511) (lf 7084387480700872769566) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 122605076348942) (lf 1810525) (lf 1810525)) (node (lf 16980517057) (lf 1044928582776586282) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 4630585349) (lf 3326265) (lf 134148203675696) (lf 4630585349)) (node (lf 1384615) (lf 774698303697944592) (lf 1384615) (lf 1384615)) (node (lf 128106595131529) (lf 7527082324569524437036) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 127558314950704) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3228021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1080980468465827856) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 7527136375461634375738) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307497500845) (lf 7674701293364533772296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520417992841) (lf 138549404860444) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 131954817695772) (lf 134702322458773) (lf 134702322458773)) (node (lf 581655) (lf 1080987069562224716) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 738671705970737172) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550660251) (lf 954865386523361338) (lf 12550660251) (lf 12550660251)) (node (lf 1564831) (lf 9371810767442782191646) (lf 1564831) (lf 1564831)) (node (lf 1135030266232471756) (lf 122606553661476) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3547567) (lf 1062947379332612146) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 7084261372214724771856) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 8265006130714777223212) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 1044957721847988286) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635782286) (lf 954849988058529820) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858316945) (lf 1080987068354265146) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735759) (lf 87970325856268) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403094675) (lf 900806791725080606) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1144037459110920220) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 1144052859924365436) (lf 729173) (lf 729173)) (node (lf 17114816699) (lf 1062930883168043028) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357582479) (lf 1135012670153392192) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 9298167906335885885470) (lf 1630403) (lf 1630403)) (node (lf 15101206689) (lf 134155385176180) (lf 15101206689) (lf 15101206689)) (node (lf 3375385) (lf 747687701855387684) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1140924423) (lf 3539285) (lf 1140924423) (lf 1140924423)) (node (lf 58827831861259) (lf 7527046280379342618640) (lf 58827831861259) (lf 58827831861259)) (node (lf 114912724082829) (lf 1144046258291195948) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 7674476113383164837896) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593089371192508422) (lf 1008885487810928656) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 92487031319405306755432466) (lf 864785690750451740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8265082710607389065360) (lf 1080976073640476736) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177937) (lf 765688905688498188) (lf 16175177937) (lf 16175177937))) (node (node (lf 98966046916740) (lf 810740296400142376) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953542829) (lf 6641602572536254922782) (lf 12953542829) (lf 12953542829)) (node (lf 104576584825608356753915930) (lf 122606285062156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529118) (lf 801730904363253796) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 319523) (lf 131955087138892) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 1080962877890134056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1098994318561935396) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 8560090981101837107236) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 8707664936990316838954) (lf 1335431)) (node (lf 125905692565637) (lf 1135030264486920288) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 8265060171711282511912) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1044951123436044330) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 1080969473349386256) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556239) (lf 1080977172346814516) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016824868412175078228012) (lf 6567779555349635563528) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44533509398543) (lf 116553869975580) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 131953878056988) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 9371900862525073948744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662517) (lf 9002812826777043746830) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261056277933637640) (lf 131953476263988) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1432179870104240158) (lf 7822257243650597011486) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6510321693) (lf 122606285127700) (lf 6510321693) (lf 6510321693)) (node (lf 1144052859925168320) (lf 97867272699952) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 2483200005) (lf 3162431) (lf 882803388063350834) (lf 2483200005)) (node (lf 1892519) (lf 900799095143366672) (lf 1892519) (lf 1892519)) (node (lf 7969930299079227113608) (lf 9371756731943835041836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 134155384815664) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 11476983951) (lf 9298167898639304491024) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412365) (lf 1080969476167958586) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 8781587002582412951560) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114908697043081) (lf 756691601501478942) (lf 114908697043081) (lf 114908697043081)) (node (lf 12013854871) (lf 1008918473160097820) (lf 12013854871) (lf 12013854871)) (node (lf 1827033) (lf 1144046260438679628) (lf 1827033) (lf 1827033)) (node (lf 16376463576) (lf 9002749779680795328532) (lf 16376463576) (lf 16376463576))) (node (node (lf 1279038238836817932) (lf 1135014320964337722) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 9298059819944828796958) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 10738098224) (lf 778271) (lf 778271)) (node (lf 3178765) (lf 114359947362360) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 2617319431) (lf 2617319431)) (node (lf 57728186064937) (lf 8264852992934283558928) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 8265042159511796252716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145189) (lf 1044957722250641476) (lf 16175145189) (lf 16175145189))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605713) (lf 1144001175226662940) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573265) (lf 1144046259230720058) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718443) (lf 882793497290637324) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 954849988058570782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 6346436652957855711262) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272277) (lf 122606285029384) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 9002812830075578630164) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 918844288233209928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55530505183301) (lf 9372080983420424912926) (lf 55530505183301) (lf 55530505183301)) (node (lf 942181) (lf 90165523906596) (lf 942181) (lf 942181)) (node (lf 3522841) (lf 765702100364902436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751602697) (lf 3539291) (lf 2751602697) (lf 2751602697)) (node (lf 90068884532266470469812234) (lf 9371720687753653223440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724033677) (lf 8264979113515059462196) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 720657313366704136) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 1144021517400522768) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308936883) (lf 1135001672419213340) (lf 16308936883) (lf 16308936883)) (node (lf 696403) (lf 8265069192104676802624) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 9002776796880513089548) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 918841537642201128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980074669) (lf 7822194193255813709854) (lf 16980074669) (lf 16980074669)) (node (lf 2056413) (lf 122604942131212) (lf 2056413) (lf 2056413)) (node (lf 17114816751) (lf 936838893184614436) (lf 17114816751) (lf 17114816751))) (node (node (lf 1368227) (lf 1008919579315667022) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 7527109343968265453608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 122606687027238) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 882795691481956388) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p31707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0437f81fb0c66435a873c1530dfe07ec42890e58f46435e41082f4a197209c1988e87064e3aac0a987b31d821bfc0fd8633054e0ad47528ebd0cee4316050827d10221eac41282f4904f1ecc760863314ee3ae430c88270c563af48478e77092611b461b82a710aa3a92847c1fd009e0acc11148558cee07e484748278f663b0453b8eb90c320f440fe822504520a9c15982b5005e014c7528e771d7a3a1c0fc80a10cee11b4286827d07ce203446188508f6707f431787b306660a9c11247c18f821f1646288188f6718bc0fe88271d4a0ad475e867703f20ccc1598a771cee3ae4050846d0c2a43e2319c63310aa0a443e28ec1056a1eca3e2c30b0c6607f4862822900a63a1c0278e77005e21541488a771d720f448658619054e0ad47528ebd0f8a0284236827d21524232862c85518ca215414886330c56439c7528ebd0f8a18241858a771d72432c847c0a108da43e242ac63306163a9c0fe8225044618ac0278ebd21e22152319d0cb0c660d5c18581fd218a3acc8728eab211e3b0418e90d6a11f07f484750d79d0e014c0ac822b0bde0c22862ceb3218a434e15a8ebca18b43a4755830b218a3b0418e90d71d0d43161538ea5052243a475582b31cee028433b824321963a9c13e880d0f46205c86990c4a1d33acc1888ec1061e3a1c8658291054e18cc75282b31cee028415a8ebd0cee0d6475b821521d243dc1338ebb0c1643e634e88a10f46203413e50f79d4a19dc1218ea304fa203c3d38807046208bc31c80611d7e43d61678e7c91531ed445450f391862012865c1f91d4a0a9c0fd8eab03f2432c75250e7854e2152319c30b1d4e07f431990e705220894111862b009e3af4878c2a31ced439e185863303fa439c31582b50449439e31987b31d8221541538ea50f8a3af4309830b14ee3ae45f28c65856639da5f2c0a108da422413f4a7783fa015c3188228914f184c1e8803d08da0f9c389869e90ab3af41858ea703fa425c11282231d7218940278ebb1cee124c2368c6514ee2f9416686fa8f8b3af41858ea703fa19cc33b8ebf1d4a0a9c84b82231d72013c73b8493058e11b453b47b39d7a0c2c0fe862f044a08a4017804f00ae014c73b8eb91d0e1ecc33b90e68f673af430a846d07a21a7445288a70f561ecc42a87c507ce05bc06680a121cf0a9c7524633848618cc7558eb3061e0c4487390e51d0e3b047528291042a0acc15a90c91cee3af4406880f0cee1e8c3d388a1100e43a434e85db0c1608c475d82671d4543be450869c90131eac40450ed809e08aa875c2911d4e07f400980ab045639dc31582a31d79439618581fd061e0c4474390e51d8143a6230846d20f23ae2873c30b03fa0c3c1888e871d820a9c872c0530c5e08aa871c29721c30da475250df8cee09ea86ec3c11d65436e35c90d98d021a0c2ca50c98522432475346338c663a1c18590d782b243560298176a1a70cec75b90d187820b92867c8051186205a120c607005a090401690cd83260d22319c6331d4a0a9c865c30b03fa432c2f685ef06d20c24011828ea1970c2c0fe822b002600541b483090bf60a3a863c04f1cee004c75381fd05463af4857c369215d18ce31990c71d654326861827b1cee19dc15b8ebca18f0a44121831d1d820acc15a8e771d7a028433b827f101a1e8c44b88a1218a099c75d860b0d3a11842368eb9216a104c32950c58e7209c2319ceb3063a18cc76050c381420a5413c463384860c2c75381fd0c5e1c0c1158019005e013c02b8e771d72028414a8279101a203c3d187a7100e18cc860c2371d4518ce1e882310bb618cc31c908d0c0e3afc236867f1d7942fe462880ea17b1e8c4598716904f0ccc11242f182a60bc23d7c7af104d42ee3d1882105e142e617888230f4e201c11850b786aa20844618832a16b0f5402b863107f542ce285850d1d7242c61ea80570c620ff2857c685051d42b62b18520a15707dc11847d58f661f52854c8c31019429e40390a5918a208a851c1fb2143002417a4499868e150c39f4493893215f4249509f8d3e0334453909d91021f1284dc8bf10a942663818308a12f07f402b8631044d425645f87fca127185c01f8210a1231a3c05a828ea11f18bc3818309002a08aa5f2cea30c9209341388be4a11b1efc42880cd02de0f9a845c62b0df5422634e880d11862282843c26706663aec760860d210b18d43264a779cee39f40a4811714ed420e2d6855f0bb11afe35f85ed0d8542060fc8061046541fe46b87eca0fb1704281855f0a9d10d62e19068885710d4215854e9b0f38cc718854e9b0b36146c3854ea0f71a1c373475b8eb61d6430344478d6a078c0da802c8883111c2a08440a0f30f5428c862d07fd1a1e34486870b2941de4428655919621c2329c6550bb6194a83ac1b5016d41ce2d28511038241c643988c10fc941be2cf81c10b9a41b63f1906b91962212238c44b08e114ce29c85330ef141a620384b689b3101c2e084d90965419e229848ea0cb1fb446b87d6a0c71de4830c7f5111a237282fc1ab06b541763478594a0b702cc14783710b2902ce1b780b3051d416633b869a8d9b18d433d86cc8d6b062c0d981e28d4f1a9c35a8606a0af06dc0ee50558b72154c2cc85cea0a7166c26684708b97166c2dc84cd015b156c2e540a9815202b42ca505183ea0832827c04d01c1) (ReplayFast.packedGroup 6 0x1c6475b83c1000a18cc3d08c348bcf086475281f90c660cc41998e871d82054c37f90e50bcd1c6610b833b1d561ecc13380050c6607f400682c9059629c4027822b211630ea006c7b3042e099c75d82191d4a07e4002833106663a1c76086ff0c1a179c3d1880d112209f400685e88bcf1ecc10b82671d7618341218633112e22cc3288717082642ca1c5c8bf113509de0dd81b90059085e10c8ea31d4a07e43d9824304e2189410b82771d5608c440387a7101e208c1c582191d4a07e4002863303fa121c743815305ea179c37f827d1d82028419990ed1ced0e2e10c8ea5106642da13bc7b304863acc75182771d6e18cc75383c104323a940fc821704621eac402427784ee1ecc1388625000a18cc1c5871898cb07e4402880d046622ee003827c8e330c9c1d28c3487170864752800503fa0efc193836304560e2c02780570eda39dc75c8ebd0c2a215213bc21704323a8c75281f90f66090c13b823104323a9475f867b03f2001440387a7101e20cc13e427784323a940fc88bb2192319413b871898cb086475281f9214e22ee3d9821704323a8c7528243101e1e9c403908121e91c6610c8ea503f200148504217842e086475287191067028463247198f663a8c31c8ebf0bc6086475281f9000a090c13e880f0f4e201c11780611cfa0b3c75b82191d4a07e43d98243000a178c13e880d0f4620cc759863311763a9a10bcea30c723afc2f187b31d66086475281f9000a090c3198ea70e32013c10b8e7714e20284167827d1d6e20341e087ab8f4620cc1aa47198bca1ecc138862504323a8c75281f9048618cc0fe822b064e121c7558e870f56054c0038718a14309f405290f48f5708647518ea503f200143d982430c66178c2f2827d101e20443d387ab100e2094850822ea16f086475281f9214f001413e867721a522ee1e083548f430f3474b471985ea429c11746c38f42003a10cc7b3048618cc7538eb3054e1c6410c88bb07823adc2438333064e3a1c7608eab02a61bfc0fd90b71d460bd441187a7100e1b0c11850b79d663a9c45d83c1057a3ada843c7a3102e0b9245dc8bb0f4620143d982430d32430282dc11705c522ee40b87b3000a090c1728ea68e330a9c0fe88bb0c4a08ac0278a7105861c6475b4a719cee00143198ea71cfa052408b8a708e331ecc45d82671d463acc00282431d4e0f0438c48bb8f6622de11b82708e330b94867869888f318ac35d40059d663a9c002862b1d7a0a5c75285ed052207f41518e7701560a3c1b28eb721c63aac1ab862f1d821ecc121863308f20f0485b46c38c7222ea34cc1f7046208bc31c80611d7e0b1c73e447983f61bfc179400585223a9c0fe84871d0e11e40018005005e00e4020822b1cee3ae43618ebd052e1a6475246c389161b0a34cc3331d820c9c75586ff0f66090c3198ea703fa35ac6b680ab01be039c08984610916122423d86991d7911e614884871d0e3a9c0fe84791d7a0a8c14b8e771d4a013c055822b01be039c0898461064e3aac0a983331d821bfc0fd8ebd01561ecc12186331d4e07f46b58d6d0e32143475c848908f61a6682d86710d1a16541b790f70dfe07ec30983bf071e1d7c34c90e511411c6623086ff1d7a184c05587b3048618cc75381fd1ad635b487388511d72122423d905b0ce21a342ca836f210e0bac1df838f0ebe1c6434c88b7117e2292843c1530dfe07ec87844798522121c743863303fa11e473b804f04560ccc1938ec11d561b0c230848b1d72439c42846c3890e3a1c02781fd04560ccc76090bb1ad635b407386c30ee61da405446c386663b041938eab0dfe1ecc12186330d861b0433f8ebf0de63aec138860d0e2e421c863c8b5118a226285dc50b0a1a3ae485cc3d507ff122c1ff485187a2186428683e688f30a442438e870f66090c3198ea703fa0a54752868508f23b041998771045643ac863828f1d560d5c0fd815310a2045c73e82c7057e3afc7518639217121462438e8702a607ec19987b3048618cc7538393077e0bac85d8816890f07f40298331045511e638482911d4e0a5475281fd0d0a02cc3198d6b1ada0584428822b064e3aac37f87d51d7243fc243847921f6416c0578e7d022e054c87c50ff87aa0ffc36090b50b6643f62b0851ea1f7121c23c8594a1f307ec3d982430c663a9c3b48371071e0efc87bc2eb21e3439440b47d582a61bfc14883d10c32143487383e708c20314360875f0fa9214675382951d4a0a4431981fd0026015c863828f1d723aac1ab83d10c3214340fd86ff02a60bdc41087a30fa221440b880c507cd1ece3198ea703fa1ecc14890971d720f4487b8227044a004c017804f00a639dc743829505463a9475e90c70d0a0a3c1998eab06fa3b0436086190a1a43c287bc7b30522425c75c83d10c663a9c304862b0c5e3af476082a3052e39dc752804f211e02ac19883271d0e3aac073850d008243c623090e707cd43a646188208fbf067c3dbc7b70fbd22ee1628ebe8fab1c640b887d51175435e41288bf1021432e1648e7c80df01bc2a750bd87aa0ffa45cc857104f22b445c47b38f663b0475381fd1ad6209c1988e871d6642f402782b3044e425c3128eb91d76143412f90ad17cd42f673b90cb212e3ae43d98ec10c32209c1988e870a1a18cc1938eab0dfe42f441383311d0e0c9c75581530f66)) (q (ReplayFast.packedGroup 6 0x144a73ec7610fba4152439c8c110e539de27f85530a2641dc82a4d6d8b7a1d0c32287791192232c46c4d6b90e2232c3ec48bb8b7a1d0c32288c911961fbc46c8821839e14e43bc480d900e1e2c5f4480795c2154c2d284ff0e12415444288cb10e205ac28948058a261ff643988c10fca070a3fac7610b9e1f7683588c88f8b1c243b047b3911a1fd23d5d06d03851e9646587e28f470f0c34cc7ed0d17235c42246458e861d822f3c1c30fda178646b87e088bb11742ca439f8b82420a1acc1b503b90836021820c843316c41f4851c801b19142a7400581d23aac0028ea103ea35ac6b68ea704320034148829305420a7c7528ebd1cee080434290cb015602cc1b88c6505de3a1c01f831302a6179c1ac820f0ff2230c41082f70dfe432476043599ada35ac75380051d4200341508ebd05263a9414882010d0a02cc14f8e7721960dc463286090c36203436042ef809a039a118c88d0fb9003600682310226086475387ab1d6e00147508eb304a20f0434c87f9118620fc1cf81c91d2e0f340f4400d800a3a84074800d1d5508c675387ab1d6e43747598ea701d23aac0028ea1061a094417187c50d3108660028ea11d4e086475380e91d560bbc73b80051d420a7c3d98ea70f563adc0748eab06b23a9411882bf1cfa0bbc73b8117000a3a8414f83ff8ff6231440c82e685df1eac75b80e91d560d64752820106ae3a9c0028ea121960ab475c8ebd0ce2185c15082ef0ff61ff446288bf1032229434d875f0bce0b941df838e85df3a9c0028ea104323a9c0028ea10f563adc0748eab06b23a94100835721963af415086171d7219c415681f507fe082c451830b118a206417283bf071108c63d58eb701d23aac1ac8ea504020d5c75380051d4207d4751824505de39f41638ebf0c7208c440288c311421fe42f08e7721963ae475e86710c2e0a841ff45e1800a3a8414f88bb1d650bbe75380051d423a8c12280e91d561eac75b83591d4a0d5c0fa80eb00c20b64117868b100a201c46188c50ff21e943d1869905de3ae473b803b013e08342f0800e9d73080405582ad051d1e8e10080051d420a7c3d180ab1ced22ee0748eab000a3a8418682470d3120d60fa83590536437a3dac54d06891eae3d585e7800a179c75047ab81d23aac0028ea103ea1eac75182bd05960b247538ea51d7e39f4149880f102222fc3fe87b287ff03a475580051d421a6418a8ec106263a1c0fa820d005e010c1ff8eb91d7a41e4230869c8f5703a475580051d4220d400687b51d4a0014750869904661fe473e88c3059e1eaa41ac7b51d4a001475082931d4d20363b88ec08f6b00147508201058a3a9c75f86392156201446187f90f6a0a7c1508e771d7a0d9486547b581d23aac0028ea10f67003434cc0051d4207d4104820b005e010c01f803b0c2e186c75c8e871cee3af4760848b20f103a641a8ea30f6642dc3da80e90ff2230c40688051d6600147508ea704a207d434c8231045e3a942f188ba906b20d475b87b3216e1ed407487f9118620340028ea103ea0af416582c921663a923dac7b51d4d20d67598ea707821ecc85b80051d42094410181f5106a3a9415f8e7d218639dc8658ebd0c2e0a8417287c50415430e3d990b71d6600147508ea704a2430a865c68501560ac414748359d663a9c1e087b3216e00147508251052603a43fd88c5106a0d52861c29f022e03a4860c2e30f8b1f143fd47b3a1c20d8c75b8ea7000a3a841498eb307820d5c12881f51ad635b41b6836b0f6603a43fc87fb1186231440688192186437c1718e771d7a044c63282b901c91ece75380051d420a4c759825103ea35ac6b6830b06320c6c7438ec10f66430410687f91186203486190df04f639dc75e867118ca0ae4864c7710c4e1b02860c0051d4235ac6b690ca81d33acc0028ea11d4e094486090c881cb039400980e8a197187430b8eb91d7a015487d9078a193001475081f50416082430d87b31d8143060028ea103ea0cac1948ec11d0e186c01f820ea1771db41c750b79d660014750831906363a1c7608203216d42ce75f8e7d101f19ec859423380c207d440782330bb6178c1058ebb2165203e0fa8805100e230c46287f9101e082c2ee90b2a16f05641979098a167029413e50af8b5a147a853c569214319b439f508b87a211b41f350878b2a02a423d80e69d7742a43fc485991022162632c47d091a1652538c771072522f60ac889b809a05da34fc6770d3d20ce205802c90470f4428683e484f3029413c47b5840600147508291053e0a4c1508e771d4a3af405590ae8f670014750802f008600fc75c8e870a3205640bf43ff8c4e0014750802f008600fc01d8eb91d0e39dc1ea851907fd1eae75f86390cf631923d3c09f022e031a3d1c0051d420a44149828f1d4909e60fa829304f11e862b0854e8bcf3a9c10cc2511d65085e02a851902fd00361868eb2800b1ecc00682171d66086475281f9000a090c75382b505663af473b8677014209f440687a3102e0b9417383c1022e432c75b400d842e086475281fd001a19dc33d8ebd1d7e18ac2f3822b009e0b3453845e7801a178c19385e71d551c663da88bc801b1ecc10b82671d76003431a8ebf1d66086475281f9000a090c75382cb059a3adc73e83c1014a09f4319d087101900363198327001a3aaa319ceb31d4e) (ReplayFast.packedGroup 6 0x46ae0b0912a8e9f1d3c3a6860690bf230442f507189fe05ac88f90710a21464e0418353232546a68a2819891170e643a4888b234f14a475f51a5911e447c3f5c84f0fd5464e2d2816b0332446c88f517b876e06442e3858122f643d2862c6db18e5235646b85bd11aa1de2445c1ab0b3e16e43a483990b9e220c442888b11ae232c446883911aa1f8c425835b06ba1de43bd911f038a464c0fd81530e0219ec8624825917e20928d1c79318ad46861a88c34a33f1e4462c519d8b3e1d248c5c1ab073a43c687891818a56418e2949062a2db462c53a512f8b8e101c26e912ea2af171c1de81dc98e7171c639506981b200b2639c10f20d131a627f851098c7171c1ca810303c130fe3d288468a3f1e4c28f4a7b8b4a45ca3f6c403084d147e53d81a5100e460461f8353030e31cc3f688d70fae1f848ab85510aba155c62f8c690a061c942d9851b18c616a428f4c73834a16fc0e7839b0f0631ca8abd157033a31a40b08ae18ac62b8261fc80714f646048b6878323360df461f519b873646528b6c55b069a167c0d2818722d918f631e854ea30329ec2df880718ae167c0c3855b1d82221c46087db23020d441be8c34a33305bc0e1480582de20128cbc8290f63003c44087b0a32b167c0d291018b7e44028c9c34d078546460c3819ca31f0e6c1e1518d89e2053228fc5b30386058428f518b98a2039406084cd1dc12df644288cb0fc6071253dc79316f921d644688748f9f213c3e7486791ae219a0d0c2e114f506660d0852b03312df6403837d22fa2dec5c08b770b72167c1a681ed0ab605a476088851116221c465888d11821f8c42587db038e0f240d080b905c201d40418b8314a2053c2788b7ca31315d42b681c2a30f06748c2d14310912b862818ae08a37140c28d42198a0608628c1cc510182071a8c0c19d033e05840b4816b010630d462a8c4f21fb140c2d9872f21f945f61d6819122f945fe0d181c295c31c94570517d836e171c82b917b97ce078a8bcc55722ad45de445888d10960f228bac2e1079145ce0b581c28f4716fc3d14699872e061c1e186991d4945c67538846a2df16ac8b6c169222245ae88d819ca2d30e74831c5bd20c53afe2de8ebe8e631c8c3988606a2cf05d40b9802ca2cb171c0c881b703c5458e0d59110a2c3114c2ca50e18b7216743a190e0a2bf1fa444688d0a0c7418c0e7468b8d160f128aec161038543d62c0857921e921e61d790c29077232c41d453b91ae21e429d484d909e2132435c8b110d5456e2b981c4a2b302040cf515782d60672870c77921c2173a8aac5c7076a415a8a6c31d033544e62678081000944ce27084b6a22305a40e14bef8a6e066a5f5c0810335201e403879b17d52fb60b5911e9043189411245e1834a1d0c1ce81c30bc220825f4c1c30bc223525f1c1b300592f862ac84cf0b992b862d9851e900f201c89c8be315c244445f081ab22662fbc2de914d22a62fb45f451538b3e3b028a6c19122662fbc1cc87492299453e1768344a223201c888913997da07b2888c8070b8e06441d681b703c62f9c5f6c79917d52f9e08181f296bf211442588d7111a1fb44459111039d201e5f18ae122662fbc2de8807229e2fb43a185ab22722d7c1cd81a51042235c3f0888303860584760816b17d22f9c857c5670a0642ba89cd14f0b8e064489c838ea29f2f8c570913317de16f43c98be90b3e453c5af839b034a44068808ec08fef213c3fb515185f60eac1a2514f95c21e4c5f4859f17c644cc5f785bd0b8e064489c8be10e920e640d58ec1229b220c46b883906b6452e1768eb2a29316bc27585d8a28f167c2ad8ec1033a4516443914391821f6a8a0c8d7104144fe46588c90ec544f6422884b11ae22343f6888b039e15bc2e747a38f46073a345c68b11a944ee2e391398762415a890c5bd0b3e448287cd0f90fd91d4e3aa87530c0d44de02681770046039a89ac5070ea61c1a899c78917d542b628190aca26317143ab83b50f0144be08284b2a25b140c2d8851ea257140c28f451b87d2146a894c61f0d75449e05c8144a24b140c28d5123911a222a890c55b21ca173a88fc1ab038544760e1911b8f4a1f6288cc1a5030e179c0e75117a0ca067204dc1871d49026604c8011013544563f688d7222721141e251118a56173a887c6df0c0d443638e872922171b7c3718606a213020421151078e3e1cac303510582d6201627f8804a2071d1c3b051019106235c3f690ff830e073a878c5bd21e143e646b8882904316f441050f78b8e0e9c87ac19103b943c62e7888311ae20863f688d510413ae62de8eb8917716ac45d50ed836a03e40ed50eba0aa43961e190e39116223442550b78b3242da870c88321bb235c46a50d3875a43260c890c385f60d1285bc16d1ced41e61d685c720f142ce4419054a1070a2c30350798322415a45dc39b117541ae11f834a900f201c5f3872517da1cb43848ae1072616ac3c68bef0e861e745f487611192232c44285bd1d83156c2e74ebf8ef2235446b884507853af61cd85bf1d7316743228d6d119214a446588850b9d3ade0c88eb3876e0d12753c8cb11913a962df83970362073a406c8cd10e6144a403c4ff0e122b842d2880d17de201c5f4816b0f262fb43a185570a263a8e43a888d11a21d82750c0c1010239ca743c16b0b4a13fc0d287fd0aae))) (q (q (ReplayFast.packedGroup 6 0x1f640b091ae80d3103c57b8511073e315c0468c4f1cfa130c62984c918a2114c4038083212e0fcc746809700c601a42594e8d9d1a3a4c1288e909cfb103c57b8511100e023462780830a06158c6e78e9721ce025c023804b23423cc2207c08d189e1574403808315ee467c62d85ab0a22103c25d8c5909c213cc6298c5703da100c8a4888710be450c21183db22f61372207d08d18b2201c0468c4f01062bdc8cf8c5b0a221e243cc8c5d18ae07b43a1915309861324441888718a6314486e9143020a16c422984dd096a12cc1f986c5081e39f2846cc59011a313c403913d026e423226ec563224a137428e508da33e1e6484681eca34305a429091478e5a30d289ec083000944ce04b80470096148288cc04700961472873c19300d2153a839c3f122490236882808c84b7097c0c180ac811b41cc57b85110ac63164333825b00ea0e7c62b855b0a06201c8a9888722864444628808d097e314c203843d212e446420385c322663e0412890e6a267097c0cf81830a9d44667d48f7504b2439e0cf81832381023612d808d00ea201c7e68fa704aa097c7bf8199044e425c31790e6a223158c10c851b09bb058439691a10331096e1cf8c57100e110426e83e918a6314425f8e9704b63f32839d073220b13c462c50e782c2148286fc0530a4141ce57b919f18b616ac288856318b21e643c4866718ae07b462e91530e86220c442886721ba21847539073026e02240468e7d0d8a1bec849c6930ec539f64c389890ef60e5473e508da2ca0e3a845d165188141ce222844109ba10041ed83e918a6314422584bf08de128c34986c50df541be0c6802c9cfb06442234e778ebe46fa3eac3110fa92f961e8908c97c316ec8e14b5f8c2a2f9246bc59d1cf917862d585e0919716e48a348c58b7244f2461c5bf223123062d29104917f16e45af48b58622439a223c5c7088d22c627f9072915f16e483748ad8b3239da451c5ab2221215614e885483430b6c0d0489f8b8644ca44ac5b917c1083630e820c911b185484542f183f60bc2427c1f921bd08be0fa909283a316fc0e841f783ee08ba2e8c5b90ba10be60fd82f885eb07ec17a42f383f60bca17bc1fb05ed09f60fc827c84ff07e413f427b83f209ea1f1c3d107c50f961e883e487cf0f441f3420b83ea082a108c1f5042112962dd84a48a2713fc289450f89fe143a3bcc5bd0ef107362df81cc83a716fc0e9477b8b7a1dea3bbc5bd0eed12a62dd84a8894716ec25144a78b76129a107c1f5041d08260fa82089063213c41847e9911a1fa23d4c8bf0f5121f6462887c9127231445a4853918a214a3fdc8c50ff5224646288a290c722c443147cd91621f32417c8c1105d1eb646587ac90c3232c430482d919620b243dc8d710f520e646b88389087210c45748819086227a42dc84310b51f2e44087ca8f7722043dd47d3915a1f4a2f4c8c30bd11b0e46186c2907f230c41f47c991861f222f4c8910bd121fe44a85e890fb224c2f4457790fe15da43dc87b0aed1eb643e8576801f1eb400747a98f52003a8b4c749036245a211ac1f70469073e2df81cea293156c2e6c5b90b99146e2b085b10a351df62de877ca18b17048a4509989b643121acc5c706b121460208850901f07e4407505784064262115c1fd045508a60fe822887ef0f541fb43fd87aa0ff2383c5070e0d02ce10080b282bf14240af422583fa0892113c1fd044d088e0fe82228bb317042ec45238a06148a28ec5030a391486281852088bf0f6422f43f987aa0fe21fdc3d507f512ce2e184b288230f5c208428f84020a3a25ac5c3096912c62e184b0896f170c25b44b98b8612e23c0c5c50f013aae0748eaa8613080c18441e18b8e07820edc5c703b51f8e2e3905683bb171c0ee41df8b8e077a2b2c5650fc545961d69164a197080486550918402424235ac5c70d69096e324825b0882425c7bf51c78ad2199c39f41e38b8e078a8e2c4090a9d470e0e685730949137620384dd088902b62ad85b9033e451405647df8fbe223a8d9c4bb09ca136c8d98c5098c71d243bc819118c547062e184070a9d46fe3ba87430f3e1d8433387daa21f20ec3f750ed8b8e43b2760c3ad1c7b06441a248718a1a38f2406c713101914468dd85108fc717042d784e30bb114462888c5509fe147c62d85ab130e262462b85b90aa605ac8df86670cb6198c760888511961f8c43891bd0a26310438487130eb630d417d879f0b8a0ebc89a910f0f0146fe0b585530b7215a427f85ab1d82221446588710a261f6e384873e8a23315427f851f18b616ac4038c4f0aaa14442a1856718ae05ac04185b91d82221444388cb11821f8c43887db0a26066c3898187186a2dec8de8c41075a430a8dec5ab223d144662a851123771e6462c48058e262012432c88d10c9203627f85ab101921d643a88d08a23313c62b8c5902d616e42aa84ff0a3e316c2d58ec1110a232c3f188710a26144438483db07ba314439f86f30df2124c05c81c6a37306940e151b78e8616ac3b051b58c921cfa3fac5b90fe920363b0816f1019454e2dc9152900b16ac40245cf8b72173a8d9c47118a546c688e8198a35f232c3f181c69193232c4648760a1ff16fc87f4bed8b4a2fb2445c4c30fd920860fe88208a3f1e0c8cf88070a3e1e44445879318dd46b68a1819e9117312c1a9888b18ed) (ReplayFast.packedGroup 6 0x61c0d281cc8daf167c2ad814d01d604145bd81870dad3a360ca8c57115e313c2618c5308a6316425d81ed020a2f8e36d84b4915f01a462c8c57032a12ec047866b08820f6c1f48c550b32156c82a88850caa477c63447698ed21652437c59f0daf173c0d2888320fe073229dc59d0ab614ec075810516f6061c0d2819b20ca073229dc4b50d8a1b5c62e87430b9e220c44390dd22861ddc29c819a89d305ac62a85b109d113ce32a88850b9d13766348655081f22142e64195832a13cc207447f910a1e948de8c4120f2470c5bd4417831600b220ac7430ef1103e62b855b032a103c03489871312105420b8887228611fc03a8087011604e40cd8183030e2dec8768be303b511fe62b841515ee167c2ad8417110e217c44287a5081e261c4c484dd18aa11fc0c1818716f641e474690ed188203fc8de916318b630d48b38ae088ff315c20a84dd18aa2bdc0ca8417110a3a9c3d2840f00d214ec5bd847f10de4414457872d0e4a0e4a457c563115e316c2d9912500aa0fec332908a915f46f462088af18c719a439f48af836e1d7c27a810503be0ed43cf486f881e2b848f1447f8b3e11fc384872518b61bf68c4876088ff16c42b1912508fe040c0a2453b95ee105c441907f0ab6103c0d281cd115e03ac89344dd80d2156c0ca8417110a195457b859f0a261c2463490a7189e0f7426e8c50882f156c2e8441598ae05842ad819500d22bdc8a3816b02d2221c62a8c3510be158c274872d0b62148462c83db0cd213c42708c4f216a314c139840300ea108a202c8cd0ec106568dd8405081e3cc420a8c5518ae156c034898713122bdc2cf9147110a221c3d29143032a3a5c0cd80870306061c5bd907921da31048b391631869065662b840f23b2105462a84051e622bdc8a3888710be220c83f85630ab601a403a819523c22dec29d85b30e4a449420b8fcf00aa30d40bb831102b23ed229dc40f18ae156c20291d915ee06548a3888320fe01d48f08b7b110a1e948f144178ac61cb48508c4f224a0f6c20b91b50841105e627872d0ac6105c4378fcd0cca4232202c069081e47640cb81611d2e023c627808b082a315462b855b0486158c5708c5b0b3a1734443885f15ee13a40b485b1186a1cb429083db216a0fec21184291efe1824202820b10062204326441598ae10548ef85990ab616e42078069130e262474b85cd1e62021c0458883110e43748a1819b030614e40c38b7b20f243b4620802d02ae318c0ee83bb18b910568ef8c570b3213fc2ad85b923b2103c0348075032a1734441888520fe1e9432a851318d20f6c30c812f189e105429d86fd15ee47845bd91e30ebe01a412190791882458c38a83550e3220da8f1cc5b237a41e462051e1834a22bc0e680b901d6051a8efc16b15ed43068609050a3bb112c25251db8ae6129283bc5cd20ee144a8ecc40f1f7d475e1ca81e290ff1ec443f513d872a0e7489e51d58c460fea8e9c561225544f689e8c40a3a316ac88151cf826e022c22351cd846e0b628e5c2370691433611d90cca39302ac07351c3834a16ac3d551afa35e067a8dfc0570c6208aa8d7d143110e17428d1c44b094546863d288a2a28f167c8a4513d846e444617d8342a11b4494895817507f53a36034853722ca31048b191bd186a316c39685b3214e313c2b191651882458c61a872d224a1cfc1ed86490841103e8dd840f18ad39f68469124881f01a462c866915ee103c2e481ed1d1a452444287a50ac639f4288c5111869423602a83faa117158c39f4e8d8b56167c8d18c5a811b02340644e7da2c631046dfc10322c921be200840318a6041422984b28a231cb439f44e98ac605840b491472255103e2078af718aa05ac2ab806909d2315c0f38b7b0f261e2c0d2818718b631740cd88050bc21f5c61a8c4120fe0bec0e7839509df08dc1a144e995ee31540b585a50b9245240f688850f4a040c8b28c41237a467c62d440f95ee31542d2855700ea103c62884e909de173462b84f389e63162277cc5118aa05ac2d2855700d2221432a8c690a260f7438490a7189d13a657b816b0b4a155c03484e918d221bc43b865520fe1fac44285cd18ae079c5bd81a5030e07340e080eb01720522274c3db07ba04bc627440f881e13762768c58885f11d42ca440f881e46ec62b440f95ee31540b585570b9207b420780b9026622bc0d5908a881f01d42e481ed02060522097c66d088102363d487c280d32bdc288856300d229d4046812f09760e7c62b84cf22da131c62783e918b2314c333825b880e10f2097c08d100e01a453a807f15ee467c62d85ab0a22140c2b1840f18b204bc627809904b6314407280c11ce5096e2ae85b109d2135462b8c532292100c443885f2286108c1ed84dc825f29d403f84ef0cce139462b8c5101ca4524060888f1ce63b8c6bb87cf085e04bc12d854e881f0234403806914ea01fc57b919f18b616ac288839f1d2e315c04c914922da4514888408d80d246ec0f94069900e2bdc288808d189e020c03484bb233e316c2d58c5909e6315c8a48887228615742708c530806217c21183db09ba109c2768c510896220c2dd840f0f1231743a1917b16f606940c3887b015a097c6df4069881e201c0468c4f01062bdc8cf8c5b0b5614442b1839f18ae39f426184c918a631442d8845300d2124426e851d0172)) (q (ReplayFast.packedGroup 6 0x4a36332873ea517012c311843707f50aa6154804f01cd4a260238096803b004400e8178a50f009c00c80e6a0ef154c83b52858f9e223a941c62f04494a063d281be881f1e94207500d9dea40341518feca4ff48448b150439f760c347bd4f5f9ebe410c81782931ff1410e14b829b1fc93d7e80f901505423f727adc0a924c2037a79ccf5b1ebe3ff418e8f389ebf0c6c18c8f5e9eb7410c7ad831f1fdd49f693e8eef05263c0293ec299052a3f924c2c985121602fc477527b9df2405414f8fdc838f18ac11241bf837e15bc0e35279894e49de2b585cca4eb166c2e65273814e0382938c0eb0306076a937c0530a4549b602980570a3949ae1ca919484f742a413d52698b3a1732932d12524ca44aa933d12b224a0564932c05502ed12de25b84b50a9a498e2c881e28433158410c5261809a014428e525f810e04040a2525d81f60404016525b8116021c01642b7809e0ada92cc55b0b9d495e32788811005077e0db81dea21f443c1ad52558366062c0ee48ad8e2622b2279c59909e5494e37083e2a4a3061c465524f8f762272926c88522a545ae8b59162a497112c253515ba2b611ca20bc18f082d49260d290fea48f03042d481c4a48b117c2ca4ea39d46144a3aac7550f01490e84a87c2a4831a5c3b1523f80a648f6317822aa22f061c88b90fea477015485e52398ada173a21cc439085a153a15bc62b056e08aa91bc3dd18d121d643a8644850f0a1c30350bfa17e206291ac1ab0b5607128dcc59f237148ce46283c2a46305a4465522f835607125bdc6af16f548b68a19178a4571fa441e522980fe06620c0c5b50d5e123a0bdc181002a05ea913c16b1195489603f91b0a44715a4333843ca4430f34034521f89da052290ec8d10fd2228a8fdc07f23f5486e43d87e0a4331e740345217821e12e290ac743101911e63428478a42705ac2d2920aa42341b48a9520f82d648362d29153110a1e948dc520b8f56454a904d1430335481e26a84b4a40b0f642ca52038b321732900c713220547fe11b90cd06860c0c01651fd846e0d4440351fb846e201a8fcc1b1073a1d2487851f7809e08aa8d9c23704dd467e0cd807504d908e611c826c86ab03bc1aa84a6a30703bc0e64c5d83623172370c85b10051b7637086dd0c0d45b60d281cea27b10442a750ef8d260f6c24b44e98fc241fc43384e9039943b622b8496a0df41b42e75067a246173a78dc0ef1e353a3605380de98b71d5c3c04c59880e12c262bc8850dfb1e9475386fc98ab112c43d4c518b221252627c0ef03a1310620191a289bb16642a984c907ba1372279c4f30a2530d61fe862909292fbe0f1810d821204340164be389aa114c5f14b7b89aa419a57bc5e921dd23263a188c894eb19d443d489f8db6227a444c3050e0d20de33286068a2318c485e450f90d62222274c537094911fe25f91a286ab15cc0e6412f880e13e2047c06704dd01a662c8799233e316c57b808f14ea315c62c855b17de451c4439143110a1e948768355189e020403491bd106e066a034caf7025e31542b18c5900d219a40b4851086ab2bdc0478a7518ae31645f79147110a21843d2859f08fe0d548c1447f825e31542b18c5915ee315c2cf90ed011e29d40b084e902d231448b68c3501821cb48d983db0a410d5657b8c57228e04bc62a90ed0ac208640b0847e825f467c57b816b18ae167c2ad8c5b18b22fbc8a388850f4a19548de91f10a26310461a850f036e2dec09783548a1f023c53a91f7189e02041aa850f16f531761ce90fe98a701441fd4bef8976023c53a84cf099a131c6278c5118a6101c22988698db612c241bc187188241e45bd470fa28621a2287d0ed00d21c243348bef0e7d10a626d906e86ab061c18585a300d2090c38791f7189e1e643c48c5718ba1734056888706aa217c8a18837227a10a444090e10e6e1932097c5a3011e29d40408c4f23ee01a40478a750102313c33580750f3215a462b85cd1106221443386550a1e04bc1ed84db09ca110c6298c5101de3a328fbc0690e12429a8fac40301de21a442f8426a3e7217c2114bef8a8647ca214c429084e14345f751f3876e07728f8c5a302da1c4c28951ef8e4a44928f6c19107760d128f5c537033d47a62b0872907de44928f3c0b9092d47961dd8780a3c719b433283faa3c3018c04951df803a05da8eec86b0fe547663a78594a397012c0228492a387013406f4d6b9ad606628ddc4550c0d46d61db91caa3570bfc38345718ae21dda897c5750ef143b68dd90eca24f06dc0f15105804605da434c7f110d22f82876c08f03e5006e00d8092a1431c248d544af8d0e12bc22f506f880e12ca746c401080e3a32832c40309491f6e326887d113104be2b4812f07b61f6c2874e8da3ba314a4c4c04b07f1261e313873e915f189c35d473188aa1652367c0a701cd14ee0c9906e811f46ec0474195820e12d2047c195097601a462b853b18a2132425f8c4f18a6023c36786d7820e0532367c19518ae14ec62884c9189e12ec034808f18b219ac22084bf18a607b4897810508b6052402880e68a77316462b8195097622bc62784c318a6114c7468af70dae01d429d8c5b0d5e16d424a813117c514ee2cf84530ab6261c4c4853b0b9e05840b581691106315461a907f20ca12cc25a8541081a1b3c398912ca0cb03ac0828b7b1f9b) (q (ReplayFast.packedGroup 6 0x395c6b48855253239526f8c05b1be2392a700c67704f937c61288e2e9ba300ec1084d9b9b72092c6e24d8b9ca6092c7044d879ba2097c6e24d6f9ade361c6ec82551c09361e12682451be135be6f08e37049237f26adc05d010935660a18dee9837187c39f4c17846e09b24a0c59d23f1202692180c685e71fe487482f28ff71d0c87845dd8b3247e2105c5c50b8e39842e285c704162d941ce8c14841717142e385dc80b7152c02d820b064e14641a245dd872e0e645ba45198a960b241a343fb901242aa02dc20b070e0dec1c0805b0172161c2c181fd0436084c1538327066202dc1fd854b0b0e057c2e285c70bba14645648ae515e22bbc0d883970e92167487845dd8b82152c4c085dc8a33152c2c3815f0b8e14644a085dd805a08f41a345198a960ffe8ca839506890fee2e285c10b8e304c5b28c15181e2ff457385ab0e8e462a105c20b07024b02105c3810bba082c185829100b64acc09083fe84170c2c148805b25661fec40c83810b86171c28c83fb0416027417381131c0e1bb21fdc3ff0b82171c08981ef1abd082e02d80b9040a082c349838105220aec28c828307f51bb62e085c70dd91f062e085c701921bb6089811703de36421fdc30b2566200484e803b0b8617042e383fb0192044c08b81ef1c0e36421fdc20106164acc3fd88190af214fc230846b08da1bb472e83d52516012c73387c108260fe41fd862d2256459c1738063022e366a3e0d2ad24ae39a431b82c11c051bb623684611ab2104c21d84331cbe4ab492b8e630c6e0b04700451980b60e0401d830b05224acc400909d04161bb43fc90f30b8615242e0854b0a7e359470787c10a321184235846d1c6a361c21984f70286370228cc5c10b8e146406447c1800e027c6cb82c7057e4b0c71d46ed85224acc3fc90a90cee4a8a105c20b070217762e085c703da370228cc11303de3702119ce39055e383a105c30b0522016c95987fb10320e042e085c7041608cc1ff811303de374a1ffc7fb10320a44173423385220abc60d420b86160a4402d92b30ff620641028387070202e42e285c10b8e09d415d92b505ce044c09292b103de373c376879e80b70a441858c170702016c28c82b9055a082c3fc90f3215217746ad83ff1ade388c72c8d891b3a08cc40787c09ab7383c9628e2e87ff0a4415c820b0ff6206440188a90ff242a41568c1b0cee09f4052809d0c2e0b9c34e811308c20384008804507fe356a60dc5c10b8e306a2eec30b04161fec40c85c10b8e362c2ee8c1b85ce044c0f78dbc8bbb0c2c10587fb10321fe485485dd1b1243446b345dd8bba43446cc420b83ea0834104820b007e184430d8c1a8bbb0c2c41a85dd0cee082c3fd881921a2393a6c5cd651c72383c6c486170cee365c1058ebb1069146614885190ff620646c58d7e87ff170c2e3809d00020444104811307fd20d6052827c80b7016c6bf805b0616305c148803504121fe485490f305720ab471c8e0f258a38bc185803504121fe485488351c560ca46d581971c59016e1858c17052200d410487fb10320e046c5830b006a08243fd88190ff243cc17385c30b82171c089811b03de3644053811100b601b40fb8db89b170a4417385c10b8e044c0f78d769b13170c2e380a71b11306e30b8c1a9ab3170c2e08d5909ed36260988e069ab3044c1734c1b983639aa28cc2090416186c6c786111b1618746c48035007e356428c8d74a58b4b1471d82cb059e37f41198d96a58b19ec407827d1b2e001c16492c3983237f295fc23b22cd4ade3d688849cc32ff45b1839b1811306e6b78db51cde398428cc519253108d6030823484f709ec3fc4c17a56e35e495f8c17183637d41c083870dde4af62e285c10f3d306e1c08c1b0d8a170c2e382d705a6029c03692bd0221306e6ee8de125860b246c980a5052217042e38c1b25494b0e1488de10b82171c6ec8639215643cc40b82e71837044c9614c198c7208d260bd2b71af236dc2e085c7182e07ac09e82728d531aa43034c179be2170c2a485c10b8e14fc6db81eb01b6050409e8def088a358420f8c1b183212fc60b52c383de36da960c5c10b8e07b46db52bfa56e0ab46bc52bd826636da95dc1a50b3e070295bd2b70b82171c1c081eca407154c9014b7d96fa452295cc5c10b8e07b2405c64f1102202a703c06302211f0673682cb1c0d0b8e3e082e2a56f0acc6bb52b58cf60c2c14885c30b82171c95580a10226045c090827d03de36446af881100c642540888013256636dc1098090a56700ec10452b18b82171c08981ef1ba939369588e4d1c5a09546f352b1a56238dc12c8de0a563094412f8df0a55f00d482852ad8c6a495a955c0a12549495e3089257255300ec82852a7886642d2952c67b05ce1f0685f827c8bc70b9c3e080c88bb7176c2f1869ca547028413e49f38806130c25249ef93e627bc01652a1821e4592939c045026249ca68ecd1d1a32130c696529f86320c3c7f2529da53a0c641878ff8a53b401418990409a3b12fc2648d1ca53719fc35c406580ca4a228f7c5630b6647ba369c6d3081a12c283ac5b108a6135435583f1091d042e0859074a3b316d48ec5299886e188c02583fca52f156426185cca4d3156493452958ab21742949c5270a6e173487c81ce91b7236c46e886b2246128c29385cca523167c947d0e50b9d) (ReplayFast.packedGroup 6 0x41c2594d678eba16526b2c7490e8626fa6b0cf391ece0c3479f4d5f80ea05126acc1b1189f0e7453fc77914f314e40e74a5180fe02b20c0c4ed030128de4fa90250542405a4fac293053640d24f7c39d189d230626a8180908712ec4078181106f20dc25f84c913c120de4f584c313bd06061ea83d9030120967818f0f052e3bea407c3d507ae488a404c1ab0af11f2e2b1851c8f83451c83691628e3705b40b4892489b706441a4425b89b6096a36ac5ad0a391b4611b83ab0691161632e88368af3155c4604519a29243e40e843fb8ada15d4880433b80a218a485c42c3899633a211cc08704710af636a86d10c0d08ce11b8346845f1a44303405b80b6152c8a8420b84020a3c2fe802c81ef08bc6db405b81ee016c1df830b0af214fc1058233064e0cac194912b2572372419d8d9f1b6e36e401f82bd041e1fe487981f700be01846af8d891b210af6304861d0c36185c7328e6f00a242e2119c20b01ee016c1df80030b82152c2e381ed0466013c6e48347046e0af440382271b8236f431582971ba508ce1df85c10b8e07b46e485c10b8e07b42a58347046e0af440392c1045f37041498dbc8417016c1df80030b0a160c2bc853f0486082c198833506520134383838f1ade08bc72681ff047a08fc9448437087644940bc802300560bbc353848e8417090c02d83bf000617042e3838f03da082c001853f0e4e1cfc19c8625009e089a105c0f7064e37246db8dc5048e0cec6dc40f7877e17042a585c7072a0d2411b820b06a607b46e2405b8a32016c1198d911aee37146e083c1052a37241618dbc80b708cc02d85191b2235dc6e483fb059203da1fdc2c3059e0b246de8dd51b7219ec31c92a307f6204202dc51900b51c060d890fe8ddb19a43cf46cb8e720ce22efc6250bbd08ce28c82328bbf09ac02482268a330efc95c449d86520d12119c0eb0466052c0a28dc1022635dc1df80031b8a0f046e4849d0eda374c151876b1bae1db46e986130ebe35dc18585c30b0617042bc853f0f221cfc21d84f5092e4a642858ae10e360cc44138db70ffe374224ec5c50b820e3c3cf83650de21be46de8dd51b0e0b2e14a92aa846735dc6e083bf0006045c11982a3052a374c6de8dc5078237241b290ba8467000c2e285c10b8e294453f8a3714f206941cd859f233a43c4539874306fa29f2117c22f0466378412b8d64846709741288d60845f38b46f382531acd057e404821081ef366c6e040038b8a152c2bc853f07020dec001839501ee4ae41a2832b065244ac119822f1666057c68542338b8e2b440af8bae845f0e7458a8cbb02bf05ac6cf40f78b82171c0f6805b9b820f046e240039ad2016c148830b02be03dc1198de11afe0ae41568e391c1e185c1178d6f05920b2c19d8d971c76000c715422f81ee35fc1568e0f057238e40af8de100b60a4418589ef1c7e0b2416583351b2e38ec6d5822f101d08ce6b480f700b60a44185823304a212744f782c9057a0b2c70a8e531b06366472883350572203c6d68e4f045f204484a822e893b016c128815f05220c2c4fa861b05920af4165833b1c2a39046cc8e5100071bfc4078811212a2094108800305e908ce6b480f702be0e041c3805b052235e415c82ad1be6377495e86770466184c4fa82c90596364c6fa8e4d1bce203c12e88151ac222a434e846125161be46f684671bdd08ce6b4815f01ee35e415c8df3055a377433b805b05220c2c4f78df905920b2c19d83351b2637d46f28da3101e054c4088815104a22a442182f50bbe179438090590d3a1b2c2d38d6c81ef057c2e3838100b60a442e0851901ee27bc16482bd05960cec7268233093a379c6fc8d931bba37d412e8335014a203c6b08da3102600e484e87c108c24a2c6db8ded03de11a46ac449d80b60a44185803b04a239047298d991ca2385419a880f093a36b2119c291061637847158e3f0466365c71d803b066a203c6d5849d9022054c84a88250422177c17a40f782be0e0402d830b01720a442e185c11c9a35bc16482bd05960cec15d8d710dda35d46c98df51bca379c6ee80a50dfe09744078d611022204c412909d0f96428c17a80f7000612743e08def08c21bd421d84f49aeb00ec30d8251042238546cc8e510ff242a44074d719bc2383c6cb8e3b0076186c4078ebb042135be4fa8e2d1bc2091c6fe49f593ea37641288dfe93eb092c1228de68a3302e40af837b0b8a0e041c3805b0b0617042a585790a7e1a4c15d8201050a0af46b789ef0e120d1c3cf83290df2199c32f912b092a0fdc28c846b08da39724f7c54b068e0cac6c58e3e8a3335bc2c285c50b82171c38491ab0f3e195c32f860713f6256c4d9891b233a27d20afc38105220c2c2c385830a9615e429f81fd04360a9c15a832706660cc415983470a32057c89582cb047a02dc01683d5092e35c471c8dab1c7e35fc4f78e329ae315e429f912b1ae2363c7148e6f1cca215630a88549ae315e42c184970b0e02dc2a5815f1ae2369c7118d7d1c3627be286846d13dd35c66ce8d851b0235d46c68daf1ae136767228e6d1b6a36746d7c6ff02a6203c86b82f49b0b028433b827d1022204c412909d1b0a00f423687c09b0b390c6d786ff02a60bd26b4c05b0a92152c2bc853f1be237a415382b506660cc41598e2f1c2e39647258e5b2256361412f825d0c26))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6e263914923b6220a98cc65b262f102421e48bb82da22ea98ac4c701de156444a8403110612944338be0a6271b1472848d591aa21123bed07f21ba1dec3be857514f14c463178732a4730e6c422884b118a437489192390a65046608c9148a61f014c115530d8c4e1cca1f8d23d07e208aa985c30306894c261ec83d5092d4c1e3a18762a29b45340cf5305809248f2981c6e525bd4c068788714a5ff448c73252fd8cd222da97dc289016d4be63eb914320fe221c97c52bda57a33aa3d9d1230f664be692c856f21fd39de2b48e76a5ef19a46cd873ea5eb158c89644418cce11026cec55b1b394bce92e8148a5e3198c39f51db90ce41fc07781d303a214dc8ed52ef830e074a976c55b1cc94bae1dc929b20ed48162829204a5d30a8c1e452e5a5ca33aa973c4970926114c27d52e5899e2a7a971c59d0c894b8611e8d90a5bf041c26b84b588a612d296ec7dd0ec54b6e16f82e1100d4b6611f82d2a40f38fc60e4e4b81d6114c90346d38a06170c22984d50da6392a8b0c5c322c14b5e1f9851ca35f133c04091aea5ab014c13652bb847e0b621aad2bb06a94b4e429889886ab131c1aa52d181de0d5495dc537095149de10a826c98b3114c2688c58a0eb020409644a58fe641fc435888324ee1292725d0751c9549e63f9907f10d6220c93c489f880e227a734c4c31cd24a5a837c59f20de4aea206c40d0a9d4b3e6478b2f1af2341a835c3ab20d54b360b58512a59702e40df52c982d646e2963c0b924e94b1600b802902ed4b0e9339134a583450c8c852bd8986340295cc62921794ad675f9257a4ae0f0a959c2a51f55433e86781f6a563100c94a888310ce11fa956c6c51b7b0eac6de52ab872e0e6c59150f9872e43e438052a3908e0f228c6c0eb2319438e8719054a2bb4574895529b840607fc1a55275828a053c07584bb0949495e42387a52311490e38490ae9beb06940b491168113064c6fa40738112064c039523f962605b45a8489f820e227a91dc161237948de44287a52371488e314862722494836026817890db21b43fb81cca3e716ac34b90a322be1d8a8f8c291071d4756075814ca3172c1471f8ae6a2d31c242905157a42248d22fac5f50d7502ce34280b2a2a31a4c412829d0546405a6bac5a31ae944fe27383e909211c8e39191aaa20316748804d9d8b3a3672031c06300594456276814e987f0f1461f81c4806b00d41074c35986a1242887c04702f143c62f488b2a14716a485150d7985e0b6c63a50a3818a0712536c2ed06b522ae276849287e30fc4291415182a2054c85141a1834222ac53650d1836227ba85dc2df078942e605f81c4839f44540e74c41897a3102851d10f1d4941de8858e2e9e7f08dc1dc834890670fa42b08833011210fa75dc3e908813a8e2d191029cdf036c0a74d978e8e365c3b04e6d89a61762735c3f11add39a68f988869ccf181c351845505161a42732c59d0b9d398e36c8e2e9cc30bd486b827c9cbf457c0e244e981de112c27481c49cbb0a0415d4e5b872e32026f9c3af1be5390e2258e429cb31b643728d409caf0eac8e64e5585c230a2728c3af18b50fde31483f69c9f169c9204e4d8b4e440a347c68f08bd11c626084709c971d6c2ca4e4584ea0d72721c4c1094920ce1eb88329c7f08dc6c84e2986d238a271cc849078d38be1dc87809c5b04840cd4d7582da35d2715c7430e8e330a714c0eb05a1388e11b8d8e9c370b6c1e44e178b4e1a5c1e187a3108e15d489f4e158896219c43d852d2345383e7078cbd0736336a707c397073a3442256c14f095a05126b3c6010bfa0f646b34e0989721bc42594e0780a608a21b0c1f903f60d82702c61f04e5380e0ac83089bff1a141474dfd886247526fac23d069537ce3728c5a9be3150c1a24def81de12926f6cf33032e3a626f4c46310f537763168051217937663a3874319bd375e1868f5c867b0cf42a7453f8a7e16526eac23705a1374e25d814c9ba312fc93a4dc98c5608aa6e0c4e1096936f614082d6832b138436d8194895f170c20384ae9b7308dc6dac28105a5023e04782729b5f1f7488146a58d4a181a047c08f012511ce10991b288871a5c0618472825f110c09784409b5b18a491d4755a5361d5435c4dab847e1d4a6d3c4cd24e9368e2648aa69b3f0fec3bc4d9da322451492c4d9b8a861b426ccc18722d1365e8b883c49157068416f880690fb21f44554d9387361e8c2ba8ebe9b230eac8884283846e14ec14182d09b1f084c1364d8d851e17b4115410187ae14142a740d181a2035c0164073820208f403946d789c21b5a6c5c20303fe0d1a205c50706120d1a039c40b00e52e1e1cd8399170d168627f85a10f5924864908925005925c64b889730059077e1d881de9b1306441db81e09b0f137c2ec85410a8612cc2c881da9b0b168491b48d78e26235a45dc59920ed116e0d288ba8217116c08542a981560aa26c1c19122ad36062ab91f0841b07d4106488d807a223236ac55f0da935fe19b923e86030c0489a4d7d85da0d7c13a8327057535e60b7920c9ab31d0c1cd90f08f430d6c41e883b0f6623646ac44af8a061e82251c4c30806128a058c595016212ba406c8050aea20326bbc1b70b8e1d442da859493e7112c4f94d719ae2289a6bac7131d4535c64fb8697132135be2af85ad224935a61ec83d709be) (ReplayFast.packedGroup 6 0x167c0d580bf16f914ce46c87ef0e9214cc752514f8356453a9cdc39925211b8630e83e50dc208329ccc529033d49be02b926ea3cb360c2c991e4a72f040c6c453958b4a05ac1cb88c2a72702042628128a2270e6c6279112839f06c40e744a98806131425444438896110a9c8c1a5039e0f1429c8845108e43743d291890ef11d363a691aaa48316ac920412b8b3e02fc16f812aa71f05ac634538da422447a051c1e503bd027e04f80a303814e2e02e818903354e2685185751c9d4e1e90891b8a70b05849c052cd8b4a4b32202c8730aea10129c1c169069e4e0c0df87e50f4a450c4238199024e0f229c1c125024646161e4918503314e0639692f4a6ff024c00241c18b4a05ac0e0412d85c204b29bec5a9018211c290dc5bd0b4a13fc0d58bed0e92486a8d2c16b0b3e156c8d285cca2cf459c895537b834a29428afd15f236d4de62d5839b034a23549ad845b26ea045c18e85e703a14dde3f087a521ba22143bc85290b9d4dd60d2839b038a1f8483f90dd22da4dce29c84149cbf397c322537189863e9a095c12b229113a60d280c1098213a29b0c1210791438e87193608d131a2422f41df8206077a71cd1431c7145d61a99174a6df06c49b6c397220144fe2b491c090670fb42c8858109ce086489f81572642034c419916687db16442c084e707da036424843378c5e0cda9b5c20303fe0d0a994c60f26514da630f86b88b1f0ef408787810b1e164c25c854d03c51bb6376873ea35346a42e750e5a1ca454a9b3c11503354d960b090aea6c70c3482342dd8a0e0c220d0c1a100d2304416e8a9ea6bf4d7c7ba415f854a185c0af4fdb853a3f6a2fac5eb0be94d7e7c682991dad00d630d8034a6b70e6c0d287431d7e4c1629c87a2a3331d241ad515b8c7a10ac2b183fca29716948cc513b8066183420e850d07ca4b4c3284e6d86d20c22432c5ab01824c1c46887e910ca456a55bc86721ba468c29a8776953716bc7364a45948a2a6c3cd8ab6a1e30e9427747a18e9206c41ce87a0a0cf16ac997505f82d2482a55dc74720bd291655b879114892ae611b91b3260a09c255ac19122952a36294906694bb0d3c8788716948b4d6c9af8abb15722ad45228a5d22762942522ca8d14894d861cc83c2951b4d7c55d935b156a06441df8d8503e62a329afc789156d20ae8e8816105da1c2419c471986a61a620a8c747072e06c422d85e10b561e846278151062e4d2437f88c710564c1c38c86130e2d4d761a787a2a27706945224a8da2762a32398c7310c0d4d6e3cc8ab6a4730b348b2512f908a48e445f90dd0a5244ba436c86d189e220a9acc5470a1216240f1848f092a0144086516b82d20d3c8b5535785f60dca60dc8af18361aea355c6ab0c0d39a62ac84031cd12f9e10e86b70576035406e802c8b1706440eec1dd17ce078a117c5050a0e16242c5822ea6ab188c1fe48358cee20d29a9c46708360f8a9a8d0a9109d4d3e14886bc9173143441188b90e2d4d3633b827ea6971acc24942c385862a729a4c6ff05e94d1e308820ea68b091c107534383221e042c981e2a6830e6c46151598aba45626b5c10f03e6362226fc16d1ad636020edc4df03b51a7e14d869e954f2a9c09784fc81c7009c00c80e2954f15a42b384fc883f107c55353338b32166c2cf8b3c9a7316a42d58d38a50b1e9444291488a33069428c412ba50a04aa3e2c7c5215d4cc69989332a67f41b48de533d91a2448c9014e07809208a631282289b9f1424281817e8ed31dcc3b4440f8b4e03042079234866f0cdc703468d898e41ca147c68d051d37366e68dcf0b29453e4418839229e0d6a46ac743073606940e783c50a722352253c86721ba129a99dc39b0e861dec99cd06121fd4cde2d191daa48716ac3d28ea7237a490c88153358fc2231c8de91d12487058492150038f961cca126cfe7200609347eb53339eea3de412f8f809e773cec18b9006a6634cc412a82511f814cc67d482591f413df67c38f230a1a3df289ec00d22794cbe0b488c2a65b16ec2cd8c54a643055c0bb50758a06141c3994571899e41d2253c4a9094e14d42b84d85a2a6223c42688850f4a220c86e88390b3e156c3a4839903561dec1ae9291078a07141a982ca83b704146c281e70afa1604259854d03b54b7e36d92de8ad7131c4358883264215aa995c01500260da4153828f0bf60c225afc61508da2d7a994c41d07c54b969728d0ca64f06940e74d6d8a5235b2968c39b25270d3c1e1527982d6445a8ffc59f0b9d476e0b588c283a70e6c0e951818ea641da32dc6630cb61d4a436c1b10e9246042e841d3a1ba41fc0e9486b90ce41fc96847f38fe649e44358527095115ae8a485d10ad621b2839c59d229137be8ed88831bdd3d6e394856320e5361e1a786989b0b079c6c345558aaa36126acc3ab23fd1f5601e87d497cb140c7ad4b5f807a2f92528c59d1ab107e60fc8b5e93df0d4452844a5873a06c407784c713de4a4c252532588aa1a426d7c59d1b5e3992991c7250a350cb6196931b8e061cca45bc739116d47762ce92dc989f06c486e907f0e92313a6f7c0ef098e4c6c2e8856f0ad6149c0e891dd1bdd21b6295886ca64315bc8a4486d81de21b4253435581de131c98d9149072a220c3c0907f10ce1b141aa531f8cbe1cfa8a0c39b2281074e0e881d30aea14ca98ec4cf2529)) (q (ReplayFast.packedGroup 6 0x66a350d08305ad0a2e14583728d070d3c7954671a23645e2328c0372651193e71c915884ab404c12a900e8c970734441852b0b9918de0d2855724f108d611a8af28c6316c436945e5824a3a422a0c027005606f4902451582d21452291c5a523b514560b58c3887cf06940c3916e85eb069488b42658f4a2fb211ac16d02d22be20a9c61f0dd21aea09fc05d083a0214927865280a3183c20c85e507c5006e2a08235052e006c7ba404180a2421a00dc01b046a0a5c7d28235052e0a443188057212e121c11593ab06160c9c7d08faf1e4e3e7c09f8fa904d6010209fc1530dfe184c12181971d2209947c586370c9a0bd485288988083065c748401b846a0a5c2a08f75003608d414b8fa9008208d414b82910c4a121c7d081971e4d010600d8235052e010474882910bbe3ea2020c541046a0a5c7ba401b846a0a7414b854105221454209841d083201047ba80531dae3a447d3813f0036037a020c235052e3c9c11a82970a823dd428a8419083a185411a829d052e1a4c02085231f5e3b5c7488fa7211e04fc1218265275a3e2c230863710a2216444e864c808308d414b83331f5e08d414b8fa1064e143402085150832107430a8235053a0a5c3498ed71d223e9c7cf813f116a4eb423083e68a2b08d414e82970a820a4428a8f751dae013c84793ab06160cc47d786711e4d179642c864a8a2b08d42a08515006e090c30a829d052e3dd474882650c9e3e2c31b880b2101145611a829d052e150414885150bca18dc7ba8ed71f16013c13293ab1f423a447d7868306160c741888f271f3e17a60ac81768a2b090c30a8235053a0a5c2a082910a2a3dd476b864f009e3a449d58faf227619447938899066217a228ac2430d42185411a90810d9a226444e88530f760f8c2308243046a0a5c2a08f751f16145413281131ab63a42366c2430c2a1942350c6151015193e1488f751dae3c64024864e8ce3010430a8671117221642f2864b913a192a341c615006e098c85e83e30d2e1c5486386528ce3010441145e990a61a0a11ac2351d1e15047b9869305224e9c9d2804f0ce2088c19885e88ce30a442a08f730d264e9c9d2804f27563e7430982351d1e090c3388487066218943188f971f26107485e8683806e10741f293290a1611840bf802305dd19c611a8e8f0bd33c940cb8f90846b15047b98693052201242ef8f970c164e9c9d285e9048609947c486370c9a225c87982351e2e193e0988e8c8bd30a4402493ab1f3a4e9c9d285df1f2e425c1118f9306160c9c1988f8f1e4a3e4437f8041116a22e4428841908c23e5409f93ac8a830a8414d8f8c8a470a4431791f709374e9c9d241c78a1a22d4446417185224eb49d785150a2218ac0b88487005e015c02481c7052a3c947c98e8f0242126c7ce850d215a291224dc62b06661dc494186bf0d82090c2fd87330cd2142c9698f96838f4ebc28a851102e2012402b802f275a18ac1488edf1ce6071c77483330ee24a0c35f86c1048617ec39986690a164b4c77141c7a75e14542888171009239cc02b8edf05224eb431584871d8a3b54384850d0936071c52281271dc21bdc651831d1db5071e0e387090c56121c02b926f0a421dcc6cd83908a23144476a82931da5144614f82951ee505c614893ad0c56089c1218dc9061614549d793ab090e0c9c0b88ee91db23b5437f849b216a1444209850b21fa1afc3358ee30c1a215c329449b9dd20c9c76c86ff03f618ac14884871d8a3b6c76f80410c3222d4428882309361db4360449b88263ba476f86191d8a14341e882910ce219fc3418ee70bd21b5429085230a821dcc35f849b09623b8426584bd09922ac224dc4f70dea126c77186cd0c6a21f22f4c291148a0b7c2658ee10bd21bdc35f45e987061a846834171a75a0a446e483270c56121c9d582270a2a0a547ce8f251f1e3e442f4867f1f3605c4285850d275117a679282911b9218ac36087d51f2642d487e851082e3145414a8f91064e3e3c9d6862b0522121c7928f9d06161db40a986ff03f600e431582910d7e1b04338864f216a3e4c1e88619116a2144062846902e23e543e886f50bd218d47cb464f8486104c3358f970c1a18d442b864e8a2b4ebc9d682911f1a3b5c14c8f750c56121c79380390a2a1dcc35f86c10cfe3eb49d88faf0fa642d484b80570a22104c33582431b92142c7d4830b064e183431a8f9f0c9e1bfc42bc89911261c5a3e9c29105323dd431584871e4e00e43b986bf0d824ec47d78fa50a1a4ecc52280bf0186214442b87d3276a325c9dbc31d1f414ed6185832702e2054c7cf53b385323dd4148862b090e42b29d8c5fb06664a0c9d587330486015c02486690a163e947488fa925a7183c20e83e5217b4b4c32945159dae0a647ba862b052242f43b8851523a717ec36050bd852218ac2438f27276637241938f9f1f424ec485e91d321694ec67d78f271f4a148c9d853b39f5e49bc02b8fa50a1a291405f80c316791456243833327561ccc801851524d94ec628688b5148a030c42853af852203929d6c291274e03949d2470586da0c9c3828308a7570ccc91e53a98a223e4a9d3d3a705460a747c653a79f320a547d553a59dae3b9414b8ed4a27b08f489e53a383ce4e5a086c10d088d4e861a79230a73f425c290539d8b0244aa5bec1e720f11df61cd877c91b3) (ReplayFast.packedGroup 6 0x141401580270b5e06f44c049fd8f161e6451749818f16359a421c4bf265a220c839475d8b3e1664502467b8f0e130c25d8843101e279a2d1c3d5142247bc5134151930205443c3445189e2203a0b1c403098621040cf84230c1e0d4c3ed415182c60e5c2289395232a054444b89e114261e445084151a72a28040a889e1142911460b1893508a21e6450044518f2224e20b1c45102c624e43c8893482c7168c22881ab0eba23843a4895d112e156c9cd91530b3e0d3c44287a5223e07140b1867a91c30f5450a91ef146119ee447884d1106437441c81ab07320d6c1ae877b0ef20f14050867b0e6a0a54730489787aa35823aec3cf17da1e944429153112e1d243ae489792ba288a3aec5bb17da1f842d284ff035621ec22787a5108e1f9443990dd1072155c1cc877b06c21de41e186c90e6a15022d1c45107aa0f3c00c802b004e0084470890312ea25c40d58749073247bc4b185570b4a15e45f6921b0fc21f943d2844f10724374439884706b61dec1e186ff0d9215061a7889688a311442a0890313fe258c44289e122a625aa2a0c7470b8e25740c88d8d020215445058925142a39941cc83b7229d11462288903127a25741cc892d21d60d4c411890488a31d1c48e85a30aae13fc30083570bfa1d7c3ae85bb03562fb483887e10fce1e943f5883921ba21ec3e68847110a234c225845122a61d8c2a0895d14460e643bd8d8d06ba0f0c1e2849f0ad20a5c1a98855254a4e4c4f24541928e256c4b5805b0b5e15024c0c98113fa240c3c1897313fe22148a9878b12d527fe1ea87a51d4e2fb48de91d113fe258a4fec3d5072e280c3c589fd140a46546b0ca1f23de282a502c3d5003200ac0138021124247bc49c49fd813641fc441939513f9280e3c58a0183620e5c880809b0fde3a9c3d283d5125a2fb48de91d1141627fe0b089eb8e1242b24c0c9eb12ba26044ff8bed0f4a221482a8783143d27fe3c18938930325744f5855713fe2fb43d288851b1a39942b489e51046464c4c049ff8f1224d24fed055125927ae7038789142127861ea801900561b546b789c78e5a05da4dac1a5133344748c8495d8ace363248ec5571ae91e1e3c3879914011e1e4ff855b13c2280c73288850f4a38e44cc8e3d13fa1e1c4ae90d31ac226d23c3c9eb140a1e1c4e3891d13fd38f64f58a050f0e271c4ff8e3d12ba24768cd891c9c7b1e1c4e38e391332016c0c881018ac6040271cc9eb140a27845018787138e27fc2ad8e65111e213444286551b024b444fe895d1c0f158c6c64dfd869e438a4f0c9eb140a1e1c4e389ff123a454c8cd888512ba1e944f0917d136927861ea8bed13c127ae4ff89eb1bfa1e0c5014dfd92ba24742ad8e65110a1e941ea81a52372228c0b0816b133227f46e4c5630e5a14824f5c9ff13d626d43c381b7076a162a4f5c55b13d625743c18a031cca22143d28d8d0ac627f46b0cbed123927ae3c389c7072e465448e49e1a3de27f247acf391ac20c3c18990068f0f1e543c3488b874e38f2135c26b1c0d1e1e44589fd0f0e2664501879d13fe154c406891c8f0f0dd44da88f512ba1e1c4f08a028f0f23d44ae891d06ea26d444589fd0b4a1e1c3ce8a0523f227fa4f0c78d0f3a28144a089fe91eb263447a8375136a222c4fe891d0b4a00640108191074e36341a285670ad205ac17689ff13c2024c04084cf112a3aac44284fb0f4a1e5c8de8a02931b07949cb488b87aa47bc2b18a0311161cb448e8d6f0f1a449429089ff140a16c40b0874313d6454c44287a51d4e46f492089b506ee2632445c3d523de280c2b180190056222c0bb86d49b1b171c0c88100911727fc2ce899907aa0064015891d02ee45a462b48418ab2222a3d4c7a91081356e04191b08fa30e5c66f46ad830e1f420a0c14101c91a9635686a498f34364894422380a60cc41114035863600d262bd15302d2315a196c62f065931d6153832706d23632638c59d267a4802633cf031de20a4c77d4c4d910a1e9491a4c3d9cca14a420a4beb82d23caa5c2d29d1ec92dee891915295ff05a48c24af3a1ce44640484a7d821e2f8a3a6c24720651c86390874c912f4b349c7861926011a2e3a4868a911b45940db8e510eae0b1c9ab839290fb21f444b8c7090fb2bfc5bd8b8510fa2234626859f23f21e3463c488d90fa2dec5c28aff22a622143d28375187a05a48dc487d95fe2dec5c29195030e454c441907f00d2466c7528af318f2313436286e510fa319c446856b14f92dee5bd8c4d075a41e40c88aff0b3e156c8698c3d02d22fac0f2834918ea47f48d44c75a3f629f25f5d0d307252dee1ab838f0f3631d257cc30506892bce1cb839b189a394463c47738ee6172a558c0c10b9641b40df48b98efa42ca45ac0551bf922762e7852b1d49225e3cc8c7491271cb4857488d911a077c5c28893187a225c63c878d1ca201a436c8e3f21ae3e8244bc1df170a0e6c1ba80689127061c449488d9b7e2232449d23115fd22365c285c9111a31e41cd9220911b1e340f6487d86a60d3c4038e3f1879215e8218fb28d171a2c3bd48538f322bf228ad0d3071d08d628a8234904706448da480b869e05b48c847d58aba2faa387c0ef098a100c0c3870f22b11f4e936923c8fa3157404091f48ee741b49234715a0ba0dca37ac5b516f51ba62bf86908da70ccc94146cda236))) (q (q (ReplayFast.packedGroup 6 0x4df492381bf0aea05843b087090a1a42b44dc480f91f61e6c479880f117623b2407c15111e2130e2e483b383e641e20c0c3b30302130c40788f311da23ec45dc78911fe466c473480f83021e6c47d44c3898606041ec85051aee23f42ad8e65110a195486988ef1b02268c52243b3901e060400c80210126130c1d98787098e172483c81f31046168c45d8004901f266c1d9c1810b921e1c3ae89a30766203c4b7855b098e17243ae85cd110641fc0c39183034a24d21d9c55b098e1734441907f003200ac0bc85c903d6008404983b3030e460c98a81a512310ece4ac890312c602041d944c3830205443c388f1098613ec4d8855b1336253c077818710de244a4cdc5691b1913ee2e481510f0e104c27d841311e2131c00c802101024dfa261c18102a2203c4d884c31225232626383d50d1a2322407c4e5101d130e47885c9003200ac01084130f36268c04981f3010205e44dc83b382d639fa0c0c1510f0e006401583b30302266c22884ed1362244c4d184c3228e05e44dc888502d61e9479891b903ca253a4cdc3b302a226f2464d203137e47bc4dc4181876605444de83d50e3606041c7467b872a45b21d9c67b0b9236fc4d183b303da266c8a988850f4a1e6c464499b9b7e17241d981ed0f3624d21d9c9a30b9219ec3ae83b3097613b48a488850f4a24d4464c1a5130a28421d9c3b3134619ec3c388c9126a454c44288870f4a450c4ce8a109193006401589a302f217243ae83d5004e00840c0899b1aea24f4490893922923cc47e588850a1a23224cdc1a522a6221444387a52286267450a8a132336266c1ba89c8933b154c0d28187038205ac437819b017203ac03a81468cf736fc3c380190056240c33d89a312c605e40b5896f08a213b44ac84c31e6124962618dcc8cf736fc2e481ed1b7e240c33d89a30ab6258c4068375128d0ece6df878912de1e243c185c90eba1d5c1d98e511346271c4f2892522a641b44ce49e59346271c82a88850f4a17243ae899d1269271e49c920f1425268e1ea80190056158c2d89125138e1f2a4cec1a507aa17f42f891b9038a058405c87cb133a0bec1bd91110d760b04984858106e526760b5899b9146266a3e5c5b10f95265e3a192dc931f1e9444292588fe74684442412d80fe04b2325c59f034a131c07787f310d6192a4c2c59f22e526068f282cd03c11cbe0b0870911b114762d983d5003200ac397851c9217130478d4905a4222fb246cc5ab237a1fac46991028e5f449439781768f8302048d844a58d8a12944f9471b89da036c9a544a581d60e161dd934282a305441c284a50f1227522d1c08100fe25f2252c78d070b1e1c4c085a3145e1c6c263855b0ba2220c6278385094a19ec3ca8113003200846c683a7032215a41a280930f82241233dc79512e50e1625287870b461c6c2638385130228bc2ce91f90cf6240c46c8381128519ee38d87870b46131c2e38981145e0e142528113003200846c683a7032204042b48345012619ec48c8081120b03a445dc79b09f519ee2ce9149110a3a9c3d2888310721d240d588d9038a46f43b180b902d61a4c6be898e894b1e1c2d1871b02a2260451784a513b216748fc867a894b1c6c0a8855b0b461e1c4c08a2f07aa47bc4e48599094a19ee4a98d8d0ad2270c33d89168f8302044f3471b93021e1c2d18a2f0eba1f0438d488b8e5a146a3e0c1511302168c1c28d8d125a274408980190056009c01085630ad2282c0bc809313ca05ac0408e7f0702488406f80bf1ce11c6e4c0815113a235844b543858f0e05444c085a3145e0e1400c802b0eba05dc38d84c700560d5c3008309229247e44428ea70f82265c44589468f830f54638910313d6359a38dc99d125a06ac45187e10fca41fc43990d11b0225ac7038a0a870b05444c0838513a21e5450f43858f0e26042d18a2f098e0e144d1875d0f8224e21c2c7870b46131c4c081510eba0e144cb87c1122d0e1626383d523de359c8a488850f4a00ac1ab86010612044c38d890b035607041c289848e37131c2ad84a50f821c6c45d8903120a060c1d48344920b1c248a48887228627bc3ea8905214e24626b3c0190056009c01089210f82266a517ca23098e24f40d5859f1b91168e4c087870b461d746b388ff144624f40d58a2f1b93451c3e08885134e1e940e183d502c205ac6e48a14945f130c4f48451145d359e3c68d669aeb130c48c84511269278e508845113c523d647a8f3906220c5479d4d678b4605444ee8151130227443c389170eba19ec4e1856922a622143d28ea71ace1e0c4ec4d6787aa46f48e8816102d61c2429089c88cf70f542618d75228e1f048f78563110a265c4ec87a50e5a19ea2d1c98102a21e1c6b385a312a6171c4e881911b1a04042b489c30986245c6bad1a51391168e0a88d671302168c4e84d679ace1e6c47d898d12dd19ee91d85208b470e740d8855b220243fc83f888320aa174433d85a29acf26043ae8d618f3647e450c4a0386323ec24b8c3d5003200ac013802112c647bc4b8475d8eba24b42d585a5112d28061ea89e323de279a3aec59d0eb926064c081510f3a159c6c6895293ff079c862498182a21e1c4c087930f3a27642dd81b1089628043f78c5d13fd28063a385a113c227224c0c1510f2626024ffc78b13b926064c0879d138926060e485c106ae) (ReplayFast.packedGroup 6 0x319c3f68fe7052a3f7a3f6c29f0532405a288c51126bd1f6e7bd8f7507823de23e2c39b225d057e01d815e8f2f1694997441f824e107a207c4cd081d1e1e1cb886c8ebb15748d7420d80860832061c55301851d362d593068dc3010c37046b98aae4e3a34fc61526a511e630b869e8817142420541f9853a07e2155c2971069095e1558478806b095c01a46838d0631d20a9c67f02a51a3e2ab92cc8d070c9c995460f8b3e34e22fccd6900f902ce15780b2816b02d434745a38b623d6a2d0c8c100f9166e3cd8e7684834dac120458f8b7638521f8c5b107e1102e2a3840a83f319dc0fc4519866243520bec159065205f20e7c397039d143e06085a70f4a3a9c92381bf0aea05843e244f3834a42e2274c2d1047a0342261c23f069112960228e8c89431d6444442558da64e7a106c61d24a60832127c61720a10576195836b02ba415a126c2a105463b4a124c5b125ad09161248245049a092c1278fe88493092412a825104b24042124cfd71fa6097c7ec4245848a09243a6446f897e2aca228d0451eda0c3c82544439d6a3a2c1878eae87bf3b3476883111d950f3e1898a02878f040c16c422784be19320efc59f0a310746372858e8397036c35984ed0e361bec94c814883031f848a540f18b3e315a070c0190042024c01380e1138a245c4798ea11385030e0b584f280fb030c078807d0f3225ba078c0f100fa06043cc89d483031e7403e40f181e227f403e40f180fa03c43cc8793144d03c603e839b0f32278449a93371421038e0d281d080fb01f407180f11445058e0b4868281e31e2450c40e380fa03c407189d082a31e948a540f180fa030c4b5892d0eba0e6c1ea8a190f22287c22d93370e12230c50581612159030e03e80c312ba05444dd80f101e70efc1d9409181220f22078c95d00fa274403e80e38f362862061c15101c6030c3cc81df1379038e0f380c380fa05446df89ba815b159c4ff4091a45a212203ec181012201f405680c31b7e05443c389c101c6266c4d840e38ab612fc2cd85cd1106219c25292b081871e1c0c0809100fa02b40a880c301c6166c4de845113624a5c44283bf089617242dd8d8d076e162c3c88563034635942d089b881c705444d7879b1379030e0488dbf00f902b60a88dbf136501f60c0807d13ee01f4056878712de05444de8783144e12fc2cd9149110a1e94441886720fe3944362924b08fe14dc06181cb126a428c451899106f62682061d16d126902b63c3896f02a217f42fc86e7137a12fc2cd91491106221483f87a5030e24d40d281cd01d636f4851899080fb02440c081510f0e1144061807d12b6253c4ac87890ab225d46e88883110a219c75389f301d636f44a1879112e61d0c727407d8f0e05440c0809108a220dc06180e30f3601f4221409780ea39a203ec78908a2156c0c3809700fa03c42e88883015a074a078c9fb13d23744201888320fe219c5f080ad81d6395a03ec18700fa27ec4f489830b36020c1a980ac80fb061c2ad83cf0d921b1c1cd83fb0ba223143d992f91106221444388dd03a64504430885f1b3e03ac07980f10942127c2b781ad0e6a089c4bf897d11c611bc0b1807d10fe0f7c210422786a6067c1e3808305b636f44c54097830e156c00c85f10042270c4e284030b363744441888720fe219c42f8be101d6395c6de897b012e089c04187ed015a097c12c8e9c888711444d989b1135e15646e88883110e437442f91430f12270436486c70736156447283cf030e367c39a816300ea020c97e8978887b069445140e388a21e24071879b0886277c4f489c30b3610f48a44443a562183c22189c481c7114407140c388a220dc3c386c50186038e4ad92b112b1030e22880c313be1b1441b860f01c6110e94a843d8efa220a061c451106e1e1c3cd86c525621144061850b087a28044e1937b0db227a221ed2b11231030e3628451018610f443388831ba2480c2ac89e2887b1b142288c4113c61b6445c89e88187270c4e48c410a1e480a048c18102a21e1c0138021101e0244088843d0986030c3c486c50f0e131c2b5895b12e625d43a185a28187030c4b989f90b3613a449c40c38186183c2ce84c720e6221443084428c1f1e244fd44438886183c3c489c08c1f1e246de89928187167430784c7018637bc83983950736221443086b90f2e0b5c140879b135d1e5e221879b00d11ae62638def0736038e3cd89c4818717f42f8895b129e36f407189430d821a5c0618ec28c1f131c077895b129e25cc3c4859b12ea1d0c2d186c51b7a250c2218863119e393a2d1c59b0896236c55b8777110614a42e644c38f2210f621e85c909f2008401381110f0e203c2e4896f13ee07bc485443d8b9213e4010802702221e1c40781510bfa17e43ca89bd0f1a1b9c21e80ef12dd10f62f885fd0d72131c7908dbd1ae102460c0843d0122130c2d18379144d168e04887970b45130e0c084c3012111be3ed860f0c1611ba27dc60f0fb502460a8843d137e1e442e4815107aa00641eb802109f2024221ec5c902a20f5400c83d7004222ec27c88c9012313ec4d88569087e10f43368090919341e41e685c903e522ee3af878702a2203c45d85a38f0e203c26385c9003218042f880211b1a434c2b185690e6613dc04992f70b46001245dc59d1366232444287a510c23a9c48983d50182)) (q (ReplayFast.packedGroup 6 0x378a44ac04702ed1cce0e38732906b0a8c8024803863e3d441498f448ff3181c15e86908f771894243474b8c5e47da3a2c26710411d064fa90168e6705742ca46fd95b2208c57546e1832226041a446c39efe3efc1868fb481130bec04446758b62158c8924115830e454c437906f110e045490445d98ace1762329c61315ed059e1cd84150e6a1cdc29787430b7a16ac0d2845b11aa059c9ba87ef1d4e1eb43a686750c260a8c2328af682cf06940b3411d823a163a31cc59f217242ec09581a30c7119363a28a750ec518e607591d68c5b1d5c1b9429991b63fac80c82991e0902360df81c3033200c40d481a700fe01e4046462b878a2114425861ba1ba448c61e46118c22186c818830d1fd9186e18d83111fc9184681b8fe7062a40b22edc191076e2fba2e6c5ab0df9047e2ae885f228647ac211411d823a047c0938e7a823b3a4408e8f188b1f3e9c74b81211dc116266d9846b1b6115ee69083dd1a89157e00d8ee51f320a647c145478ac6153a21fc569087d151631582b5090d14f685f82e68a0f167c94281be8a0b49940bd44fd82d6489227bcb7b11a1119e1e68fba888b157c932443b8d260aea214c01123bd102e0b483512449082619b820887fb154c40243f7802644121f2c20d24990cce96e85cc865f1e343a58757071905b60b68b2a85bb188c310912484d306ac2d4858f0fc2458a12fc59f24fd091e8518c9c846b167c44a422d877e0e32113d1bd24562aea10bc1ab243a4742106c5ab0e8215fc3d28ea7038642843b0420994ee18bc8014205907221120fac1910206078a0e3c50905b905fe89e834882cf0e6c53c841482871d241cc83c31d7e2a3442541418a8e0d1208dc771115d03b630a867308da1a7205bc5030a8a14f495c83f700961112053c6350c1a089a04ac25f05c9002628180091bb6025405385df04d64a6415982b506660cc41938e191af638847138e131b4a071c70840a78012376c20585070a0618bc199876b0e6502567098d630012376c2bd85030a12014c198817e811f0c9c1a340678c5e1cfa031c80110b22142004c0091c25002e1d88372801336ec7068251042e029c6fd85030012023c033861b008a04f46d2803f00160a4415080e51c421184242833b1c3a386430e820f100221641f18413083202541348e1e8017186c6d2803f027a029c6fd804500ce094410b85030412200c440800b00c6387c1349299100e025470c82b90876083471084671c39018e12886528017186c6d2803f042e09441048803110222a40538dfb03fe019c022813d00c6104c04a82691c3e18440768e190832387400584f71c42118405b408f811e002204ec05d02360212047c08f11ce3692047c1971ac5002e15c8485028100267068251011e085c0538dfb0a0635ec01d829f04121fe440090e90f7602740a18d6302420024209800b1c324d5402a857a801700ec10b8209100242743ff88270ff243a4047861d032e369419a83291c4e384437f871707ba032400593488013048404281970012369419a83291c4e4d2470841438c7e38346bd829f03fe081428385050a0609a494c88071c320aec30f86a50cde104c21d820d08d23872076c04b0a0626241fe84610c52388405bc5db0c99027670f8e0d011e14f404e8d63032e369419a873e813b35ec0538dfb03fe16342c485050a06142403380ed013a3864025802d016e04dc8f08a450866049470e409d8c2235ec01d821704a20a7c10488031102029c6fd85030dc2106470e8143148a045c04e40ed8c363694308803b042e094414f820910062204400909d014e37ec0b587a7013b365416690851c49023e10b80a71bf614f41978da50c5a358c706825109fa1cfc1978da5007e36ec7068251042e08140538dfb0c5a358c27e8e1f268e200442c87f90c22059c03381ff03ea162428285030a1208b471082a1048e0114031813d005a023c6ca8235013a104c06a80ed1bba0f9470c40ed82d605945878a3908522c2407689090d85091e11682bb048d13f6281826917e605ac57144f78b1215142eb84f71c1213f20b3c32f1b4a00fc7068251042e387c9a387f9014e37ec3168d6300ce07fc10281f50b121414281850912ee2fcc205822d1c420a844038bf705760344022806314ca00b404a8d9515c60274214816717e203b4361462d865e15ee0cb8da4881714f439f432f8a0605ea123c22d1c4235ec2c4857b0ed641d43168e19092e11b461b421786160c6418d830d1b4a389c70887391c3e09642058d7b0a12085c1978e19048e358a205c04d1b9d091e1168e210e72387c20e82a5106908b63b888c0814f08b447780a706160c3420583631c21029e05387f921e623bc12390ab03ee18e40308e25059e3652197c5030a12011c197817e8c37140c284910e87f31624281857b186a0fe2053c61b014d23be11685470691186e30d86111c4e1ce470f40a7a68a00bc01f88ef1b49018e02285050a12029c03148ef8a0614240bc48e78a061424906453f8a7a14fa335c41b08d229a43358aa491cb0a4414b84871d8d20968a88825052a4092471d1512069236e46d829f05460a547f048db919e3bcc1498efc919f0a5c1508eea91930c6c9b148c18c4e41d245dc4cf1a3122e61b188f49113074c441486d99d6132c54f4837a5ce13f241ac46d0419203e8ee85d08fdb) (q (ReplayFast.packedGroup 6 0x77e11e878125d60b045f341258356167c1cb88bf078a22740e28125022e077a44ec7e10f4a41fc442889c8ff3467468543f581ba35f213ac08d0b9201744e0825f04ea0fd41dc87f90b160ee42c987810dc61b7c0e8807d0366064494d83570f06328c8838349235608f4160907717ce0e3a3fcc08d138209d48a9888320fe341c04d8bce8bc735f419c43f584ea02344e0915313ca2f3c0c883b71a0e0d7c6a642758f1202344e0827500b90d7e3a48399229d09d68a988850f4a220c41c81ab0b3e17244f383b714fa0644411858b00fa4a6c2c085910b2606cc0da89eb0f221bec1a48345038a08f411f82ed05fe02e4016835f0bc6125c13a83f50ff127ae12f855b0d56322c5f983532735279e4f28bd3175e25844af879107321cd45e849e5a2a6220c83f919d0136342a4e0c08d136f1e6c3c689b6937304847d049b7936e167c8a988850f4a29143d489b9070231aa4dcc25f194526de4c68bcf233a35323d4c1ab21711bee3a487471a9d1aae12f8ca68d471b24329445781a6115c0dd80fb25f5178e35186aa80cf189403344b98cce1bea21ec4b900f902360468b1b022a17248be8b1b022a2cac21e8b4f15ae178c5a887118f122d322f1c923123e0e6c39a443d822a17243c1837d161645f45a88b2b0ab62b5c0c3839b118a4a4c59541158f362d32046c08d1372270465d89b70ab6172402e811519a63994447884d087a06441db858b10460d240d981b5180208f4016835307920b6c1708cd1188e291427687110d66472a21ec9c1011a32ec5cf919b19aa1e2466841158f223342046c9c10b9245f44e089e50b3e172402e81ed011a0bec08a843d22a622143d2879f0eae39441d791111be24dac32186df0dca0b0403e862d220e16040d1859106021cfc0e290770c3e188c8f3443d8f12454c6858bd3111e46544268395222208dc1bd8c27033a31b208ac5c90eea1e7c8a9888f109a2214753811523362f448db870925ee0dec5b68b7f033b0d4c70d4115a2a6221475387a50ab6167c2e48d09175e1d0c0c381a510de03ac1bd8be300d233f4279859b0ec607145228ce7054613b49b8408d8b9227040f689e50ab605ec0468115075e1e248a988850f4a10f46519153110e450c44287a50ab6167c0b4834f1e5a06fc0ce91a92322070c1d08031030a06244b0895f03521ea221ecd09191610f45d741159a162f4c6538d4f069e0f9a046c55b0b3e454c4428887111e1e947539143109a04548cd8bd112c2257c5c6874d02d20d3c45183c9037e46a40d480310546048404685e293cb17248be837d0b9207b43c1817b13ca342c0b18ca693cb04548cd89e382c62e3208ad153110e450c2ad8c8b175e05a40c3886f20de04540cd80eb0172357c52249c19382277e3cd8cd0938327041e6907893830dd443f879b194521fe3cd8943179d1c46081921f0d8f034c834468d8a86318a2a6c54d224d129e05f81be80bb1a3467984a71a6a017469987911a611a363cd8d30894f1e24698412ba0c2059a02ec05d13c6332202ec05d025634ba02ec9c117860e6c59e935b20ce277a019c18707361d0c968870d0e220d3c422884710923afc3d1907f0efa3a9c8a185290e6e06b40d792ef260e45348c8867300ba00cc43f412b82562f0c9bd8b3c825716741db819113c633246df92a1224e291469580eb098e1a344418885094e3a9c36386c925c64c1c4f2812b167927964f689f118c2194c1bd870d192d278e1cc89f113da1cd469787991a6127064e08b3c93bf0d4c9038c968e6b1d0c2ce855b1d7239948708883110a223c39a873721ba3a9c426877b260e0f0c309867314b927064e093a3148927063a189c119920e644118c1d05c20d4c03f83c51d7e212429c8529235927061db89c10d8a277c17082df183a36e463049c19382277e41190d3183a325c1a989c780fe2bfa4e0c9c1148a0b844118c1c938327049d18d2e93832cf43a19153110643743bd83991b7e33221a0c341227907de05a8594800f001c0fb416d82d205b2022c14d008a052a4dfd3330b9d26f608284e1076e1b6c25b49bb9ea240dc18b902c80171d4400549b38ab646a24d8c34d0285267603e85c32409266e7ce8f8705263eba4c9c99313220a844644993861a0c4480649919dde3f941518ff8931749f493d49098fda18441868311121104fe01b813e92070f64481498993060b4a258c3d707b212c403e486987ae0f6403e84e110d1240e1eb890300f9260e36d807d057919c60d281870ce207024bfc31d1f0d0c1e301802d060e1c1a481c4e109651d06481874092fb40b47f782a120811d063a08fe692f7013402788f492f305ac7be8f2705263c924bbc01b12f225dc7d5497980363e624bbc2931f0509364bb824d1f060a7c77249779eea4acc76b48db820a370214cc8db053125ce151901492bb25747a29027062e40724aec95d1e9a0c3c810495d863a0c447a1494fa0363bfc151902a91c7238c14a829d1ead238e76482971d9d209641288e2928705a49c3490b8fa6449214dc39d0a450a6614c829b054a3f6a14dceed05363bda481ca371205242677a82951fc5240e7ef8297200923ee150929d1bae2e12478c2a11e160c34787431391e223ec7a88313205923ee18c830d1e9d23c67f3929f1e6d23be011801501bd0bbe62787e0815702ac17748c18622) (ReplayFast.packedGroup 6 0x5ac07f80bd17ed02462d2816b2682434c048407b94c2434c54240778b4a2b145168a2902d6155c2028cb10e2636041a7880510ee21cc26f857510621fac03b88cd00fe01ec19281bf10021d9405f824e880b155c0b585a521a60bec5ee81a5266e070c1ca87e509de450c35b41a78b4a069a06ec0d501ba105c5f741a78af2101434740bd86a601fc8c240778f6e1fac0e181bf0352069c05e87b1031201dc0cd45e397da0e643a493768a270ca475941fb97ba483c6a941db8cb6178c0ed81fb0a2606ac5f683990e92486c2bc87e10fca1e941e9883921ba21cc423835d06b60d84456c67d0dfe155c2d287790786150639b85408a2705ac32d85e303b607ec2d293a326822e920fdc7430b7a169427f816b0aae144c38588ad03562fb41cc921b20e21f843d287eb044e0f4c41c90dd108e234c0fd835d082a0f143a6864d052e1cdc2318652915b16940b5934127462e8a0edc5e30cb601640ed8ce1272a4e8c5ef41db8bc6159c32d80590b4a13fc66f8dd903564e545f6855717ba1f843f5907103b6079c4698d43218a1d8c2dd8de91a7d22361db835e90eb0efc41fc9851057068c2c5c3b70b151ff667089051aa91f2666f89051aa51ee666d8d25232630b2370c5a50e2635b490a465b8dc2178c5be80590cb61ee43dfc39b0a451ee63df85e28cb716945ef816b0aae136c65981a51c7e30cc32d81c289b706942ab84da8aab1ff42aa46e18bc61b843dc87bf96fa155c04889888a2721d42894091875638fc1bd90c316e22e0c0c1835305b602423dcc39b266d1b862f18b7d00b216945ee816b0aae06940e1880d0fca32c48a18e3f0d6f46441a98c308d530eac1df82370da213bc9b5818d07260da46ea80fb24ba496c93b465b8fca0d4c9604635875613bc18286d1031a4dac86682371c7e16bc27584570d8e356492d827104da161410a91bf08aa12422f1c0590b1916de1a98b728b1b0efc3cf4589836e0ec40ee457b865e398a102c205078903663d2883b01b1142635b86a889b7202c88d914a88ff0d141768226876b0eec45f43a18776136a132c3b5036e0dca02cc78900b1014631a8050843f155c2bc868f035619545d08ba5110a39920bcc203002e00a40fe8179067104de372807d221503fe1708c2f101a2fda07ac6930bc50366753882a816f171436f82cd2216441c0f1873f0b1a198c89e409f82de22b202cc78b00b2027c05b80d922a6483c4428265174503665ea939519ad02de04f878302d6155c2d28e510dca02dc8a9920f110a2f6c53087a5101a06fc5c880bf06f62e0a05bcbd51a822af40d281870bce460a04fc3bf010b07cc1de86e080b31e2c04283bb0f0601646df809f01b2454c05b888504ca337206cc55703224a6c2d28d5119ae28643a38bed20e21fac1ed88d306921d8c349810303ea08f422385810b22036424b40b78b4a454c44286550d720f6c75387a502d60eec0c89189130a06fc3b181a301721a4c6c181e30276124a058cc03198e0d4c6ad409f9a6e2414665405982d6155c1dd878303220efc2d2850b08c216dc02c80b122a622143d2865517da1ae466e809f08d206fa058c16b0aae1e0c94d85a50a16354466b8a19101a23648388ca90e1215ec2b483450e7e0bfc331865b20ed016623083bb0f06064494d85c521a606dc3ab91270fc644c4446817b133a04cc07f813701f204ec05885091ae6162401687550cfe4da405b821f00b102163c180850f160efc0f680f502d6155c08987750b4a142c23f817b0f72454c44287a50caa2fb435c87c9071a1efc1d7883f07423cb24c4cbdb101a2e423e4c1c3037e0e4c0d4803d052203223dccbd7101a2e3a23fc0f502d616945ea9153110a1e945f681c31746068c1f0c3af1ca20bec88882c10c5903d6907878b272a061c0d2816b077e16940f683e119ae0ebc0e191110fca08dc8a180f518510f86285817b0a46061c0d2816b0b4a070c3f2914322f20f047934085810a0f84042816b0aae06942d2850b1d0e070c38487e50f16450c43991910d720d4c2bd90a718510f863c58bd4810b044c04289e481eb0d4c8bc409fa31206fc236880e810b142c2308553137e221c8a188850caa1e94441886713ce262498985a50d720f740b584bf0aa6492c23f938b0a6e169435c816b22f20f840cd8353010a1ee43e4809f01e9279e72886e513122f224f2c50b08c2154c4df88850f4a2fb45d189898a1611842a989bf110a1e94964482b957620ac8de4661869e37d232cc46124e50a1611b847309de196433082ff0c0e0a144c444d986f62dfa1f6c10f24c61362039c19103ea040c03983ed088d277e4248539235926de1bd8c6c917f0dec446445988b21a42145c75b0516181a177c2ef246921fe075907f1f9902363ce808c83cb06940d58b9e811b1e6c0468b4c822b0d44914408d8f2a023408a887f00ba079445f494382d22ac20f2d07903ca29148b280eb099a03042e5888f0f9e04a403f879b03221b44612487f822a22fc43f8bd106ea250c652487f917e454c44289b7011a0174491811510fe0ddc61c49b786ea0452491cea70f4a4e2208ac11513be26dc45f491f8356428a046c79d08c2023445fc79b1a890cce2ce8747066502360468275169a1e2448f89230f362cac5a888bf13830e6439a48bf8f222d3a102c20506b50b7e05f82df187d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf62c680b78f061e241df82fd016e0eec197878103224a6c2e381010ac6040c2c5910d0d6a160493245bb908e0f0a05bc56302060ef40e8807d03224a6c1c283a1068a1b8c17f80b68b6b12cc03e4579a37e437a27dc2db12464a8a21dc3ef0a410bf6039801d1b7e0bf46a28ca304be334217ec01d07a236fc8a988850f4a156c0c883bb068a0bf417f83a12536183c1df81030b16074411f823d070a068c0da807d005a0b0409b81c5016e088405c85691a3a0e3c21d8cd10666352a1e8c01d1a8901ce056801d07a211843c4807307d5086610c872f0a3501ce08192df1206158c28185c7076e064494d807302fd0fce3338eba85a307fc10082d087a300741e884fb0ebe11843c183eb11c22b848f783f302c215542cf9153110a1e9488f8cde8aab0efc510858b264215060c8810c89f716d423083bf0f060fac3928ae10ac60df493281550b1112a625481691906440c65944a98f4a447c2e68ce08947139c98c43d187a2163210bccdb1aaa085c65643d182060ef435a930300fa0efc1e88461003a09d46a243d18ac6168c2d8858b03220e1494d859325d60f4488691ab02ee44aa227d0d90d750fae13a8d4887a30fcc8868674822f16942aa40b187b602c2071c39b26ea235408b812b01c50b7e3a1891c844f01f492e421f8b763152058c449091d01de1518f3280b30d941b48344803b01dc3c8801d0f7e00741e880770162016490782de803b01dc05883d1044e1e642ab816b0b4a087c00e870920aa471c44287a517da2e645b1808306a646a2113c55702d6016403b80b107a2113c2d282430cd21e6410f8709238e1cfc2a1823305da089c82a8883110a221c43387a50caa3a9c42f8bed18d225344a48ba517320f6c385930709ba070c0df8693173615cc05c84931156135452a8b9d0102128c33983ea844f2f5c1138ba0889f2e9c5ef8bed0aae1e944428e6505bf1e6416f43d180ee1e4403b80b100b2113c25484fb0f7e4154443914302d6030c38491c707a216dc5df8b73010606621e8c5a520aa221432a86b907a2030c0b58ea70f4a220c86e8553013e1d0c983870b037e1a4c23680b90a820e54890862b21c21dec1a982a30e6e19cc49f86528a83030c38491c70b4a415444286550d720f6c0b5888722860efc2e481ed0af20d4c5b488ab0a8115e60b5850b244e3cac0c190c302f515065b08a4f16ce430c0c187d489f7016403b80b1089e12a43cc801d07364cdc31b8353185500761df81ed0a162f5c5b7816b034e0d4c7958709003a471c5dd928909b7020c74944a98f3212a49078bdf16ea027c1a98b95244e43940c18395218512a62d28c2d17b20d4c0d2816b0aae2662227c0770a1619a497b83ab23660cb4277441793060f6490b807c87d7210436484fb1cd10d86262840320ca12a4721844f0d450d7e2868e68816301dc3cc80770f2202c212dc6670ad2096a0edc0b9115502c60589055110a1e9443a40b180b201dc345835f0162336450e8a1b03b502c62d2816b034e1c248e38191077e162c1db882303460d1417680b1044f0e64113435f8ffa0efc2ab835f1cca22143d2883e86bf336c0d585790e12471c41187b883f70efc2c54151869e0f2203bc0770f260d7c089807700b216941df81f306c2105c0fd868f02a2196c092874907324ddc1f544178a1605ec1df84170d160edc2c581a309b60e640b58f2c882f0efc6a987c9196216241a78183244d0d8603b875f00b2169420b81fb06fa196c2f18360882f0df42a087c887d716945d183eb172105461df8bd519ae383c65481a502a214ca1afc05900ee105c3af867d0d1e19e42d283bf076e06442c58823034611fc26d839906be4154654816b0aae0d4c8b5853925691a3e285817b077e1a2c0f685a502d64d045ea8b9106fe1db482a834f17063ccc442888f0f4a213497481be8d170efc8be467d80b201dc20b875f06fa150433cc65b1b0a0d8232dccd7241e2e8a2a0c3bf076e06442c5834503460bb426d874907320d6c41e87e917d9136e9098cd688ff30146c28c28882f2b146a987c9241e36fc5ee420583561d241cc8204880b447c5d343eb82de447a086c3b7068a0d2417e823d02190f4e1a98fa086c3155c0b580590b4a0b7c9a08ba112d225940d58bed24360e643a485790fc21f943d2883921ba21cc423835b06ba1de41e186ff0cfa150216fcbd9272a336a0edc1ab17da486c1cc87490af21f843f287a510724374439884706ba22b41ad40ff87364e4203bc1db01fe2b0c03b805919ba355c1cc939517da2f6c3d2884710460f141708c2e81ff016403b8dd903b6169427f80ff03560fac2de8399080a0b7c20b82e10d160f1461f8d97108a211c060870b1072437443d8ea706c210541e986790e9a1cdc329441780b2076c03b80ff07d60e642d2840503560b7c20b939507321b845c88b8316e205ac2ab8bed1c461f843f2807521ba450c9b9819a882f06441db816b08fd10161cc816b272a089c55a8a6087d72b140b5939517ba208c05e8c3081ff169466f8a8f02d64d045d18823180a02f617080bc80f701ec9ac913c8123142403dc493092a0fac8dd407783b6016403b8d5700f632bc26d8bdb03221b44657834f0aae2b0c61780ff138d01ee0b585a521a64d045ed407780ee1d0c2d2816b0aae4d0448e807b012226240c886d10aae) (ReplayFast.packedGroup 6 0x10c427a44538172053a211c30117b6454c44287a50ac61cb439f859f07724dac5d1896f0356447c1f28161235614843119076881301140bc83bf0f3e0c042048c290e32335a204c3b926d61cb42b180b509de0f54194852086031cb42b1873f05f60ebc728834326d60c0416082dd0b0218b2180c30107db04dc7284179801a2f5205ac3b90e7e4a3432e84ef0ea60bfc83b4045801a007402280b502f20f461df81ed0f1205fc104d19b02c6329a0bfc17b13c505e66508a071412351c5e680f302cf16ac0d2935b08b6059c18e8be8816b0074022800d016a2f3c6518163830e4e8205ac01d001a011465083bf03da05ec0b14045801a00740228179016a05fc5e8820519a505fe0bf937b0f123354102c397232905fe4af8961173e27043c48bd282f302d45e68d47199e0e5c5038a0924921fdc46f816701e71e246a440b58f1202d40798bd12336353a079c27501e64dec8a98885124626da079c27522a6221449184d8816b2f346a38a09140e35240d2816707364ce2022c01d001a01141e88bcf22a6220c83f809b19a101161df879f003a00346a2827508c20bec1df8e51075e21e40f6911126d6064c32187570dbe1b9416082cd00fa0dcc8838277060202d427a8044816b15a40bc873f0cc6442a006c0f30f260032039c50315e5003607980b5003a01cc4f0800d077e0e34084c191076e4a6c396854102ea42ba05ac0f30f3200740398a4501e6003405a819110460edc1a282ed19a2081461240b5803a03cc3c58d4c801b1e641f690d303220eb494d916513c216b428181b70ace171c1df92a11046042420480b702fe47a48e2875b0b2a0e4c05a845f001a0dcc2fd83030412176c93082ba82ff140c2b3817e88134a840c883ad2536278428181b70ace171c0fd817e87db1e6452283ed0bae41e21f6d0d302f6328c0b4834f27063d8a1f5c4d308a60ec4087854d096500362d691e90762278428181b70f16159c2e390af088a499c0aa837307da19043ad863d08120034323435b875a10340bf41fb8ace138c1f4851b0e3a1ce498b86aa81e701cc00e81fb01e60fac1df842306b6167c52282750b9618dc2cf82750182172c44287a5245e223c42684cd032218e41c38c4686b70d6c1df81f30a5a158c2d9872524ca0edc92a452d999e32840bd839902d20edc796435b8ebe225c296835a884b1e4466b43eb81e607ec039801d0b1a0fac2b183bf03e606441db925521ea10922c6c3eb0eea0efc39685630a06171c0c883b71ad60d2489e91c70f3d10862b1872d22cd0fae1df8a4506b609d44158772840b0b8410241fb80e60074079842103f60faa211cae123de01541ea852d0b990fae522878307d6352466a81ab0ee5108603980f30dc21adc21184db0b1a108411646a38b3e320c283c55b22a64e0c0b4834f111e141c8d4884d26c110860c885c702021a8c2cf84211b164e040ba810c89b70efc0f98a9304be2a2433e872d14de1e7c8e383531552026426d442381e61b8435b8d550b5601cc5608563077e07cc21183d3877e19f461682e107a51b860798073003a291435b83eb1a92353c66a80c1099a313483946b7877e01cc04240f380e603ca355c5030b4616c43ad87308d4703042d485630b962ac444281610f4a218475392470ae615d482983db0a421c24396876102d232ca1f9c4e507e5190683d86410a9d10368b0840d0eb501ce9d180728d1f1cb49b2411f8732167c3a49377223d01ce00e80731b7e047a345c58b05b316040d1915c823f047c16c81fb8d162b848f78055264207ea345c5630a3a14b68f78ae10e4a16cc2b185030b8e0644390873f0c7a1e446c586230856181c337908d08aa0ca48ec8347036a4afa16cc11f05b214b225bc34f06a62fd216cc11f0ac6140c3ba83bf0e5a1cfc3cf91c70dde1be40c885c702060edc16c84b7227919f639686798ac61bb232dd2570b7518de447884d110a1e9431b83c3069e0d4c4118bf28c6f0efc1cc8c7d0aab162c0b4917e823f15548a9888f109a221475387a5110e09d42cf8dbf0322047c1e18353111a208c600411f83220efc1ca8399069208dc2c58c0119a2068c1a981c50f22334c983859b08d611b46628083023d178e1a785bb9d7e0f0c29c8529230d15566df835b999e06ac1cc874903220edc411834518460bb41a9835b05fb20ec2dd42638e5a423416e873e816f140c91190da80e74e8c039801d016e098c2aa82fd15c247bc02a87250ac6140c2e381910f221cfc31e842b0c46478c33742fd87d6454c44287a51b7e335417e891f070e31b22aac75f11c2352457091ef00aa15522e6d3210b15098e05b801d04c636fc17e852d877e14b2254d153110a3a9c254452d8322158c08183b70b161ad42c08425a4ca415c1a2442383220efc6568cdb22c6085c1a787a50e12211c1e1839503ba16040d9926485fb35243558cd484c701cc05b860f05fa00746df82630e5a158c1df873f238e197c8bd908c88431cb42b185030b8e34ec66691530ab6221444387a510be064488f854f0e7e471c0b084010c9219a468d852118420f6c041842484c70fac6a78d4919aa16e40d586fb23e6454c2ad8c6d11062214443819110721e94753885f246a447c8e8876301720584384869308d611b423291c71afa21ec68f8345067214b41ca82130842108c9488263184d)) (q (ReplayFast.packedGroup 6 0xd4c170917722a5058e1df86790e1213dc31c400f81c602f43c4816301c602f4079878914a623ac4748a630b3e0efc2ad915304be315c9d0834f02d2221444787090e1a06240c291a90f4a20b44268679114606fc1e48a4f035200c4129800f06421ebc17c40f3817a038c1e840bd81c603cc05e878902ce05e46558d5507364cbc1a7816903cb15b42dd417982f216ac0d284b7195a102c6164179877e19e4384845b144218b410b83950239059e56088f711f22a0c0b38abe817b03cc0718a5f0f122f5c5ec874312ce2e3c1df834f02d216ec1ca83991742047405e8b6e823b19e4334823715721c7439489831b6903ce0718a45179a351c650937901e5038e1df81ef01c605e40f285630e5a1cfc8e387890cd21be404c811d040a466c0c38c331a520d4c3ae4205a3362b1a08ec72d0ac606942cf937b22a6220c442907f0f4a46e40e2816101724e0429090b51f9a0ce407582fb023a136a0f2c1a5028d05e607183bf03de1e240bc872d0cfa471c04c858d03ca08145b985b7045b01fc74942058ac61cb439f86ef0df212c432b91c70952158c396859f22a622143d282d9040a44e44aa895713822e62102c72d094207fe17d8d91075607fc14541e58132293c2a08a5882f3291413a8bd117a613344328697028e2dfc1bd81e481c70efc0f78179077e1e240718d47157e3554396867d0736471c6158d23030e0d4c170864e81c71e2410280e3077e19f42d583d326824d6c9ba816106a603049c08c1e81c716ac5048a0701c63522102c3bf148a2b0433e935b06a629aa0bcc3bf179a1cb43c491c70cf202642a640b5801a011400e80b502f20efc102879e82c7058c29b4205840a06942938146840b2f3c5ed8a610b3e2e4462b89430e12108c5e24179877e1e7c6a8800d016a2f540bc81a5045a39443628ca91cb24e0c451886b0fc105e60228abc816b0034022801d02f20efc3cf80b5034a051c18083e5040a049466e4205840a2a421f2c1a5095a04943b985630e5a0c041dc936b07ca332a256c301034a4db454743e587ca168c8d581370f01051e0a38a44816b2f3c530872d0ac60ee49b5896f22a602d44478b71109a45d20bcc3bf0f3e35440bc801d008a2af46a28563034a0ee42b98397095a1e0410687ef0e0112b61dc936b0e5a158c372877f00fa46ac05a84ad1caa060c99345738602335a29bca8926f62a1a19bc71d07d9051e3b98274808b003400e8045028e171419b44e98d224c942be8e7d2255040603e85c3020112a62b18729263d114e4c186a0866f1e241df81ed066e114c254919b0952061c2ad859f034a47fc43793a1110a221c0758bfb0f4a450c1a981c5033e02e46af44a9895212de1cd92490fe2450c25b935b195605a499786610332183c2ae807507e6348a254c1a5195a35546168169069e16ac45191b10fc201d4041907f1a4a46347e64453877e19e438484532336167c0c384a92742269c3544453834a114c22d839b195613860c3935c88a7288c3548216866f1e241df81ed0c6e0cdc2cf845309c22e4c2db855b22a605a49d091a91106221429b807510ce1e9436b81c3037e176c5e544e18ac613841a9834f16c113868a988851d4e1d3434987430b3e1d84384888f109a1e9444188670ab60f2427481692742228c8d481bf0a6e15cc03a80b9029e49d427084f11772020c5b544e9a2420e542cf9153110a1e9416c8947128a2d845c382db16ee0a043208161225614842bf8a7706e60aec18180d724ba13a2320d153110a1e9444188670ab6167c8d481c3037e232c03a8573017214dc36b92751715114e2cf8b9517be2dd42ad8169069e39948d4888500ea020c3d28bc1037e13c42294337971e05a41a78b6f077e07b432087391e560cdc9984641971e0d3c1df81ed0ac6471c6e2852d0a9918de3c483bf022619e438486370c7213dc4b88d850d522e9227bc4f725c518e62cf8b9518ae2f7a31bcb8f17ae25ac0b488d90d522e82316ccad20ce35522edc573258d17160068045028e1e242b183bf00b61cb439f8679238e07b432f86f90a5a05340a780eb017217340b085c51f9a4a043f745c5877e07b48e385c50a99173639685632702314c29045c5a42206fa2c6cb750a822f022a6cbbb16de150604183531d2514b628190e7226512b61a485c50ac6140c372910d026e4bc489e4147877e051c3cf445fa336061c9d08cb2828f051c006804508be12b4293c527030e46549d08e5a89b30ee426c8e2e8a4f0cbc2b1818722a646549d08883110a0e544d0899f10ce1e943c091b90d8a443421186e502c2128464d8c9f0a42442c62083ef192913669b58136895b117c5ed84ad174612ce12f8b9088470cbc71786e500fa158c2d892c3084512b62cf83bf03da2e440b4834f2742156c8a991a90a6e220c442807510ce1e9472888a3037e15cc05c9275095a2f2222fc22d1aa216ac5ea81a5077e07b472886c51952285c50c8169069e0f9c45191b10a4e15743f08e5900ea348483f8867221a146c7e68d3701d6374c8d14423865e168c97a92c520ed102638e872907d9051e1df879f001a102402284230602051c8ca839719b9051e022800d0812158c396873f08460efc0f681a50b3e156c0c39153232a0f944378885072a46ac3c080eb0f4a4dac8dc81c502c202e4896852107aa188c94586dd028e) (ReplayFast.packedGroup 6 0x6442e3800d19d233fc89e84bd1b7e32f413486c5076e0f1a145c00d1a221e7c0068c8d1a1e1d0c48e8d0505062a7427685b10d66036c24a85910b150a0e08981f320f20e3210cc00d04321e645d94219801a0864132c799191d086610c826504da1d0c48e800d0f32341a10cc21904cb00343cc8d12843309b410c800d0f324e8c54f4219832241f43a181690f32086408984010b56003467b850f018221740df87e70fd6218c46987610e1235bc1ed84711a02101c675886d0aba442210cc19113c2140c2b385c1001a274c1328219238a146c65f871d036e1aaa132c00d13a62784132838c84df155c406426d801a1e6468a42658b4606442d685030ace17040db835a84ab0c1476041dd8ac60ea40c8834524ce415c1e69254801f0eac00741b3831606cc0ee4249a32e0bc211dc0e50b622f92118c0db2229088e1ed8198842f38fc1bd92da83af075c2a742098546233a102c1331d1907d6111825480ab0f5c02a41ef8eae0992055c2ad015504c609884a483530edc0fa41998b4a1ae20c4c0370d3d06160468b2a82ff17ac8ad4179873a14ca0bac4c50d59059e2d584f282c717042b28a9b227904ae1db8284824b1314002411d93064aec22940ff8eb60af473340f38eb21c8a071c329065642ba05bc175049102a625083ec80ab17c43008416803b0f5c1ec843c801f13bc6cd9266801b003c3cc800d001e007405b80550e121cb439280a9034a0e6c22d812481531e2c02a87250e5a1c2405b81a5077e355c5158cb10b56419c4518169069e0e5c3f287a52362337c417884701c60c9461882530791015605b878b0f2642bc6b7805502c227840d285ad0ace03cc1cd811d144a02a407f812589c232ba07fc73f05ba0222054c39b24921fdc46f87f122861fbc41d87a5030e069466e80ff015246240df8d9906ba0d4c3bd85291c5a0b2a08ec39b023903ce8578d6f00aa05844f081a50b5a140c2b385c11aae28ac2d581c311861f843f2839720fe450c66f80bd088a499c658932102aa0d3c079919107de1574693411f894242bc6b780550ace1704092873e81e712841d5906b01e504762d588c281c70eac38e872d13c216b42b385c1046e433408e86d5023e049407187d304dd049632e80b523c5047e11b85ad0ace446402b826c823b1b440c682370e5a16b42b3817722324b5205ec4a10a061cfc16e811d023e19bc3ad86070856064c05e853a823f18f431f81830cf6444208ed1e30cba0bec25080b5032608ec1a340b7816e1e4c5ed40b78b561e2c5ee80b70e121cb43228b9111a22334469834f02d208c4417884d0cb60664191832507920e54176825309de2dc205bc78b17ba1d7c4b7896d0b5a159c2e090af1ade058402a811d172211149339321069e0554119865b16e229dc1ca839906962e8c11f84a10d562f1405b84fb17060a041b9875b07de2ef404181990fb239743d292ca823b42bc6b7805502c216ac4b7896d0b5a159c3c5873f17ba0b743a18089174606ac99a9243073246f441c90dd108e1f6420a865b0fd60d741e285390a520d4c469819b16e21d8c03a8237052e363c5c140f38eb61c5430340e3846e09c41d586d11ab20a0c07d91e103d210cc1cf40bd84ee1172044c4a107563644044823f04ee07fa05ac2770d55011641981fa803b003c3c9801d001a003c5e7878b008a352c0d28a0f141a353409590fe808b0e6c6a6400f801e1e44007800d003a011405e80b5077e07b40718ae1258a47bc1ea805507ee14ec39285b30ac6499c1ff40e395c24b148f783d500aa0fdc29d93210e4a16cc2b192670b3e1e0c0b08bdd1722047c2ad9153069e2e8c8d48885111e196c3a880750f4a21341ca8373037e0f241a582bf017204840a28a60816b01145ea81a50f06354c05a8ca8817b038c05e80450f060822071c045077e07b40bf40bd808a32845e681a50f06352405ac39b09c102a60d293052569011602d8727008a1e0c05a85030ac62b848f7873f02c202f41be80e301e6466c05440f38b3e227488f40a981523022071c59f01c6047c5b183530ab646a44658083030610ac5cc40e38b3e4e345d340bd95c205d40b085630e4e1cfc2d982dd23de1c848f1865d06fa4e1c39385630a3a2b840b085030b3e016c05e811f1296454c303888508aa1e9416c91d8817b167c8a9888506fa1e9420240b5808a1e0c5e7919b232a0e5c1be8cd481530d4c92840458ebe225c3c18d4515c2058402280a9034a2b840b080b501fe39541be8387077e147c16d847e816b0efc616818706a61e8c1be8e0e81532f645b783530cb60df41cc8ba0808b0efc0f68ae102e605d42b187270e7e16cc16e91ef0a06478c02287270ac61cfc32e91ef15c205d48f18387034a429c0b987211aa60e6c71f80a9084a285c3a485330d4e20ec28c8e4512ed02a671f81611892317c0c3855d189e08dc3eb8519233d0116393873f0cba0efc0f6872100b6259c2c2874f06fa1a9c22a83870a3247645c081bd01520a342af400f801a007402280b501c602f40798789001e058c22f8789024a4dec351811d030a059c5fd411d877e06144d283ab0239058e00e800d008a02d400780e3017a03cc0b18b930b3e156c1a7816923522ac403a8081178e0fcc5df4163801a007402280b501c6003c05e80f30f12058c0bc81858b3e141a0bccb6102cf))) (q (q (ReplayFast.packedGroup 6 0x5e41bd8afd1c2e0d4c71f8aec82f30e6c2d387430b7a1d7c00683bf071e2c7c14881cf02f206c46cc869910764cec1ae852f06a64a9422687ac83ef0d4c03f8eb0833f0e3c58f8e2307a2444a074c4710f1600343cc8b5b077e10f45a0893501d2159c3af81f721a62c7c1cc8109169a155c0cf83c505c212520cfc399077e10f40068845108e212486e8ea710be450c20a8e4d0a7214d4384873f0c92067c1a98aed214e2cdc20084cb084d067e0069159033e2cdc03f90a715d912564118aec845b0d4c11641f7877e10f40068adb03d207dc1c78b1f1c46073c1e8c2e115d907de006837b042e0f4435f8faa81d30efc238875f071a00343cc8b0f168210f424a8adb036e1e2c5ad8743126a24c42b385c1123a2d3428185ad20f206441d685d7092e47148e091e90eb62d140fb882306e61304576807f01d1125e9508124892b169c3c5800d16b624bc49983f2890f34fc5e28c4f199507de1b881f688ff0e6c1f9856f09c111c63c9800d0f322d62092c00d077e10f459b8401024a2d120e7c187039d11be0b585ab034a070c3f287eb10e6234c84980b088bf1f943f58873016109265998d17071e330c06d933510fe05220d7c1af0491117671f8af088b702fc3384453830e0e6c1e2884922864e646c94449903a0baa222c1870ab621ba21bc41715790fc61f884c9097e3392215c6b503d905fe0bf892887f334746908d37097a35020bfc00d139901961eb83d90b69012e21b804b0cde0fe4032817e87e333a425e8cfe80c30184867905a809f013c477817707e1107620e842a887b29240068a9e8867160462844319a1a0b760068b528223140c2a340cf8b620b72065c53b068d015e0278057092d01be0658001019d01ae088806f00d60442215d0bd0ca1109621890b48817102c211c4cd1175105e2378aac827304e48f0440b9b462ab2202ca3501022ba2200ca4901022cda1ffc55710150fce019864522e24b421f7c3f307de1f4468a43d387a633ec1cb8ccc87e72ecc5ee839917450fbe1cd839d197d0f961ce839b19810f4e1cd839d196d0f4657e8b410d2e2d62082cd51020a31ba062c0bf018a2aba1e3c5ef0bf61aea1cfc00d0b5216ac67c435b82c60d1a058c4ff033202c42bb432189fe16ac3f087e50fd621ec43988d308920664877876285f316ac72f4155a14e33a2082c6971a6d01de0068077020a1e541904105820a0a441c9807705960a443ce839280ef0be43ca810505220e4417c879d00ee02340bd83a3079a41e40b4826f1e562f5c1a881a51d0e30ac8a583110fc23ca411b907f073d01de082829107220be41e683a326d601dc2b1879b078e0d6c0aa43c787ee0e8c89b804d134605dc29d930a82ab0a44288824d0d0a306a03bc155020a0a441c882f9079a05a479385630f360f1c79191bf00ce1f2c8fb86bf00ee3b121e3c30d05263ca41b48f2482ab0be41e683d1020a0a441c882f9074605a41e3815526150f461e68bea87930a8c76d43c79f423cac28c81771ef2013414f8eda85f304141e3829105f20e4a1e3c2910f260e4a1cfce291f990d9e14f883486b7019c24342f58bde474a15ec36905310a361868f0084db457c0b342199a261a5c67b4105820a06060c0800d051a01a20c0c00d2431041608281a50b7e060410c826d0f3a0bd463f8d990e923174627852f0fde1f844638795195616ac91a85e1236e1d8c3d684650e120af217ac377030109b61368105030208643ce81690f2a0ddc66c839d0f420bd4176835121e230aa1a5c5e71f9909b6082818104321e740b485e106ee1e6c66b421983021e7410c4265a4ce0d2c9324181820a00341368181191a099468783671a0a0d6c3cb4367820a09b40c0800d191a099468781690b66158c392926724ca06341198c0f06a20bd41adc37f1c1d09960c381a5001a1d7c3a1826f20ce228c6828e0f0fc21fac83f90dd11a63f348db80eb0e1219e4607835122de14a4956877683030034132835b06ce1e4c0c381a5001a34243cb914b03020e543f087e5198241fc8a182811f9a45e407583511baa304a1b3c169030e0694006874304de419c45185e1072a1f8465d907f21ba0a047e680eb1baa36f460686c506a21ddc294916e86b700343cc879306b6344a17ac187034a230c17a856d20c50d6e2d68567034a419c45183950fd6234c8db8709088a499c1a5c18d068909b6006826d1a210c965708c8a83030694627818086470d9c1b583448603313c99a4105820a1e5418043218f263232180c1050f260be63c8800d1a190bc66b58cfe83bb0774533808315290776040807f18150416082879d03ba0b2e3cd8ca8857b3264145c16102d64bd404641dd820a1e74145887d17ae208c1bb8cd9035630ac4c68abf0816165c2d281dd01190a2e082879d05161e6c5ea428d8f3631ba145c2190e862474141c21f011909a62d89266843f06441d3815d868a158c1e690f721ea49540ae926484331e6c6a94105801a01a410c8bb1020a00341458cf5191a343c6888743123a34140b485ab032212bc67f8283153a36fc65e81ab11b246f438487e10cf2087c60785310a4a0d448b74105801a0a2c67a8c8d05062a740068ce91a1e34443a1891d1a0a158c281828d197a45940828268851b00346878d110e86247468281690b5606ac46c87090cf2303c1a88d5a84d3) (ReplayFast.packedGroup 6 0x22c4231930680e31e744ea804b00e202b60848d0680e31e7402580ad153e434c0b584ff0b5e1d0c2de85ab0ebe1e740078075071e32fc0d580bd06ba46f419084e309a614e43f087e7017233ac68090dd10f61f349c9849f0eed012e3ce85c90f1607ec03b8799001e1e74088878b00ea17044e98bb313aa34540d281af030e159c67b80d500e21cfc27590c51a0e42bc6b78e6b027a140c180804b21ce047c65f41118f321e740f4878b153e2ecc0d7856700e233dc39f85651536192467581751a01042e1e189df1d7d038e2ab816b0d9a06fa06cc19b042611cc0b086ca81ab155c53d816b0d9902de5d7800d15ad02c6545800d1475022652b800d146501e654a800d147d003e03c822d0f261e2c00740459b560d0a007c00f0162079c2e985d50bae1e7403c879901b2011468980790f3203545d940458bf2172403b8045176a275c05b8d090e5a022205bc187034a16942ab816b0a46070c1ca87e505f61ed48a188730c6a066c0cc8c1307b6020c21f8cec808b2ecc2d585c900ee0dec2fc85c1034a061c05b89db01c6342c449804502c20cc467781c30aba1f948a1819b0106115c60a82390841038e4ed81a502d6148c0e183950fca21cc0cc83db05f6430c0a0818d03261b1c24884930b220ae205bc5bf0e8611bc4e980711a0e022673580b7011103662e480770f3a1e6400780b103ce174c2ea85d700f203641cf8bb301c603562e480d481b30e3c2fc85c900ee036c06c8bb513ae345c660829b0216342206cc38f01b617e42e4807701b225445db810b02490366715838f0bf2172403b85bf08de03641248d0a81b3036c06c89ab1976042e44980b702e64bca06cc3011a0d02c63ce800f016201e43cc85c90f161e4c2b38077218a03641ab837b00d21afc10c8ded06620ca419a8567218a01a410c86bf0b9201dc18580359f6e3e0c74c8fd10dfe0bcc01a40d9801e1e749d187930ace43141cf85c90f1601dc03c879917660364071cd171982095414d8165118503662b390c50b921e2c06ac1df00ed003e03c87990f3a2cbc3ce80790f32003c54f40718e121cb40d38d06801f17243c5807700e2434c00740718b921e2c03b85670f26003c3ce80790f320e3c6c68d13197e34546ec85ab035616f40388cf7248e1f843f287eb10e6234c98381091a0e13fc6f4819880e301e43cc878b1a2a16f40d587931a2606440588d8b0ace36342e480770b8216bc06c85d7017a341c281889301c64cd4088888b016e05cc24e8347107201c4016839506820354722810a81b316bc68985c900ee159c2ec8565153607dc25d8ceb1a021cfc2ae8081080619246ae842702c60d6c42e8349064e0e5406c41f78e120cac46c835b032e35720cfc32b1d65003e3ce807903ee003c3c98b30801f01e40cf879d03ee2c14058875f071a1e2c599835105be2b9c0c285ad116e003a0fbc1f7033f1e7403c8799165e067c3ce807902f31e640bc419f8f3a01e43cc8a9f0f3a01e43cc8bb30f3a07a403c8799034a061c0cf837b00d2059c3f0907f2306159c0ef8a9b1a01067e3ce80790f321e2c65f83ef033e34521aec55702d61b348de43039d2626e476d425584aa345a15ccc79130e113a12ac3e5176902c60588079045b1e740fdc799165d01162e08044816302c40fbc5c90f1601da058c0790f3202c43ce81798f26344a0b2c68f1a1104963a185bd172e2ebc05ec1ab0b5605ac8de81f705720c82058c79900f204942d581650b5e17043ce878b0ace27544e98d150b7a1d0c1168179034a02c454f84eb08de341c9c0872d060202dc6b78161197e179c05e40b180f21e743cc878b1a2a1d0c2de81a50b5602c40fd806908b6341a116c0790f3a1e643c58d150e8616f409281650ebe02b454f8515016316ac2d7837b197e06ac0fd8d0702d6070c8d887e50fd60c840408873057233ac27180b083f74e0444581610f8233aa0fbc45f22e505960b280790f3204940efc0790f321e743c58cf7035f34543a181a5039247cc034837b197e0fbc0cfc3010a46341a0b2c0790f3205e49d1816482f31e745d941658f3201e409280790f321e745d98a9f13aa16ac8698cbf0356208c0848c1109fa341a092c79d165d03a61a281a314d901ee1dd8191059a1ad40ef407988e200343cc878b01d201ec5ad8079015a03760068933125e067c58740798bf20c2c3a180ad0b5e00344998931125e2b6c0c3839b01ba0d5c1bd82fb15fa18d497083ab08ae2bb486184210a760d4c16d8b4d005e114c2dd87a3207a01e40b281ae81bb1d7c00683bf071e2c7c34c835303ed01ee3c5856701d204940068179162601ec0068adf149a0efc0f4834f0aca2a6c59c870f169101ee238817901d20efc3af838d20f2175c2b38d8d072616bc2e083eb075a064494d81b704aa3b041a48303047e0374284807a824b0efc238875f02f20e34074800d0f3224cc4978b0f024a067e23f8ada824b1d0c0db800d126a24c42d785670b82064483c85d7123a2d3428185a303f6103409241798f3211c43c5800d077e2d6c21e817915b6067c71f81e9045a2bb20cfc00d0ebe0efc0cf41f79c462bb20bcc3bf087a00348698b1f07320edc41181f715d903a63c584710ebe0efc3cc80e902f20e340068933125e2d6c5878b410b4e2df41f98ada82f300345ad8b4102264e8c56d81870736)) (q (ReplayFast.packedGroup 6 0x140438b88b3104e077a0a3c1e10e8e051c1cc855b1cca220c41c80e9801e06441db80e90b15051e2ce800f03c2092414580450ab639944428ea7260e1a4c44787cf110620e40f987470322166c0a38a3d164a0edc2c58d6b1b120d140d18b2901d635f405c9392828f156c6d7870903560874038814702c2158c2909381216a03d206bc00f0322362c1db80d70b150a2e2ce804503c209242ad8e65110a3a9c9838693110620e43a3800f0322362c1db858b00aa035e08683450346035c6be421b8436035c15d41318522177c28889770262054c16a408f811e011212ac29104930d5c11ec1e1071d08e6463861b11a108663468232811f08dc33491b30d1a023a0f0c79b008901b62ce91530036265a022c00f008a01b46a841b1801a2d5a036c045001e00b46a9806d043105e600780dd9762003456c406d808a01b40078b530b560dd466b8bd503620e741c08c6f05364924461808d0fde05843d29381214634da01ac00f006a0034034837b197901b600780dd001e01145a9800f070201b46374165908a1f1483f90dd0ade15b453f41019a2e00345ae4045843201141c0887d06ea00b45ac8d5719ba167c0808bdb073a317446187ef02f20a2c3d2891f1a7904060228b590b3e0dd466e838110fa454c44287a5131a1ea4561406d874e06441a2832706560d2424e83cd06b2078487a82bf00da04040b2422d801a2b6a022c04504310376016879e808b01141ba838118962c7c06e9153110a248c665859d07960f340e8822d174501162ce80dd23f20e041ba8743005a0f2c1e6822d008a2b6c0d5855b22a605e48f9807111060a2c243422d8b3a064487b90f503c20d641a481a3057e01b4080808d20aa22143d28ea7260e006c53d8afc843b154c0b580708203362c080842081bb00b45ad800d1a2a0dd466f838101ba31da10cc02d0423003c3cf41d1834a496444287a514f607448dc420d86f62c520e8c16103774e0413a41798e121cb4404808c81bb06ac3a3855b23e636bc0388d3f014b1c241454071a67e3992022cafd233a2e0a01ac00f163a0dec57d402d8f1200d4016800f05b900d63c48045005a0efc0bc838f006a03743ab800d0b3a394456d83550dca2d1201ac02d077e05e41c7800f008a07b41d7936b05f637c443c91111ca21d5c1ab800d061638fc1f08211059a0b0404281bb0be21cac0338f191f423e3429d873f067202940a9804d008e01c401a4179805a0efc02280dd06f6003456d936f163d011601683bf008a05e2042c00d15fa0b6c5764045801e00b41df808506f600b40068789163e00b41df878901ba1d1c2ce8103077a0b440e8807d0d6a01140d483a1070a164c11f823d0dbe0b04108820d01a20aec349861f0ec61cfc468855125fd083610e8327226a181a016c78d0f12003c0168d0c836716743fa404587724dac395832b008a0842016c789001e00b40d981ed041a086417d837b075e1d5c72891111be201a410886df0582019c116912912ed08365979153110a167c2b1872d0f4a0b6407c83e1172e06948dc81610a42188c660820d042106ce8698cbe826f003c03dc5630d1500b63c48137001e00b40f6807b18262cc406a859f036634240b581f70182057c3d2807500fe03ac4428aa11ba6451a0d9c0d516621cb42b180f922a622143d291b902c2148489586230afe084203dc357071e01ec11c8b2e80f72cbc2ad859d0b9e22142b181ab041a03d409c821d09b100b6007819107760e844c081f325360d5c1c781d10b16040c0d9823d00fa164c1c280d1005a47b409c86df0582086c195807b05761a4c9b4873f0aa215a495e83331a2508e68a988850f4a07dc68341378f1a04dc79f83b909de150c195873e845b03e410c82fb06f60ebc3c48df100d21cfc3848b2f22a6030c4428d09124609d210cccbb162a483c5cb40f98e5a422a016c447005a03e40f98358842707dc13a421189b204e638f91aa826f04dc1dc936a826f38fc332866d0cba0e3c11b8e2307720d0c17f84d9026e1d4c8e68019027212c20fdc53f0e7d07de0d5898483d306948dc898521460584684938119f103d63a381ab0b3e454c441888510721e9475391bd246a47443b1816101721c2407a41e79a1e00345aa41dfa1521ffc40d827d04220ba470582a71bbd06be040835f0fa905e61da838e82eb133c2668ce282e7460c0e68e4b19fd05964bb8511011a0cec4bc41638ac210ea0afc1a5069505063a381ab10f5012e041804a824b0584570816c823f0d4c4118ae2822301fc202410b8e861d245904109968e003468140dd9a2603660068b5881ab2ed40068adc818306940c380d4817b2f3c16f8b9080e71afc12640719dae057c7ba400f8f32003a025d1a70215003e025800d001e1e2c5ad8071017a2df4006879316b2159c2e090d320f22c3c2e982df169a208c03940bd809600343ce878b16b62c7c1cc8793071a01c45ac8743126a003c03a8109169a155c08580ad86a61252038c04b001a1e743c58b5b0f262d64007807515b60374038837b15fa38fc576835305b6114a038c00d030e0e3c58f86991b321e8462783530a520bb43eb80d915d9012e3ce81790f3a07ec3cc879d0b921e2c03b804b13aa345403880ad0096155c0b590d309fe1e7467b87430b7a16ac0258cbf274606ac8de8a9f0fc21fac060887b11a6) (q (ReplayFast.packedGroup 6 0x13b42194005925a00344e8400383c2000c00d800f000a2b640f68035163a012c62787090e5a231c7518b4a806b003c596839b06ae00d41d58e3f1f460b6c575404b801e2b645968045163a1a643d0835305da0864575400583c2000c00d87430322067c0078b2d21a62c741cc81c9008a471c59a86fd06a6012a001c00d00360114016800f011e1e6c01a80690006016c0f98a9d01763414396856301f219e400291c70df22ec429681dd05de179474b40058e5a003454e80f90cf2471c37c81dd013233a400284c505e102ee00781ab001a272c4e785ab0e8616f427f829b034e1c2c53d8bb10fc21f943f590dd028221cc4698199260e193423186530e6e1ddc36482f080b7023c006804500361e6c0348003001e00d401680bb1a0a1cb42b1805b01f219e425491c7176207b437c852d0bc2053c0b085cc8177006c04780450f3600d4007800d00d20a6c02d8bb0811f00343a1801b008a003c148808f139a0e3c05d8a9d017e434c0bc81a5030e09b40b391f301821c243f08cf51a0a128483f85a3130605ca060c00d001e069c071870900fe02040aa8c0e81770a44047838f001e003400d89d1139a16ac3a1804521a605e40f681a523e633d427680bb1a0a03e407985a30cae03fa05dc0c102d601d48ea815e811f0dd409b405b8356003c00d939700b61c2439688091a09016e001800f008a00b48e38ce900b634142b180f90cf2303c2968083011e33d4131857d0dde1be400288db07e1023e0c880db25ea487c0ec849c80b7003c0b58a7b022e1f9467a887304461c6a00dc01b0b3a00b402d837b011e00345809259111e21340ce845c811f00b402d83750036030c0368b3306f601a42ce9259110a248c0e88cfa80db2b7c0068bb680b7006c01680bb03c204b4661401b818602ec2ce806d001a023c1bd801b159649641cd87c511060f0c0e9877d06a603ac3628e57100d006e00783bf03da0dec02d87430b3a0c2c06b839b14a23af43158239034606b49838e4f05420a8c00d836506e20da46e38edd1ef63ecc19882a90dfe0bdc796882910b201044288fc68083122402040d7801a156c732888f1c7e21340ce8ac8811f02ec061806d001a2b3c1cd859d0f8a0f0c1a98ebd0e12023c572406d8e86030c2ce800f061601b406b837b06ea07ac03480ef122a245c5688a3d030e49642ad8885110e06cc17d8ea722861c2498384a123160eac00d807f06de0a240cd81612186444419c853b047e08840ff40ef81ae0dec1ba806900da030c2ce9153110a1e9449180ef03a2059c54b40ef94ae2eac05f81bf02c205ac0dd40d780da030c05d8045005a04dc06b8b9700d22a2c0c3855b041a21bc0d2919501d603bc3b983d317c632e206bc381028629cc5bc81a5030e156c3b9886f188603ac0778be3188901b6061859d008a003c06b837b06ea01a40f6806d122a245c92c88851d4e4c1c34b801b164e0d9402c84ed2222064c0c682bf0d8e052a036c0c3001e035c1ba81ed06f601a43a1859d008a156c8a9806d0366220c442820106ca0dbc1b888690e1241fc3d286551d4e248c983869301ea09d40a38bab1f9a03ac09c84a90239051e1ba9153110a1e9432a80f504ea0dec03492f50cea051c198847b0499051e1ba84ed03a218c42d8888b175224945d640f5a59203d45d540d7817604dc06b8143041a01a20a1c38115e9035e09b80c301760114007879b172e01a44d589af01ae07b40c3855b232a000c2b1872d10de0e5439f80eb050a199c37c852d029904de148823c8187434c05d802d018604b405d8045005a1e6c661412d801a2c8a061d0d3026e030c00683bf01760114007838f1226243c51d81f30ab639946b5812b111e362458c8ae50f9e04b209bc0c3001a0efc05d800f026e142c2b1872d121a244439a8395032212749ce858a826f167405d8743018600341df8045001e2c6c1c78913121e13fc82a88851d4e064498386930b16040c1db810d034616441a4821b032a0b0458c81cb10862c5a061d0d30176030c022879b162a454c44287a50e5a167409b40c3828602ec022879b21a6003c0f9859d135a26a465d8b15071e2a2c061816b22a60a443858ab1110622144438cb710ce1e9432a8ea722861acc53d81bf03324c1c0d180b907b6124c26a84e5197232d40d7927106c1050e05d898d0286434c58a4143808a02ec4c690d301ad03d60b58199037e0f6c0ed40d78b3a32ec1c7816b22a622143d286551d4e06fc0cc930708da0f6c38d8cb68177167401680bb0286035c0068adf21f2496206bc02d028607842ad82491666011410e8daf00e2342c384816101ae158c8e380f4828702ec2ce91f9028e00341cc81431d720d4c384808f1591051e2ce81e10492003c05d91f9008a2b4410e91530ab602dc4428daf00e23a9c38481610ac64e042cd80f581ea42d429040bb84920784022802d001e051c05d81f303be003449d893d149a156c732888f0f9e35ac0958d8916922bc4096c0eb098e04b20efc147005a07842ad8b3301762a8c2078cfb01af156c10e8071270a342a05dc147049207843a3859d0176156c7328883110a20e475387630d2600b4006893d01ad02ee016814703c20924599855b022609543a3859d0b720c2c10e915322ae01c46d78d0b1106221401c81611d4e4e043b18cfb0c261a5405d84650282) (ReplayFast.packedGroup 6 0x167492c88851d4e4b8c5ad40d7874a000c07485b10ac61cfc2e480e703d6059425083a500fe036c36884ef031a035c0b88afc81b701fc06d40e7874a000c07485b10ac61cfc9b5807f02ca12841e680db0da213bc0c680d71baa05cc2bc808b182d036e410875f0d7e2c3c57e8977049a0da4144897b01cd00d601a863080ff1e6c3ca807f0f1a03bc03f800f16a501fe03f878d06ee000c07c80db16ba2b745908b11073a1e841d282ed08ce13bc1a88aee81b7036c03fc98d00fd036e1bb878d0325024606d85b10121064e07c816483071c7425041799b022c4a065c015005605640654173820e089a0b3c16708162af203fc79500fd05be5898071195905ae52080711555059e2118d21099634da03fc00300fd05362e4878f00ed01fe3ce807f06ee1e340b3814d16a9059e1bb807f01f2057e3cd8b58810b2c4405e8caa80ff1e74042879b00fe208c1bb807f0f1a0e9427782ed02ca057c56c41658b3a05720afcb570f422c720aecb5b15b647e458f407f879a01fa0a5c3a12472394203fc37700fe03e43c680ee80ff000c007807f06ee2bbc5728ae315d61d1c48e855b03660234384878d02ba0f2c87a80e880ff01fc042c78d06ee03e4077407f8f3a1e6c1bb878d029629245ac83a7032243dc2c98591068a43d42e3807f0702021458780e906a2137c046414b82be2d4c5ac807f0b3a0e040a5835102162b6a0a5c14b1605057e51d8a331496291c4a08a4c82bb2bac5778ae515e225045644137826e2d4a0aac4cd1789053607c807682972c4c8fc8acc828f01c403b4143899a2d020a0cdeb1b4214346fb4139897639bc1fc4137968a2b6c2b58a488217156c0c387df24b103e63c6879b021604dc0d2800301f104de038879b1745042e085879b233a000c12f8cb082171e6c001810a823306942cf874325c60be40d988c711a214ac83f912302320732096cf77061e3de2074c56304c902461f4851b01d2139c38e809082570584905411d8e86156c0d940f981f2320208bc7f322a504564439143110a1e94441907f034a05ac0c38fcd26ce070205ec08d241e1e6c3ca80030f1a01c45ee80bd17b5043618d8f22821701c4259410182de137207ac4c924d101ee2638d0080e3172403d80f503e641e40388169001a454c12f88871516450c08a882317f901c603880f500f617240f9907902021e1404d410181ea000c086407181ea00340018c9301ea0034001807b150217240f99079001a31ec0d59153110a1e942cf8101001a31ec8a988851d4e1e942ad859f19221914038840f0216084a07ac7950f36454c4439143022e05a407a807b158604544118c2e822f03d4001879b195d03d63cd8117023a000c10f907922a622143d2837701e90476001811d04de0a0a08ec07b00062a1208bc07b0006045c08e879b22a6221c8a18caf02d2097c08a8823180d045e3cd9153110e450c095811702d2097c078826f022a2ac4384808d0006158c1d4819110460d141348bfe822f156c001811700e2320208bc3a9000605ac08b808c825701ec0018a8504be2a3a091c677211209fa08eca9104be2a1a08bc19102b903fe38481b280f736fc03d8117131a1724006878322a6097c4428cc10f4a03fa08bc98d000601ec3c4810d801a323a085c70902c24bd4643410382060ec416b407b832226342e4858922a622143d2898d0b3e17242aa807b000626348a988850f4a003463d81ab0b3e040608081c280f726348a988850f4a1724006807b04be330407fc82b114501ee4c6800301fe454c44287a50ab6167c2e4800d192231ec3a181b3043a1c2403d8c8a820300340b0816b064903fe0068c9304be330a07cd153110a1e9412f88a319b903d6006808d244205ac253402d854600b2079c00314e103be001807681db003495540e98ad2128a071c2a301d902de04680b681af000c73640c380060e42060c003072502ee00183888137000c1c640558c0a015204cc5ed09d1021e04391ce811f048c335408586561cca02dc31b100500b64728208803718041834003805a003c0018383086200b402d801b001a000c1be8b1f0006006c1c38383001e023c570816106520cc404c809b0176021460b82330ab601d40c1819b25f208b205dc01b001a073c56d409b801a0e641cb8ade81330644289408f801a023c116809b20fe220c82a8b4c811f00340c883b70b16208c1a281a3010a0bb40478845109620e4891905516a20e648cc408f801a0f141cc8b01033a2bc200dc02d00060e0c00d8b2e80b71e0c001401b805a000c1c1837d197e000c1c1838700d2454c836801a8097132454a401b8356167c00d402d8f22000a00dc91f0386058457082128007003c001801b03c2079a00dc01b000600b40f08100808b0e6c0b2401b803600341df8003008a156c02580d50736061c46283c306a62bbc33480f9169e16648fc8e3f1641012e001801b001a24e449b83bf008a003c0c88589071e042c590812b07322bbc074835305f9006e00181e11662167c00d8bb5233a33041bd887d131e07a200dc00303c22cc44eb89d9008a003c1db819121a6162c0868349068a0e3c6608581034606d4008823f05fe1d2421086a51a1207dc00d87e119f220e41fa401b82d6202426e8709238e33b2001c02d001e006c00181b1000600b4007801b03c2344201ac6b301b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5363a282d2825304a4813830d204104a618d8315203904961e48fa081270c5c7e2402d81260494187802d1e8104964b98ef88127238c14b829d061e3c0203ec08100fe01f40078379012503864128125061e038206fc0df0252410418b904c8253037c18e830f208d04968178f0b052a407a03ec3cd00523f0c03f80690f2a030c1e680a300fa00a400181250e9635fc24d8f3306d20c3c7db412580fe01a43ca80c3079a028c0148fd1063a0c447998fb7024a0da424d412580fe000c89b4115861e3c2a070c8e31e95037e7b88f5d06223d92052c003001e0b2a03ec07d0147000c0134093809e041203ec02900fe01a41e6824d00fe01a40148081014601f41b48093079a000c89b8f23061e3dda051c02901330f3403f897700d1024e040802900fe01a43a0807d079a3de203ec36900f9020603f8795018501f603e80ab0102024c152828d1e05024e817830d2069020614f88f080fb23ec18940658c22264c4be83671e220c54778402b9fea402c1889000805301fc3ca86be803f24244c54017802e10dc26084c71a6d005e6a08417099a34b2005c065001600ac2ad801f13ae26542e481fd0052005c101891502ee01c40b4895103da3c8c794830d07cd01563588068803f00ac005899500ca17240fe8029002e080c2ad891502ee0494038859f12a207b47948f23061a26d2005d2c500160194015801f001a172404d917d120101162ad834f251d007e10181fd00ca015400f8081008a01f2040cebd0e1223d2022c57b0149009682a914507fd007e005800d126d002e005878300aa0034032893b12020114968400b801a0804101801f121e06dc005401f8056028c3c1807d001a01940148017004a007c0bb8ae11bfa248203ec00d12750196007802b02fd0156051802b800a17fc0148017004a17cc30183cb0481009e587800d191e00840a68ca8804300840278c8e80430034587401d8d0e026200ccc8d001a2c32002c01d0bfa17c4013807f000a1af4943801902ca009a00cc07f00d20f341264005800a01f426b8605003200ac0104027804e00740068934804f00744ea402182e6019200ec869000b00740108027000900863cc80de803b037c0138171004223cc00e805511d9008606f805501be05e401381151386133c04085c900320084049807d03e23a5c26a80e0822b156c08a81711cca007444787cf01be05e4013805500fa0f641eb8e0901d6172400c802101260f540f889590102133c0af913902523a544ad86f708da3a620b8c115004e05c42ce80df02f201f41ec83d713d223fc4ee8081099e49a4441888f20fe1f3c70480eb0ae201544ba810b07824bba0b8c78901bd045608a80df0f22037c3c48a30822b037c03e83d502e2003408a86f5127104560b8800d022a142c502411581be04543c888fc822b05c4006891b022a037c0c0805512c506062e480190042037c0bc8093004e0f540c0808107ba3a5402a81f0830305c400680df123205e603e83d504b505c608a80df004e01544a941158ab6037c01383d5003a23cc4ec91ef0b4227244e28da7022a245a00ec55b07361ecc1fd88dd0ef61b14258801d097603ac44485d081bf009c49a800d13a9009e03f8019004200ac01380df041605e4950807c81bf1e6c2fe85f100fe060403f8019004e037c0b841798f3601fc03485fd0be205940bc81818f2a1aea0b2c07f003217c40b241798032009c06f800f03d609320b8c07f00d200642f8829902cb000c115415f80fa135436d84b082630ac48e4412f88aa4364247410d89e2110207cc045231d01a607c8069030103fe05e80ee80d303e4006806881f3214c57d806901f20efc06040f98f222bf2034c04f00d1039e3a188d681af33d40068b3e818b003459d40a5801a24c2051c995001a241a045c201050d01ce5b2800d1591019e0868f2a809f1e540274059862a3de2027c04f01f202940af404f8f2a016471f879b00e60164052804f16b201fc8df80bd0ac6019c987822b0a42022c45b4073879a0164052807f00e621f202cc79b000601fc0528059044a019c2b180bd16b101661e680a500fe21f402c80a301790166588805915dd028e1d180a5009e028c03f887d018a2e4c5fc81a52662454c39c888501d21e942d88246818b167c02c8b73034a417a02cc20706a23de2027c3750f2a1e6c02780a516b1013e3cd807f014a0de443e80710b9207ac05e856300b2035c8df806701b6013c987822b0b62148402480c50e722a9c7398ed71dc63b84097841e81af07ac039c379074608dc2778c1723660da40984059817a158c03885c903d60e8c03f80a506f221f428181f500b2152c61793310e7203a42bf85b1047601ca02cc1eb07460d14191805901ce0db407b80d681cb2c4c82a87dd01c90296001879b0f1a02940469055110a3a9c32a80bd02f203969718713161d013e02780e481cf0f3402c897681b746fc48540d782e2319428840a58f36158c3af807f00061e340528071074e06441a2834915fa2d6c2ad874301fe1cfc07487450b0216c40d480da814b1d7c001878d01ae03e41d1807f014a2e445c1915301e22214384892301d216c45e240a580061e3406b807f034a029408b8c3a814b0694001878d0b3a454c08b888519621e947538923038646dc0528c9a81b701fc35f80e5057a030a06bc0d70e12) (ReplayFast.packedGroup 6 0x3043b1869302ca1b140b6888303a603ac0d7416d9cca41cc2ac84bb09722c1a0b2c00d0006057c58981171d7a1c24013877d110639942ac91c7160d057e001857b004d050e08b814300e2000c0078b031616020404d8b050f0605bc1cc811f21d5050e08b80710006050c0aec04f1609053600187951609050e1df8117028306dc007858a822f000c08b8003001e013c5c741179712003456640e983da3dfa073c94f20760a7478340ad80420116027815e804300840018b2f00ee00840018c8f165e011468980711766069408b404580422cbc0b88071008a49ac5d940458042000c597807117664b3c2d9872501d100860b280ad087a01140018020808b00341cc839b163e36fc56d402182da00840068933125e05940228b5901ce1cd2022c16502da0504010800d21d62d34570816103ca0112056c16d03c602b40a0c34f004102b60b281e702ca05b40a681e3015a050410b83c4815b00340564141801a2c7c56d815d0f0e16642ce84cf02862d340a08b5883cf00341ca839907362c7c8648ada83c705b40b285c9022600340f1839907362c7c1d98ada83c70f0c0a6c00d108a212c86e9123029a30f45ac406985220bd2002c00500d100d601a8068812302440344139827201a203fc07f00d101061488040820b0a4408241e185220f1a0efc2912385076e118806883b3397403441d185221b3a0e7c2910f750736148874a82370a4408d41cb852208120d0c2910341070e1488dfe81ff03fc03441c18e3601a20dfc291275506ee14886d281e70a4407941b9852246fa0dac29123ed06c6148828e835f36f403440d181a201a20d6c2911d1906a61488d7e834f0a4489b41a3852242420cfc2b500d1067610a806883370a441154199856601a20cac37f00d1064e1568068831b0abc0344181854e01a20bfc6b300d105e614886be82ef0a443604173857601a2061c2910185030614880c081770a4405d41718f26054a0b6c00f02a5059668a800d16b5057e3ce815396a603bc3c68430829b003482a85cb263a2d345a08141a6462cda094c1291fba3f8c1888fde825f0c447c340e594d601c451a408b81ca0d22002c005011500d6002803481230014048412d800a4602080c0050d8d03fe00286a481ef001488640d1800a0342072c0050a75036e0028584817b00143ad40b5800a181a046c28100d1018e5d5800d15a5014602880630012003c3cf800901361c74313800300160fb2028c06300a2002406082b50136003c45c92f50ac6148431487550f3d019e033808d063225fa046cfc5063e3de2043c0b5079e04b2031c08d00a2002406082b50136003c03181ed010a02d40b683af010d02d67948f2b061a3c8a043c85706261f6c1e083cf1e55021606082b50136000c0078363010a02d2031c00500c6023400480c1055e026c001800b03de021439f91310c3e18ec33f84a10c0d018e002808d00a2002406082b50136000c005800f0a861cec39e88b900c609cc05a9155010e07ca05ac1ed00ce05b43ed831f06323f12033c0671e69018e004809b01820ad4028800f0e7623d41b5808d00060cbc45c87810e7a150c0318245059a078c0f6933080c70234004809b0ad2052c576800f001a018c6078c0d0202302a046c00904210216313931a80a3000c028817a80c7003c0068063181d01462b180510012026c001800b001e1e7c39f8627066d014600280510c76000c005861f0cfe181c004809b0e721282031c00d04ea35e45b2405b80b623046fb405b861a0c6c72340518012026c0078e510f3d002603f83cd001201448948685079601a4288815300060532028c07f00b600241e6807d00d2000c3c6808500c60142042c78d00fe01f40018085016a46fc2a287cb011a013c0078b5705be2d5205ac08500fe016c0048069001e1fb402791b306a22baa042c78d00fe016c00483cd00fa01a400180ff00c716c42b180db0a21016e03f807d0006095c34288af0d761e342d180c306d201440bd88f480a3023407f8003001e02140728b0c8087010c78883151e11010e186831b1e19002603e807f091a11f400486850166432c1b888af225207ea004c003056e01f42458485079a01fc00488af22521aec304805100fa118403f806900863e947ba8fa71f42016c7ac90390632057a02dc05b02be3ea2021c07d08c201fc0348003016a02f41498f950086409c02d802680870a4c12880431e923d3402d815e8087010c18c815f041e018c81440bd80fe01a40018f79004e3c8c18e899a816b02d479e90091ffe0c7401340b58526408c7a38319004d014603f80090d76000c03e85a302f5002600182b700fa122c242848d08c201fc2fa83c70bda19fc00480c3017a1ce49869003016a378471a8e331c7638dc0218050817b0014340807d079a01fc00182b70012030c00580f7017a01344738c65085209da05ec003056e122c3e5808d025e31941b588f5028202f43c680768283000c007804f161904be71888711b51002603f80c300060adc03e848b079a01fc034816501ee04bc281800911ce02341498140825f01f4246848b090a000c097836b0372226c00182b711ea009a07bc07f01ee01a20b2c6810bda01f4245848d079601fc2fa83c700064c34801804d016a161c2f4837282bf187402182590832494c9a340b5800a013400584290169)) (q (ReplayFast.packedGroup 6 0x408409880b321960dc463240a5861a0c6c052903080ef01dc18d830d1c9101de6fc83111bc9010e0218076816f394c18a8de6814b0a7c021409f91422294854909520a2000413e407b834a167c82f801880db1c24001800b00fe027c03d872501361024036409f801e01fc04f87090006002c00c876b01361e7c0528b2d216e10240c240a58136003c38480030016029406e8e8708123412052c709014a006204fc709003201fc3b5878900da027c07780a581e205a48a9923701a9027e0078b2d16660474598406d801e003401280dd00da047456e40859b6e37141868dc2806b00640b4803480f70064007800d004a2b6485b80b680ef3bbc1888ef480eb003c9728025014a037202ecac9004a2b9a02cc087003101567e280591f61012e01e807f10a2143442d87c7019a003413a8d0480670c141f64027890210ba010c0330de600840198055009601fc375805d0e06026c019802106c6009a02ec019000601fc39f856302f60212010c0330dee012c007807f03da067c01086c3003100ce0198019032a0142025c76d0006002c00c83b70322130c0198af901fe0142019c76d00fe026a010c00f00fe00cc01080d70042003c0bf8152804300cc02580250042017403b807514b605fc5304077801a131c03b817f168901de26380c480eb00cc010800f02d600840bf804b001a292202ec02100ea12ec0c6800f00fe0174639810f05ae12d41d8816700aa026a02ec03300960094010807500ba029462c815514b50176019807500aa0172019c04b004a008403a84bb00fe01dc01984cd00f631cc044407b806612fc266804b001a0084521403380960034010803300ee012c012800d001e13040a98b4321322b6203bc04b001a0084007807700f6132c59a407b8042012c0078077001a291a03bc07f099a132403c404b8042003c03f807b00ee0b0c266804a80ef01ec03f800f00ea008403b8055013e003c596809b1ca203ba04fc07f001e01dc25d84cd097e2a6421a909901d6295c2228a3c80f701fc0078075004201dc0bf805519ea2a5c0ba84c719e2426402e407780f601dc972407b82a6133454f407782a601dc62c8cf680ef01ec54f40218042003c0a98077004a008403a818d00fe0154007809b0206037203bc021001e054c0108003001e01fc3c4806380ee2cb2010c07500fe1db404d8021031a01d403f876d0136040c02e84bf075601fc04d818d0206006416b81070212018c006809f017e33f2031cb29004a2b5202ec17f00fe026c728801900c600945938cf9073e06941fe805d19f61fec1ca80bf8306009a010ce510041029653084cf177901d603a86eb0159025e0128b2c80eb1b6403a4081801e2dbc0128c0e80eb1db40288018806b2b6c5978025804a361c00c4033801e291a012c033006a00640128075001a00d400c834f01f21e0c5a84075806a003400c800300ea2d3c1a78d9d01f21c4491f4075806a009400c4035801a003c5a58019001e0d3c1ff914310920f0c0a9839b012d00ce0408033073601d401a8097801a003c3c48b568067020403a8035001a003c3c8878916aa00641a783c3108e3a9c27085750ade00340078761124e24ac0198b5680eb003c0a98035877e003c052875f006a1e7c01a8019014a4bb4447884d02a20d3c2ce810b00ea0efc07c81c9001a000c00781ed25fa2bc4170825304c2020c5268b390cce043453b8f80806b1e2400c80a5069e167408580751b3a00d41ca81c918b602fc3af83bf0182003c0f6856302c20064001800b012e37cc07b85a302c604e429090b509ea3f3c18f80e8817f00d41ca8c5b03921b14006800f1be604da052c0a300320d3c07c800d16ba1e2406c40a38f061e4405640979ca203dc0544091a1b218a40bb4081877e026c040878301d90206006800f163a00d600c855b030e0d3c91940278006002c0c692d901fd0066013800f000600640528027809e009c0018143009e000c0138b05009e000c01380811922167404b8c93006a2a0408c81a50e121dcc0488c871916146c97a8c8502c21eac11a40818006009c0278035150202040a6819500e2167c05f8117034a02443b981c51916321c3d29323110a08d464240978006009c02781430102000c013804f006a2a047288df30d8a3224325811e806b013c007811f00e207b40af811f00e2045c0d2859f006a025c0958ae0812f009c02780031916047c048c071241e045a01ac003004e013c08f8071022e069401a9213191500d60018027009e324464987430182028c0018027009e047c03881170ac606942cf80810b7200d46438091190a227c2788c89097e112c8398dcb256d02460d2859f0826156407a84c90366221440787090f4a1a4c8dc81c502c202e429090b503b100d60058035038202440ed8c8907b6025c642411f8006009c0ae4081804e02040018141023e05b4649919d160905b63c181658102026a0a0c1170102009c00181408287045c0a0c0711609047e0018027010231ea013c11f004e0efc0a0809a823f009c0e4811f028616cc57087250006009c0e481430ac60efc00785050316162208fc0270392000c006800f16061e0c0b787490732050c5708161023e16ea013c003004e0efc0b28791013505960018027001a05943c88b1082cb000c1df8027001a057c589811707361d7c2ce87430472) (ReplayFast.packedGroup 6 0x1040e781b500520146412805100c101063ca816506d20102022c73900120f3403f80650032000c02281cf036a037c02f82a300d23e8202fc05f07bd0116022801880131e54379800880df01dc03740658032000c312861f0c4201c403f879507960594020836911ea01946f880ab019e05ea038c6250c3e1884311865f00fa17bc0418019001e01c40f680068107000c00780550f3e47bc0bd407d80f202b402ac7830296026a024c003028e052c0b6400780aa01247c3830d00ee001a038c00300e2380a03cc019001e07b4033407186d222f4016403b800600ea022c07f079a011402a801880df02dc720404b88da012a024c31b06220122034c069063a0c3c81840699eb20c447a7406181ce0c744718f4080bf017c786830f1e21017e18e83171e110146014801900a20184471829700be3c4a030c02900a200644a78ec700bf0c74412405180320a54151902b00a23d2c4128311203e016e0ac851880a30c748124025804a2932027ce751ce20c7473c402b8056077403c800d01061012013c57d0dd1009602d8027009e003c0f990790112009403d8a3c804f017c058805f00b6003c0288a3d004e467452b405180be026c3a4839900c22914570816100a1018601280890032016c2cc800f104626c4072405f809e016e007877501de291a028c5e3003101267f78de5000d011604280a5025e001a021c79b008901063ca80990f36002201dc32f1c5d00de9b5808a8047008c065402d853205ca015c11303ba003408840298352000c0df81bb03720124016876b006e4c4402d802b007600a4744402b84863d5c01580690cd21184028403b835206ec001802d0ed600dc19693110bf6073400c803b0236038402180c28077016c3b58003006e4c44196802d007606ec12181bf009206e40e68019035219a4138805f08c201a402080e11ed23dbc09082bf027e3c5202fc1bb0cd2016c0168243000606e40d480291ed210747b7405b80760064187819700b600de3b58003037206a43e580c100fa1dac01b405b8ed600b40df8049065a00a475640519eaa3a0420e8f5280830454767402d808201443178693007606a400c8003039a00b40dc800f0f2a013c98d87cb0f360412028c1bf00261a0c0dd84ef06ca0e9405d404386ca13ba01dc041079a000c0e68029007501063b580c0807704947e140378f360302014c1a9000606e4014802b8ee2000c0bc81e10f964c32014c79b01e5009e54e80711479007e2558688800f00ec47a830b000e009c00f806f027a3dda00fc05f0616009c003803b001e23d402d801f132200a41b283431eee0afc2158894805302cc8f881a30ed1009e01d802700563a7c0038ffd11ea016c185861104ba049c014804312f600dc7fc8f5f0156017c06080bb0ea20d941b780411fe23fcc1e080510311017e01d83cd1eed00de0d3825d08c2122c7f98619006e106c1f1885b0f7a027478e81cb1eed010e0158e9f0c22049c12e801f1322052415f80af058e3f540e18ffb00be30641b290f31fe2205c1e082ea805300a401d802700563a7c308812704ba001c7fe88f500b60c2c0378043003e26440598061011e3fcc6d685170eda0242047c469011e09cc5344061816600c409384610d5e030406183bf06e243ec7f9861908360f8c028c859089100a600388f5061601bc003803b13221db4028402780760c2c02d88f5000e02540308027131618444c886850dee00a49a78e050341009e185805b11ea001c04a803b003e264404f80b30d5e009c1b880c2813f0c2c02d88f5000e025401d801f132202cc23a876900a10186185805b11ea001c04a8061007626440a283cd000e1db40604095801601bc21481a701a6120c23b848502023d7c0ab859506e206c2037c3f703bd0186003806112f604d40d640618c22001c03080af13260afc0e183650685018600f8f5f12f612140e8400780c2010c0c981290c2200ec7fe80211ff2184c03f800f000e0d3412e8e9f014e19dc40b881921522244155869d0cb23c72003c193025218447fe80211ff2184c0038fd500423fe403788a1115242a440f82ab05ca3c741e082c91fe1001e0108ff90cee01bc45090f32152001c13e406f80423fe403f905900de1d7c089809b05ce0d5c9a8881680df01fc007809e80c3008405c8173007600847fc807f1ffa003c30880611ff601bc7fb834f012a22a440f80a785d2044c04fc1f31eed02563398ffd0c2623d434e80e308c211ac7f988b5005501be0108ff90ce6184c03f80a711322204448881f0d361d7c04a83c11fe20d9404d40618c2200ec030824b05823f52030c2c71e3a0b141608ff11faa0f04030403b813e010c052802111920c3418d903100fe00ec00781f31f7100ee30b82512552200484e803b02264304006806f0f4e3ee42358f1f0276411204fc0a500fe0c3418d88f50616064c308812904a2027c05f809b06ae031408980cd1e3e04cc7dc40cd8a7a09e2062c3f7209d02fe18d830d014a00844648611032604a4128809f017e19dc30b875f0d3502fe30b88a1114a42a484a82ab255e3c7c9398eae813f029401088c9032604a433b861104a2185c03f8461017e026c3af809f08f102fe23080211192064c09486770c22094430b835700031a7409188a50002425412740a5861a0c6c02d80a512f618441508293208e))) (q (q (ReplayFast.packedGroup 5 0x19bc216814903aa009a00fc7390006006c53b822900a642b400b8113005e00a40cc818104d6008400c800f003e3cac7c88edb1f863ef47e280a10095007e00f8f35032e3a6a00fc31d1d8a3c947998f2f014219dc23680c90f861f1c84d88a9114d005e00180230012019400580170f0600cc04d4017801e00240f98003003608a40298a7700520664010818104d6006439c80170df211043c8802b0136013c7478e991d2a0d5c0fc40178006006c53b82290e7a00540118029033200840c0826b00120194007879f0ede06540e383090bee19bc00f85c70322012421c913f004a124c00b858e803f005400183090bf617dc0e38705002609ac00781bd004e10b400f805709a2160c373806b067a0b5a00fc4f90b8644fc19e8595067e007c1694027892610fc2a484072489006e0118029033200840c0800304d6002400c800f04ce0674013866d0e721cf4334879f0ede208c0f6926702f642c400d8075106e3cc47df831d1f9d006e00786690f3e1dbc336814f028a006c01b80fd21da13d200dc00f0cd21e7c3b38739059e497c07d801b00a1009e011800900ca00ec31d87830136000c005830502590076013801c8047000c01880530452099c011401d9b9e4c8400e817a8047000c00580230a3100c601481990042060400c804502ca1d7c3b5805f01be25740508031001a2b8401e8e01102642a484e8039008100f600c819900be008406f818112ba028433b803d00d2018433690b0807b00f403140698032008406f818112ba19dc0cc805f0142000c53b8229005e0184031c61508da427a030d0491ec20c5c81f40518006002c007866d01b64c9422c84f480633adc014804502ca1dac01880030012003c3c18ae100c601445688b330bba0612028c019035601445d7905520da452a028c0191af21fe2022c02906ae1ce4018c19900420604001826b0032017c06f895d014219dc9a6881110262054854909b213a22a401c80411d0a3d9c7a880310242229c0648f6108c211ac2128f628083006401080df0302257433b819900be0284001826b00d201141888e8304ba00c40908040808b110c018812101921184235846d08a210947b54039803206044ae819900be028401080df000609ac5af8039063a0c3c0cb8eae807300640cc805f0072008406f818112ba19dc050800304d60114221903720920484064846108d61094228404580720284001826b00320c5c816903f1d5229dc09082430083031c00682e2805300240328019000603040e7819b036a00a43b6801300821a0c06f805f054601a44dd40418052014400c400980ca0064001807f0f2a0594004804506d2) (ReplayFast.packedGroup 4 0x341e089b3003d006e0018243007e09ec82840178016006400ac06d0029004600980210006090c00580051eea3e047918f830c160164008835706d200d47b98677109e204440a90a9071622a440b869d05ce0b94006801f099a3dfc37890851f09000e05180c10006005c53b801a802f002c00b800f03da0014998401b81460594046800b002e003c0f680050042006c0cc93308037003c00e800b03da006a00fc00f012e037200ec00b002e0d4400c401b9f863b6c7c888551f79005e040805d00f601ca00acf9d063e3c92009c0a30181004605181648017064400780a30b120592004cfb101263caa002c01100120194001800b00321ce439e80130dde1bcc33386570f22026c06080bd002a23d40378707016a001400e804d0059005600480130f22026c37987390022000c1b48363005a005c45e8079002a1f8c0999126802f03040ad8003001622f403c8015031e034200ac019001e07cc0334013802605943c180ac802702b403287390006002c0544011802e000c00d8229002229dc014819900420604135800900ca002c007873d003e07b42e380130df21bbc2208657137a0524117841103ad004e2e3873d0046000c00d8229002a1c140098a7700520664010826b00120194007819100aa1e7c3b78195038e0c242a7863d0bf6)) (q (ReplayFast.packedGroup 3 0xc0c9538fbe80233c9c7998f2d1d8a3c940088f2a80273ebc7e88f9d1f8a3ba47e4801181420f043198e008013028c0038019001a00241b18164801300240088f35061e3ee2008c311063a3ca2006c00b00d9001e000805b000e000400581a900d9001e0018237000a1262000c0010026000c005800504e6011c0368019000e422c0be40018026028c0b2808d0022004c00c8087004200640008f3306323f0a000c0a302ca0d5c00b80030486002c00c800d002a185c33b8000802f006479383191f41003600b8617014605941b183570006090c005867700363cb44278811102a42a484a88a9102e4abc34d82e50b4e) (q (ReplayFast.packedGroup 1 0x1400c80210332060400680090022004c9db8fae8027004c18e8fc11f86183476d8f910cee028442a8e011f7a205485488a9102e1a74173846108d6) (ReplayFast.packedGroup 0 0x43001e002c0f680a30182001c00080030486)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31707 : (runProg 6 (evenMask 217) (s31707,get4 s31707 0) p31707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  intro h12 h16 h30 h56 h64 h76 h78 h87 h88 h91 h92 h94 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z7447 u92 92),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4660 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z5367,Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z6376,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3756,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1070 87),Z4828,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1983,(R Z5604 u56 56),Z1983,Z1983⟩,⟨(R u113 Z2712 113),(R Z6752 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4122 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1287,(R Z5101 u78 78),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5770 u56 56),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2908 49),(R Z6971 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4296,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u94 Z1556 94),Z5217,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u109 Z2317 109),Z6060,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3263 u123 123),(R Z7302 u16 16),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3553,Z7586,(R u65 Z27 65)⟩,⟨Z929,Z4706,Z929,Z929⟩,⟨Z1858,Z5396,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,Z4866,Z1108,Z1108⟩,⟨Z2015,Z5638,Z2015,Z2015⟩,⟨Z2762,Z6787,Z2762,Z2762⟩⟩,⟨⟨Z365,(R Z4166 u78 78),Z365,Z365⟩,⟨(R Z1328 u30 30),(R Z5146 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2205,(R Z5807 u56 56),Z2205,Z2205⟩,⟨Z2979,Z7159,Z2979,Z2979⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4456 u56 56),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5263,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2334 45),Z6174,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R Z7693 u92 92),(R u1 Z44 1)⟩,⟨(R u91 Z982 91),(R Z4760 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1886,Z5454,Z1886,Z1886⟩,⟨(R u113 Z2613 113),(R Z6496 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,⟨(R u87 Z1187 87),Z4897,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2053,Z5715,Z2053,Z2053⟩,⟨Z2785,Z6872,Z2785,Z2785⟩⟩,⟨⟨Z394,Z4192,Z394,Z394⟩,⟨(R u91 Z1403 91),(R (R Z5168 u56 56) u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2228 107),(R Z5843 u56 56),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,(R Z7215 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z693 u16 16),Z4552,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1630,Z5284,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6248 u16 16) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3373,(R (R Z7357 u16 16) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1008,(R Z4780 u56 56),Z1008,Z1008⟩,⟨Z1943,Z5482,Z1943,Z1943⟩,⟨Z2667,Z6640,Z2667,Z2667⟩⟩,⟨⟨(R Z295 u78 78),Z3906,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1218,(R Z5073 u78 78),Z1218,Z1218⟩,⟨Z2085,Z5752,Z2085,Z2085⟩,⟨Z2830,(R Z6926 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1492,Z5195,Z1492,Z1492⟩,⟨(R u107 Z2270 107),Z5972,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7250 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z775,Z4596,Z775,Z775⟩,⟨Z1749,Z5316,Z1749,Z1749⟩,⟨(R u49 Z2493 49),(R Z6304 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3451,Z7419,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,Z7472,(R u1 Z9 1)⟩,⟨Z904,Z4675,Z904,Z904⟩,⟨(R u107 Z1818 107),Z5372,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z6396,Z2522,Z2522⟩⟩,⟨⟨Z174,Z3761,Z174,Z174⟩,⟨(R u87 Z1082 87),Z4837,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1987,Z5610,Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6760,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4139 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1305,(R Z5120 u78 78),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5777,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z6982 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4332,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u94 (R Z1566 u78 78) 94),Z5237,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u109 Z2322 109),Z6076,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7307 u16 16),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3560,Z7625,(R u65 Z31 65)⟩,⟨Z933,(R Z4717 u56 56),Z933,Z933⟩,⟨Z1863,(R Z5408 u56 56),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3817,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,Z4875,Z1127,Z1127⟩,⟨Z2021,(R Z5643 u56 56),Z2021,Z2021⟩,⟨Z2770,(R Z6829 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z375 u16 16),(R Z4170 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u94 Z1339 94),(R Z5150 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u43 Z2213 43),Z5816,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2986 124),(R Z7177 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z627 45),Z4513,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1606 87),Z5268,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2338 45),(R Z6186 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3321,(R (R Z7338 u16 16) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R Z7752 u92 92),(R u65 Z64 65)⟩,⟨Z993,(R (R Z4764 u56 56) u78 78),Z993,Z993⟩,⟨Z1890,Z5459,Z1890,Z1890⟩,⟨Z2628,Z6528,Z2628,Z2628⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨(R u87 Z1191 87),(R Z5057 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2060,Z5726,Z2060,Z2060⟩,⟨Z2804,(R Z6905 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R Z402 u88 88),Z4209,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5177 u78 78),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u107 Z2235 107),Z5856,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3121 45),Z7222,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5294 u56 56),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2435,(R Z6264 u16 16),Z2435,Z2435⟩,⟨Z3382,(R Z7375 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z4791,Z1025,Z1025⟩,⟨Z1956,Z5494,Z1956,Z1956⟩,⟨(R u124 Z2672 124),Z6664,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3981,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5079 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2089,Z5756,Z2089,Z2089⟩,⟨Z2867,(R Z6930 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z471 12),Z4235,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u94 Z1497 94),Z5200,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6000,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u94 Z3193 94),Z7274,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4620,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1768,Z5322,Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z6320,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R Z7429 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z7507 u88 88),(R u65 Z19 65)⟩,⟨Z908,(R Z4680 u56 56),Z908,Z908⟩,⟨Z1833,(R Z5378 u56 56),Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z6406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3765,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1095,Z4857,Z1095,Z1095⟩,⟨Z1991,Z5615,Z1991,Z1991⟩,⟨Z2731,(R (R Z6767 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z348,(R Z4147 u78 78),Z348,Z348⟩,⟨Z1311,(R Z5125 u78 78),Z1311,Z1311⟩,⟨Z2177,Z5782,Z2177,Z2177⟩,⟨Z2964,(R Z6999 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4356 u56 56),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z5243 u56 56),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u109 Z2326 109),(R Z6108 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R Z7322 u16 16) u92 92),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R Z7641 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4732,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1875,(R Z5414 u56 56),Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z6466 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z4884,Z1131,Z1131⟩,⟨Z2043,(R Z5649 u56 56),Z2043,Z2043⟩,⟨Z2775,(R Z6840 u92 92),Z2775,Z2775⟩⟩,⟨⟨Z380,(R (R Z4174 u56 56) u78 78),Z380,Z380⟩,⟨(R u94 Z1350 94),(R Z5155 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2218 43),(R Z5824 u56 56),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2992,(R Z7182 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u45 Z634 45),Z4520,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1612 87),Z5272,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2360 109),Z6210,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R (R Z7343 u16 16) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,Z4769,Z1000,Z1000⟩,⟨(R u45 Z1905 45),Z5465,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2652 u60 60),(R Z6560 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z276,Z3878,Z276,Z276⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5063 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2076,(R Z5739 u56 56),Z2076,Z2076⟩,⟨(R u87 Z2817 87),Z6915,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z408 1),Z4214,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1427 12),(R Z5182 u78 78),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2242,(R Z5864 u56 56),Z2242,Z2242⟩,⟨(R u109 Z3141 109),(R (R Z7228 u88 88) u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4572,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5301,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6276 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3412,(R Z7393 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4800,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1965,Z5501,Z1965,Z1965⟩,⟨Z2681,Z6714,Z2681,Z2681⟩⟩,⟨⟨Z315,Z4008,Z315,Z315⟩,⟨(R Z1275 u27 27),(R Z5087 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2094,Z5761,Z2094,Z2094⟩,⟨(R u128 Z2874 128),(R Z6936 u92 92),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z484,Z4246,Z484,Z484⟩,⟨(R u94 Z1501 94),(R Z5204 u56 56),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2309 45),Z6032,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u94 Z3202 94),Z7288,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z828 u76 76),Z4627,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1774,Z5345,Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6332,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,Z7436,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R Z7574 u88 88),(R u65 Z23 65)⟩,⟨Z924,(R Z4696 u56 56),Z924,Z924⟩,⟨Z1849,Z5383,Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z6422,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3794,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1101,Z4861,Z1101,Z1101⟩,⟨Z1995,Z5627,Z1995,Z1995⟩,⟨(R Z2755 u56 56),(R Z6775 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z357,(R Z4156 u78 78),Z357,Z357⟩,⟨Z1321,(R Z5141 u78 78),Z1321,Z1321⟩,⟨Z2201,(R Z5792 u56 56),Z2201,Z2201⟩,⟨Z2971,(R (R Z7056 u16 16) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4444,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1576,Z5259,Z1576,Z1576⟩,⟨(R u45 Z2330 45),(R Z6132 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7328 u16 16),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7680 u88 88),(R u1 Z40 1)⟩,⟨(R u87 Z968 87),(R Z4755 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1880,Z5437,Z1880,Z1880⟩,⟨(R u49 Z2588 49),(R Z6480 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u94 Z1141 94),Z4892,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2048,Z5710,Z2048,Z2048⟩,⟨Z2781,Z6863,Z2781,Z2781⟩⟩,⟨⟨Z386,(R Z4184 u78 78),Z386,Z386⟩,⟨(R Z1357 u92 92),(R Z5164 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2224 43),Z5830,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7191,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4532,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5278,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3351,(R Z7351 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨Z1004,Z4775,Z1004,Z1004⟩,⟨(R u109 Z1930 109),(R Z5469 u56 56),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2661,Z6616,Z2661,Z2661⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5068 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2080,Z5745,Z2080,Z2080⟩,⟨(R u87 Z2822 87),(R Z6921 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1477,(R (R Z5188 u56 56) u78 78),Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z5956,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),(R Z7236 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5306,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,Z6296,Z2483,Z2483⟩,⟨Z3433,Z7406,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3716,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1063 u23 23),Z4808,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1975,Z5508,Z1975,Z1975⟩,⟨(R u49 Z2693 49),Z6729,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z328,Z4031,Z328,Z328⟩,⟨(R Z1280 u27 27),(R Z5096 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2099,Z5766,Z2099,Z2099⟩,⟨(R u128 Z2883 128),Z6960,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4272,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u94 Z1549 94),Z5211,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u109 Z2313 109),Z6044,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),(R (R Z7297 u16 16) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4644,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,Z5350,Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z6344,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7440,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z7448 u92 92),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4668,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),Z5368,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z6380,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3758,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1071 87),Z4833,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1984,Z5607,Z1984,Z1984⟩,⟨(R u113 Z2713 113),Z6753,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4124 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1292 91),(R Z5116 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5772,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4312,Z512,Z512⟩,⟨(R u94 Z1558 94),(R Z5218 u56 56),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u109 Z2319 109),(R Z6064 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7303 u16 16),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3555,(R Z7590 u92 92),(R u65 Z28 65)⟩,⟨Z930,Z4708,Z930,Z930⟩,⟨Z1859,Z5403,Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3811,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1111,Z4867,Z1111,Z1111⟩,⟨Z2017,(R Z5639 u56 56),Z2017,Z2017⟩,⟨Z2763,Z6800,Z2763,Z2763⟩⟩,⟨⟨Z366,(R Z4167 u78 78),Z366,Z366⟩,⟨(R Z1330 u30 30),(R Z5147 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2206,Z5809,Z2206,Z2206⟩,⟨Z2982,(R Z7173 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R u91 Z1599 91),(R Z5264 u56 56),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 Z2335 45),Z6176,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R (R Z7335 u16 16) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7695 u92 92),(R u1 Z45 1)⟩,⟨Z989,(R Z4761 u78 78),Z989,Z989⟩,⟨Z1887,Z5456,Z1887,Z1887⟩,⟨(R u113 Z2614 113),Z6508,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R u87 Z1188 87),(R Z4899 u56 56),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2054,Z5716,Z2054,Z2054⟩,⟨Z2786,Z6897,Z2786,Z2786⟩⟩,⟨⟨Z397,Z4196,Z397,Z397⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5173 u78 78),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u107 Z2230 107),(R Z5849 u56 56),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3108 45),Z7216,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4556,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5286,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6252 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,(R (R Z7358 u16 16) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,Z4782,Z1009,Z1009⟩,⟨Z1949,Z5483,Z1949,Z1949⟩,⟨(R u124 Z2668 124),Z6644,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z296,Z3910,Z296,Z296⟩,⟨(R Z1222 u23 23),(R Z5075 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2086,Z5753,Z2086,Z2086⟩,⟨(R u87 Z2831 87),(R Z6927 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u12 Z460 12),Z4232,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u94 Z1493 94),Z5197,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5978,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7251 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z776,Z4600,Z776,Z776⟩,⟨Z1754,Z5317,Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z6306,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3452,Z7421,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7477,(R u1 Z12 1)⟩,⟨Z905,Z4676,Z905,Z905⟩,⟨(R u107 Z1819 107),Z5373,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R Z6401 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z179,Z3762,Z179,Z179⟩,⟨(R u87 Z1083 87),Z4849,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1988,Z5611,Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z6762,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,(R Z4140 u78 78),Z341,Z341⟩,⟨Z1307,(R Z5121 u78 78),Z1307,Z1307⟩,⟨Z2155,Z5778,Z2155,Z2155⟩,⟨Z2952,Z6988,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z551 107),Z4336,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 Z1567 94),Z5240,(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7308 u16 16) u88 88),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,Z7628,(R u65 Z32 65)⟩,⟨Z934,(R Z4718 u56 56),Z934,Z934⟩,⟨Z1866,Z5410,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z6452 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z4878,Z1128,Z1128⟩,⟨Z2025,Z5645,Z2025,Z2025⟩,⟨Z2772,Z6833,Z2772,Z2772⟩⟩,⟨⟨(R Z377 u16 16),(R Z4171 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u94 Z1340 94),(R Z5151 u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u43 Z2214 43),Z5817,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2987 124),(R (R Z7178 u16 16) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4514,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5269,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2339 45),(R Z6188 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3322,(R (R Z7339 u16 16) u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R Z7757 u92 92),(R u65 Z65 65)⟩,⟨Z994,(R Z4766 u78 78),Z994,Z994⟩,⟨(R u45 Z1892 45),(R Z5460 u56 56),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6540 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z271,Z3875,Z271,Z271⟩,⟨(R u87 Z1192 87),(R Z5058 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2062,(R Z5728 u56 56),Z2062,Z2062⟩,⟨(R (R Z2809 u23 23) u56 56),Z6906,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z403 u88 88),Z4210,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5178 u78 78),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u107 Z2237 107),(R Z5858 u56 56),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3134 109),Z7223,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z738,Z4569,Z738,Z738⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5296,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R Z2456 u64 64),(R Z6269 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3388,(R Z7377 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,Z4794,Z1031,Z1031⟩,⟨Z1959,(R Z5495 u56 56),Z1959,Z1959⟩,⟨Z2673,Z6676,Z2673,Z2673⟩⟩,⟨⟨Z300,Z3983,Z300,Z300⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5083 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2090,(R Z5757 u56 56),Z2090,Z2090⟩,⟨(R u128 Z2868 128),Z6933,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z472 12),Z4236,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u94 Z1498 94),Z5201,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2299 45),Z6006,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u94 Z3197 94) 128),Z7276,(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4624,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1769,(R Z5323 u56 56),Z1769,Z1769⟩,⟨(R u113 Z2506 113),Z6322,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,(R Z7430 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7526 u92 92),(R u65 Z20 65)⟩,⟨Z920,Z4688,Z920,Z920⟩,⟨Z1837,Z5380,Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R Z6410 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3767,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1096,Z4858,Z1096,Z1096⟩,⟨Z1992,Z5616,Z1992,Z1992⟩,⟨Z2734,(R (R Z6769 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z353,(R Z4148 u78 78),Z353,Z353⟩,⟨Z1315,(R Z5126 u78 78),Z1315,Z1315⟩,⟨Z2178,(R Z5784 u56 56),Z2178,Z2178⟩,⟨Z2965,Z7032,Z2965,Z2965⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4368,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5245,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u109 Z2327 109),Z6112,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7325 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R (R Z7647 u88 88) u92 92),(R u1 Z37 1)⟩,⟨(R Z959 u23 23),(R Z4751 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1876,Z5417,Z1876,Z1876⟩,⟨Z2575,(R Z6468 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1138 94),(R Z4885 u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2044,Z5652,Z2044,Z2044⟩,⟨Z2776,(R Z6842 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z381,(R (R Z4175 u56 56) u78 78),Z381,Z381⟩,⟨(R u94 Z1351 94),(R Z5156 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2221 43),Z5826,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2997,(R Z7184 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u109 Z657 109),Z4524,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1613 87),(R Z5273 u56 56),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2361 109),Z6218,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3326,(R Z7345 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,Z4771,Z1001,Z1001⟩,⟨(R u109 Z1918 109),Z5466,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6564 u92 92),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z277,Z3879,Z277,Z277⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5065 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2077,Z5741,Z2077,Z2077⟩,⟨Z2819,(R Z6917 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1430 12),(R (R Z5183 u56 56) u78 78),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2243 43),(R Z5865 u56 56),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),(R Z7231 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4574 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5302,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u128 Z2477 128),(R Z6280 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3417,(R Z7399 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨(R (R Z1041 u88 88) u92 92),Z4802,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1967,Z5502,Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6715 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z318,Z4012,Z318,Z318⟩,⟨(R Z1276 u27 27),(R Z5089 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2095,Z5762,Z2095,Z2095⟩,⟨(R u128 Z2877 128),Z6942,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z495,Z4248,Z495,Z495⟩,⟨Z1518,Z5206,Z1518,Z1518⟩,⟨(R u45 Z2310 45),Z6034,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u94 Z3204 94),(R Z7294 u16 16),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4628,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1775,Z5346,Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z6336,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,Z7437,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3548,(R Z7576 u88 88),(R u65 Z24 65)⟩,⟨Z926,Z4701,Z926,Z926⟩,⟨Z1850,Z5385,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6424,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3795,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1102,Z4862,Z1102,Z1102⟩,⟨Z1996,(R Z5628 u56 56),Z1996,Z1996⟩,⟨(R Z2756 u56 56),(R Z6777 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z359,(R Z4160 u78 78),Z359,Z359⟩,⟨Z1322,(R Z5142 u78 78),Z1322,Z1322⟩,⟨Z2202,Z5795,Z2202,Z2202⟩,⟨(R Z2972 u60 60),(R Z7062 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4448,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1582,Z5260,Z1582,Z1582⟩,⟨(R u45 Z2331 45),Z6148,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7329 u16 16),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7683 u88 88),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),(R Z4757 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1882,(R Z5439 u56 56),Z1882,Z1882⟩,⟨(R u113 Z2602 113),(R Z6484 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,Z3848,Z256,Z256⟩,⟨(R Z1144 u88 88),Z4893,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2049,Z5711,Z2049,Z2049⟩,⟨Z2782,Z6869,Z2782,Z2782⟩⟩,⟨⟨Z388,(R Z4186 u78 78),Z388,Z388⟩,⟨(R u91 Z1397 91),(R Z5165 u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2225 43),Z5831,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7192 u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u109 Z664 109),Z4536,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u91 Z1617 91),Z5280,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,(R (R Z7354 u16 16) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z1005,Z4776,Z1005,Z1005⟩,⟨(R u109 Z1931 109),Z5471,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2662 124),Z6624,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨Z1212,(R (R Z5069 u56 56) u78 78),Z1212,Z1212⟩,⟨Z2081,Z5746,Z2081,Z2081⟩,⟨(R u87 Z2823 87),(R (R Z6922 u16 16) u92 92),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4224,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1489 u30 30),(R (R Z5189 u56 56) u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5960,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u109 Z3151 109),(R Z7238 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z772,Z4586,Z772,Z772⟩,⟨Z1731,(R Z5308 u56 56),Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z6298,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,(R Z7411 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3733,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1064 u23 23),(R Z4809 u56 56),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1976,Z5598,Z1976,Z1976⟩,⟨(R u49 Z2694 49),(R Z6732 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4036 u56 56),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1281 91),(R Z5097 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2100,Z5767,Z2100,Z2100⟩,⟨(R Z2889 u88 88),(R Z6961 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4276,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u94 Z1550 94),Z5212,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u109 Z2314 109),Z6050,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u64 64),(R Z7299 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4648,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,Z5351,Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7441,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R Z7449 u92 92),(R u1 Z6 1)⟩,⟨Z883,Z4672,Z883,Z883⟩,⟨(R u43 Z1792 43),(R Z5369 u56 56),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2520 113),Z6384,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z164,Z3759,Z164,Z164⟩,⟨(R u87 Z1072 87),(R Z4834 u56 56),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1985,Z5608,Z1985,Z1985⟩,⟨(R u113 Z2714 113),(R Z6754 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z335,(R Z4128 u78 78),Z335,Z335⟩,⟨(R u91 Z1293 91),(R Z5117 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5774,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R Z6978 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4320,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u94 Z1560 94),Z5220,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u109 Z2320 109),Z6070,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3292 128),(R Z7304 u16 16),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R Z7593 u92 92),(R u65 Z29 65)⟩,⟨Z931,(R Z4714 u56 56),Z931,Z931⟩,⟨Z1861,(R Z5404 u56 56),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,Z4868,Z1114,Z1114⟩,⟨Z2018,Z5641,Z2018,Z2018⟩,⟨Z2764,Z6812,Z2764,Z2764⟩⟩,⟨⟨Z369,(R Z4168 u78 78),Z369,Z369⟩,⟨(R Z1333 u30 30),(R Z5148 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2210 43),Z5810,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z2984 124),(R Z7175 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 Z622 45),Z4466,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5266,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2336 45),Z6182,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,(R (R Z7336 u16 16) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7721,(R u65 Z62 65)⟩,⟨Z990,(R Z4762 u78 78),Z990,Z990⟩,⟨Z1888,Z5457,Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6520,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R u87 Z1189 87),(R Z4900 u56 56),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2056,Z5719,Z2056,Z2056⟩,⟨Z2787,(R Z6901 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u88 88),Z4202,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R Z5174 u56 56) u78 78),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u107 Z2232 107),(R Z5853 u56 56),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3113 45),(R Z7217 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4560,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5288 u56 56),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6256 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3378,(R (R Z7360 u16 16) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z4786,Z1018,Z1018⟩,⟨Z1953,(R Z5484 u56 56),Z1953,Z1953⟩,⟨(R u124 Z2669 124),Z6648,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3930,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5077 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2087,Z5754,Z2087,Z2087⟩,⟨(R u87 Z2833 87),(R Z6928 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u12 Z463 12),Z4233,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u94 Z1494 94),Z5198,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2273 107),(R Z5984 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3183 u30 30),(R Z7253 u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z811,Z4604,Z811,Z811⟩,⟨Z1755,Z5319,Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6308,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3454,(R Z7423 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,Z7484,(R u1 Z14 1)⟩,⟨Z906,(R Z4677 u56 56),Z906,Z906⟩,⟨(R u107 Z1827 107),Z5376,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R Z6402 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R u87 Z1084 87),Z4853,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1989,Z5612,Z1989,Z1989⟩,⟨(R u113 Z2725 113),(R Z6764 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4145 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1309,(R Z5122 u78 78),Z1309,Z1309⟩,⟨Z2175,(R Z5779 u56 56),Z2175,Z2175⟩,⟨Z2953,Z6990,Z2953,Z2953⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4344,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u94 (R Z1568 u78 78) 94),Z5241,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7320 u16 16) u88 88),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R (R Z7633 u88 88) u92 92),(R u65 Z34 65)⟩,⟨Z936,(R Z4719 u56 56),Z936,Z936⟩,⟨Z1869,Z5411,Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1129 94),(R Z4879 u56 56),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2032,Z5646,Z2032,Z2032⟩,⟨Z2773,Z6835,Z2773,Z2773⟩⟩,⟨⟨(R Z378 u16 16),(R Z4172 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1342,(R Z5152 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2216 43),(R Z5819 u56 56),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2988 124),(R Z7180 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4515,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u91 Z1610 91),Z5270,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2356 109),(R Z6196 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R (R Z7340 u16 16) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7764 u92 92),(R u65 Z66 65)⟩,⟨Z996,(R Z4767 u78 78),Z996,Z996⟩,⟨(R u45 Z1899 45),Z5462,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6552 u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z272,Z3876,Z272,Z272⟩,⟨(R u87 Z1193 87),(R Z5060 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2064,Z5731,Z2064,Z2064⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6907 u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z404 u88 88),Z4211,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1424,(R (R Z5179 u56 56) u78 78),Z1424,Z1424⟩,⟨(R u107 Z2239 107),(R Z5859 u56 56),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3137 109),Z7225,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4570,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5298,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R Z2457 u16 16),(R Z6270 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3395,(R Z7383 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4795 u56 56),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,Z5498,Z1962,Z1962⟩,⟨(R u124 Z2674 124),Z6692,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z307,Z3984,Z307,Z307⟩,⟨Z1254,(R (R Z5084 u56 56) u78 78),Z1254,Z1254⟩,⟨Z2091,Z5759,Z2091,Z2091⟩,⟨Z2869,(R Z6934 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z475 12),(R Z4238 u56 56),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u94 Z1499 94),Z5202,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2300 45),Z6008,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u94 Z3199 94) 128),Z7281,(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4625,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1770,Z5325,Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z6324,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R Z7432 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z7567 u88 88),(R u65 Z21 65)⟩,⟨Z921,Z4692,Z921,Z921⟩,⟨Z1841,Z5381,Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R Z6412 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3773,Z190,Z190⟩,⟨Z1098,Z4859,Z1098,Z1098⟩,⟨Z1993,(R Z5621 u56 56),Z1993,Z1993⟩,⟨Z2742,(R Z6772 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z354,(R Z4150 u78 78),Z354,Z354⟩,⟨Z1316,(R Z5138 u78 78),Z1316,Z1316⟩,⟨Z2195,(R Z5785 u56 56),Z2195,Z2195⟩,⟨(R Z2968 u60 60),Z7049,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4430,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1572,Z5246,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6118,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7326 u16 16),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R (R Z7648 u88 88) u92 92),(R u1 Z38 1)⟩,⟨(R Z960 u27 27),(R Z4752 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1877,Z5433,Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z6472 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1139 94),Z4889,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2046,Z5708,Z2046,Z2046⟩,⟨Z2777,(R Z6846 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z383,(R (R Z4176 u56 56) u78 78),Z383,Z383⟩,⟨(R u94 Z1352 94),(R Z5160 u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2222 43),Z5827,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3011 43),(R Z7186 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4528,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1614,Z5275,Z1614,Z1614⟩,⟨(R u109 Z2363 109),Z6220,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z7347 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,Z4773,Z1002,Z1002⟩,⟨(R u109 Z1924 109),Z5467,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6604,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5066 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2078,Z5742,Z2078,Z2078⟩,⟨(R u87 Z2820 87),(R Z6919 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4217,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5185 u78 78),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2244 43),Z5868,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),(R Z7233 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z752,(R Z4576 u56 56),Z752,Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5303 u56 56),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2480 128),(R Z6284 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3418,Z7400,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z1042,Z4803,Z1042,Z1042⟩,⟨Z1972,(R Z5504 u56 56),Z1972,Z1972⟩,⟨(R u49 Z2687 49),(R Z6721 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z321 u23 23),Z4024,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1278 u27 27),(R Z5091 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2096,Z5763,Z2096,Z2096⟩,⟨Z2878,Z6944,Z2878,Z2878⟩⟩,⟨⟨Z505,Z4252,Z505,Z505⟩,⟨(R u94 Z1546 94),Z5207,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 Z2311 45),Z6036,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,(R (R Z7295 u16 16) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4632,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1776,Z5347,Z1776,Z1776⟩,⟨(R u113 Z2511 113),Z6340,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z7438,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R Z7578 u92 92),(R u65 Z25 65)⟩,⟨Z927,Z4703,Z927,Z927⟩,⟨Z1853,Z5391,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3799,Z194,Z194⟩,⟨Z1105,Z4863,Z1105,Z1105⟩,⟨Z2006,Z5630,Z2006,Z2006⟩,⟨(R Z2757 u56 56),(R Z6781 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z360,(R Z4164 u78 78),Z360,Z360⟩,⟨Z1323,(R Z5143 u78 78),Z1323,Z1323⟩,⟨Z2203,(R Z5798 u56 56),Z2203,Z2203⟩,⟨(R u124 Z2975 124),Z7071,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4452,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1588,Z5261,Z1588,Z1588⟩,⟨(R u45 Z2332 45),Z6156,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7330 u16 16),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R Z7689 u92 92),(R u1 Z42 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4758 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1884,Z5441,Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R Z6486 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z258,Z3849,Z258,Z258⟩,⟨(R u87 Z1185 87),(R Z4894 u56 56),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2050,Z5712,Z2050,Z2050⟩,⟨Z2783,Z6870,Z2783,Z2783⟩⟩,⟨⟨Z390,(R Z4188 u78 78),Z390,Z390⟩,⟨(R u91 Z1398 91),(R Z5166 u78 78),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u107 Z2226 107),(R Z5833 u56 56),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7195,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4540 u56 56),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1618 87),(R Z5281 u56 56),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,(R (R Z7355 u16 16) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,Z4778,Z1006,Z1006⟩,⟨(R u109 Z1936 109),Z5472,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2663 124),Z6632,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨Z1213,(R Z5071 u78 78),Z1213,Z1213⟩,⟨Z2082,(R Z5748 u56 56),Z2082,Z2082⟩,⟨Z2827,(R Z6924 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),Z4228,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1490 u30 30),(R Z5192 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z5966 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3153,Z7244,Z3153,Z3153⟩⟩,⟨⟨Z773,Z4588,Z773,Z773⟩,⟨Z1742,(R Z5309 u56 56),Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z6300,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3437,Z7412,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3735,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1065 u23 23),Z4811,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1979,Z5602,Z1979,Z1979⟩,⟨(R u49 Z2700 49),Z6742,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z330,Z4044,Z330,Z330⟩,⟨(R u91 Z1283 91),(R (R Z5098 u56 56) u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2101,Z5768,Z2101,Z2101⟩,⟨(R u49 Z2895 49),Z6967,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z509 u76 76),Z4280,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u94 Z1552 94),Z5213,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u109 Z2315 109),Z6052,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3236 u64 64),(R Z7300 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,Z5363,Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z6356 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,Z7442,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z7451 u92 92),(R u1 Z8 1)⟩,⟨Z894,Z4673,Z894,Z894⟩,⟨(R u107 Z1815 107),Z5371,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z6388,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z173,Z3760,Z173,Z173⟩,⟨Z1077,Z4836,Z1077,Z1077⟩,⟨Z1986,Z5609,Z1986,Z1986⟩,⟨(R u113 Z2718 113),Z6758,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4138 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1296 91),(R Z5118 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5775 u56 56),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2942 u123 123),(R Z6980 u88 88),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4330,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u94 Z1563 94),Z5236,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u109 Z2321 109),Z6072,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3294 128),(R Z7305 u16 16),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R Z7595 u92 92),(R u65 Z30 65)⟩,⟨Z932,(R Z4716 u56 56),Z932,Z932⟩,⟨Z1862,Z5407,Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z6442,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1126 94),(R Z4872 u56 56),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2020,Z5642,Z2020,Z2020⟩,⟨Z2768,(R Z6823 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z372,(R Z4169 u78 78),Z372,Z372⟩,⟨(R u94 Z1338 94),(R Z5149 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2212 43),(R Z5813 u56 56),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2985 124),(R (R Z7176 u16 16) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u45 Z625 45),Z4468,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u91 Z1604 91),Z5267,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2337 45),Z6184,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,(R (R Z7337 u16 16) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7728,(R u65 Z63 65)⟩,⟨Z991,(R Z4763 u78 78),Z991,Z991⟩,⟨Z1889,Z5458,Z1889,Z1889⟩,⟨(R Z2626 u123 123),Z6526,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z268,Z3873,Z268,Z268⟩,⟨(R u87 Z1190 87),Z4903,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2058,Z5720,Z2058,Z2058⟩,⟨Z2801,Z6904,Z2801,Z2801⟩⟩,⟨⟨Z401,Z4204,Z401,Z401⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5176 u78 78),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u107 Z2234 107),Z5855,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3115 45),Z7220,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4564,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5290,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6262 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3380,(R Z7370 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z4789,Z1019,Z1019⟩,⟨Z1955,Z5492,Z1955,Z1955⟩,⟨(R u124 Z2671 124),Z6656,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3980 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5078 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2088,Z5755,Z2088,Z2088⟩,⟨Z2834,(R Z6929 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z466,Z4234,Z466,Z466⟩,⟨(R u94 Z1495 94),Z5199,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5992 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u128 (R u94 Z3188 94) 128),(R Z7255 u92 92),(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨Z812,Z4616,Z812,Z812⟩,⟨Z1756,Z5321,Z1756,Z1756⟩,⟨(R u49 Z2499 49),(R Z6312 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3455,(R (R Z7424 u88 88) u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R (R Z7502 u88 88) u92 92),(R u1 Z18 1)⟩,⟨Z907,(R Z4679 u56 56),Z907,Z907⟩,⟨(R u107 Z1828 107),Z5377,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z6404 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3764,Z186,Z186⟩,⟨Z1093,(R Z4855 u56 56),Z1093,Z1093⟩,⟨Z1990,(R Z5613 u56 56),Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z6766 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4146 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1310,(R (R Z5123 u56 56) u78 78),Z1310,Z1310⟩,⟨Z2176,Z5781,Z2176,Z2176⟩,⟨Z2963,(R Z6997 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z556 107),Z4348,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5242,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3300 128),(R Z7321 u16 16),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7639 u88 88),Z35⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4720 u56 56),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1870,(R Z5413 u56 56),Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R Z6464 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1130 94),Z4881,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2038,(R Z5648 u56 56),Z2038,Z2038⟩,⟨Z2774,Z6837,Z2774,Z2774⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4173 u56 56) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1343,(R (R Z5153 u56 56) u78 78),Z1343,Z1343⟩,⟨(R u43 Z2217 43),Z5823,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2991,(R Z7181 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u45 Z633 45),Z4516,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u91 Z1611 91),Z5271,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2357 109),Z6208,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3324,(R (R Z7341 u16 16) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,Z4768,Z998,Z998⟩,⟨(R u45 Z1904 45),Z5464,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2651 u56 56),(R Z6556 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z273,Z3877,Z273,Z273⟩,⟨(R u87 Z1194 87),(R Z5062 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2067,Z5738,Z2067,Z2067⟩,⟨Z2816,Z6913,Z2816,Z2816⟩⟩,⟨⟨(R Z405 u88 88),Z4212,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u12 Z1425 12),(R Z5181 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5862,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u109 Z3139 109),(R Z7227 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4571,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1678,(R Z5299 u56 56),Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6272 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3399,(R Z7386 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4798,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1964,(R Z5499 u56 56),Z1964,Z1964⟩,⟨Z2677,Z6696,Z2677,Z2677⟩⟩,⟨⟨Z309,Z4000,Z309,Z309⟩,⟨Z1260,(R Z5086 u78 78),Z1260,Z1260⟩,⟨Z2092,Z5760,Z2092,Z2092⟩,⟨(R u128 Z2871 128),Z6935,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z478,(R Z4240 u56 56),Z478,Z478⟩,⟨(R u94 Z1500 94),Z5203,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2301 45),Z6016,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u94 Z3200 94) 128),Z7283,(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨(R Z827 u78 78),Z4626,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1771,Z5326,Z1771,Z1771⟩,⟨(R u113 Z2508 113),Z6328,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R Z7434 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R (R Z7568 u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z923,(R Z4694 u56 56),Z923,Z923⟩,⟨Z1847,Z5382,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z6420,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3793,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1099,Z4860,Z1099,Z1099⟩,⟨Z1994,Z5626,Z1994,Z1994⟩,⟨Z2754,(R Z6773 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z356,(R Z4152 u78 78),Z356,Z356⟩,⟨Z1317,(R Z5140 u78 78),Z1317,Z1317⟩,⟨Z2199,Z5788,Z2199,Z2199⟩,⟨(R Z2970 u60 60),(R Z7055 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4432,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1575,Z5258,Z1575,Z1575⟩,⟨Z2329,(R Z6124 u88 88),Z2329,Z2329⟩,⟨(R u128 Z3305 128),(R Z7327 u16 16),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3587,(R (R Z7650 u88 88) u92 92),(R u1 Z39 1)⟩,⟨(R u91 (R u87 Z967 87) 91),(R Z4753 u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1879,Z5435,Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R Z6476 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3845,Z244,Z244⟩,⟨Z1140,(R Z4890 u56 56),Z1140,Z1140⟩,⟨Z2047,Z5709,Z2047,Z2047⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨Z384,(R Z4182 u78 78),Z384,Z384⟩,⟨Z1353,(R (R Z5161 u56 56) u78 78),Z1353,Z1353⟩,⟨(R u43 Z2223 43),(R Z5828 u56 56),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),(R Z7190 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z660 109),Z4530,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5276,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R Z2381 u78 78),(R Z6236 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3339,(R Z7349 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,Z4774,Z1003,Z1003⟩,⟨(R u109 Z1925 109),Z5468,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2659 124),Z6612,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5067 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2079,(R Z5743 u56 56),Z2079,Z2079⟩,⟨Z2821,(R (R Z6920 u16 16) u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z437 65),Z4219,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,(R Z5186 u78 78),Z1466,Z1466⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5871 u56 56),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u109 Z3147 109),(R Z7234 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z755,Z4582,Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5305,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2481 128),(R Z6288 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3432,(R Z7401 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3715,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1062,Z4805,Z1062,Z1062⟩,⟨Z1973,(R Z5505 u56 56),Z1973,Z1973⟩,⟨(R u49 Z2688 49),Z6725,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z323 u23 23),Z4029,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1279,(R Z5092 u78 78),Z1279,Z1279⟩,⟨Z2097,(R Z5764 u56 56),Z2097,Z2097⟩,⟨(R u128 Z2880 128),(R Z6959 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4263,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u94 Z1547 94),Z5209,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u45 Z2312 45),(R Z6040 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3232 u64 64),(R Z7296 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4636 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R Z5348 u56 56),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z6342,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,Z7439,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,Z7584,(R u65 Z26 65)⟩,⟨Z928,Z4704,Z928,Z928⟩,⟨Z1856,Z5392,Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z6430,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R Z4864 u56 56),Z1107,Z1107⟩,⟨Z2012,(R Z5634 u56 56),Z2012,Z2012⟩,⟨Z2759,Z6782,Z2759,Z2759⟩⟩,⟨⟨Z363,(R Z4165 u78 78),Z363,Z363⟩,⟨Z1327,(R (R Z5144 u56 56) u78 78),Z1327,Z1327⟩,⟨Z2204,Z5806,Z2204,Z2204⟩,⟨(R u124 Z2976 124),Z7126,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4454 u56 56),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5262,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2333 45),(R Z6172 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3314 128),(R (R Z7332 u16 16) u88 88),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3606,(R Z7690 u92 92),(R u1 Z43 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4759 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1885,Z5442,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z6488 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨(R u87 Z1186 87),Z4896,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2051,(R Z5713 u56 56),Z2051,Z2051⟩,⟨Z2784,Z6871,Z2784,Z2784⟩⟩,⟨⟨Z392,Z4189,Z392,Z392⟩,⟨(R u91 Z1400 91),(R Z5167 u78 78),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2227 107),(R Z5834 u56 56),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),Z7200,(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4548,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1625,Z5283,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6245 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3372,(R (R Z7356 u16 16) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1007,Z4779,Z1007,Z1007⟩,⟨Z1939,Z5476,Z1939,Z1939⟩,⟨(R u124 Z2665 124),Z6636,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3886,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1215,(R Z5072 u78 78),Z1215,Z1215⟩,⟨Z2084,(R Z5749 u56 56),Z2084,Z2084⟩,⟨(R u87 Z2828 87),(R Z6925 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z455,Z4229,Z455,Z455⟩,⟨(R Z1491 u30 30),Z5193,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2269 107),(R Z5968 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3158,Z7246,Z3158,Z3158⟩⟩,⟨⟨Z774,Z4592,Z774,Z774⟩,⟨Z1743,Z5312,Z1743,Z1743⟩,⟨(R u49 Z2492 49),(R Z6301 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3439,(R Z7413 u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3741,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1067,Z4812,Z1067,Z1067⟩,⟨Z1982,Z5603,Z1982,Z1982⟩,⟨(R u113 Z2708 113),(R Z6748 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z4048,Z331,Z331⟩,⟨(R u91 Z1284 91),(R Z5100 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5769,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z6969,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4284,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 Z1554 94),Z5216,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 Z2316 109),(R Z6056 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3239 128),(R Z7301 u16 16),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,Z5365,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z6364 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,(R Z7446 u92 92),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31707 ok31707)
