import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 90068884532267569981440010) (lf 139651802185806) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 747678904554258444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 8707691956389057855526) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 110511187370119) (lf 900799095143464976) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094058517) (lf 1004407181514620964) (lf 4094058517) (lf 4094058517)) (node (lf 132505178579089) (lf 1153025966801928204) (lf 132505178579089) (lf 132505178579089)) (node (lf 17248985273) (lf 9445831937515448074282) (lf 17248985273) (lf 17248985273))) (node (node (lf 14026940553) (lf 900806791724908574) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150619963546) (lf 1062965523690389572) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 9002749779680795328532) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 8560172059089269456956) (lf 3293443) (lf 3293443))) (node (node (lf 120958896783508) (lf 11543740460) (lf 120958896783508) (lf 120958896783508)) (node (lf 46734412161093) (lf 7231871349203642138632) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 6936777502612443775012) (lf 7449927719) (lf 7449927719)) (lf 3178821))) (node (node (node (lf 1597579) (lf 1080971123154092056) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 950363984107126792) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898132676) (lf 1062939679260966924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788341966) (lf 8560226090190170095654) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13624270987) (lf 7527172381168909221904) (lf 13624270987) (lf 13624270987)) (node (lf 12819308723) (lf 1044957720237375526) (lf 12819308723) (lf 12819308723)) (node (lf 102762974726248130400632852) (lf 1099009158747635724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833403) (lf 9002866889763781591090) (lf 8523833403) (lf 8523833403))) (node (node (lf 14295441557) (lf 9371864810638310735902) (lf 14295441557) (lf 14295441557)) (node (lf 12953559213) (lf 1153052360651571310) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 7674647256766074994708) (lf 778271) (lf 778271)) (node (lf 3244303) (lf 9445804925813288452156) (lf 3244303) (lf 3244303))) (node (node (lf 4362330129) (lf 16107044910) (lf 4362330129) (lf 4362330129)) (node (lf 1630279) (lf 8560090965708674318344) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 9002839860469435924516) (lf 132506789404873) (lf 132506789404873)) (lf 3457359))) (node (node (node (lf 13221568645) (lf 878307492936286266) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 116011093688332) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 936842186350477324) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323209296) (lf 6936804527508742930474) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 81604190059559036492267526) (lf 918817891967893528) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362543145) (lf 950360688390766642) (lf 4362543145) (lf 4362543145)) (node (lf 1777875) (lf 9445480641351349747726) (lf 1777875) (lf 1777875)) (node (lf 114852565098911132447113276) (lf 8707709980683172020280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677893641) (lf 12482723880) (lf 1677893641) (lf 1677893641)) (node (lf 140200686117051) (lf 1098953083653816328) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990891) (lf 9445588731040941719572) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 9445669822222513602628) (lf 3326245) (lf 3326245))) (node (node (lf 94569074278532) (lf 109964048269376) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135164195684672269221896) (lf 8560136001704948105224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 9002893903664964468772) (lf 16040943819) (lf 16040943819)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 14228414548) (lf 11208417415) (lf 11208417415)) (node (lf 16107536528) (lf 1071979316391034894) (lf 16107536528) (lf 16107536528)) (node (lf 62127843434513) (lf 1044936275599491084) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175145169) (lf 9445588743135569625130) (lf 16175145169) (lf 16175145169))) (node (node (lf 927828394321764486) (lf 8855355973274968883224) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105016045559979) (lf 950373883201585212) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 8781505941087655018510) (lf 14564368537) (lf 14564368537)) (node (lf 1148555359906676926) (lf 9445669815625443835960) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 972878684850651272) (lf 16107044904) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8657575993) (lf 6567779555349635563528) (lf 8657575993) (lf 8657575993)) (node (lf 7852564517) (lf 8707610890496253411364) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 9445804950002544263272) (lf 3424565) (lf 3424565))) (node (node (lf 57727112241189) (lf 9371864833728054919240) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 9002947931467330224136) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057873101) (lf 6789167522324991524902) (lf 132507057873101) (lf 132507057873101)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578930204834) (lf 16107143280) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928820162629) (lf 1044916484389896204) (lf 59928820162629) (lf 59928820162629)) (node (lf 110621361578709332299202606) (lf 7010609516003201613862) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 684626317392527492) (lf 79173159026704) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7852154901) (lf 1044957720103157796) (lf 7852154901) (lf 7852154901)) (node (lf 1080978823360118928) (lf 1098986069003108364) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248887001) (lf 7674674294856513683506) (lf 17248887001) (lf 17248887001))) (node (node (lf 10134659219) (lf 1144001175226794014) (lf 10134659219) (lf 10134659219)) (node (lf 4362575931) (lf 1044951125986181200) (lf 4362575931) (lf 4362575931)) (node (lf 1663131) (lf 8560036929110215540756) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 9445615774628938547260) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 1144016568389681198) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8781397851398063046664) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 8560090981101837107236) (lf 16040911047) (lf 16040911047)) (lf 3342661))) (node (node (node (lf 1089541) (lf 1597480) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856010252) (lf 1004417075240370184) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097464516) (lf 801731996492808204) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 70926084202605) (lf 8707908129171172032550) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 42334217707533) (lf 112159850332176) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819308695) (lf 950362886877184042) (lf 12819308695) (lf 12819308695)) (node (lf 134705007206549) (lf 8781316789903305113614) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 9002947954557074407474) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 131951999451166) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 666607512983797768) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 6936804515414115024916) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 8707746012778725933118) (lf 3408153) (lf 3408153))) (node (node (lf 319523) (lf 1144046255204073518) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 6936804508817045258248) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 7674692301558441803812) (lf 15638241481) (lf 15638241481)) (lf 3293521))) (node (node (node (lf 882795696851320965) (lf 107214866972730) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 61026049810447) (lf 116011630624780) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 1098971775351734284) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194349) (lf 8781478934883053535274) (lf 16175194349) (lf 16175194349))) (node (node (lf 81605370723245044590043142) (lf 1143997876691861528) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12953526425) (lf 1098994319501459506) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 9445498655749859262478) (lf 1728711) (lf 1728711)) (node (lf 115457138711704186634747998) (lf 8560145035292481929272) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 84122774184073) (lf 12885426216) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 7674485120582419595272) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 9445777882225291624468) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 9003074065242245660740) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 9371864829330008408128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 9445579717244617195528) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 9002947946860493013028) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929))) (node (node (node (lf 22541129293831) (lf 16107724912) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466419) (lf 1153037513016737812) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 1153022668266995724) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 9445615764733333897258) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973581) (lf 10201563160) (lf 1140973581) (lf 1140973581)) (node (lf 103916399648923) (lf 1071979319478042684) (lf 103916399648923) (lf 103916399648923)) (node (lf 761931) (lf 9445669792535699652622) (lf 761931) (lf 761931)) (node (lf 70927023743041) (lf 8781713129760258621496) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1269907) (lf 864785690750468140) (lf 1269907) (lf 1269907)) (node (lf 141300197744829) (lf 7231862342004387381256) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638241477) (lf 6567806592340562624548) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 9445831974898843418734) (lf 3391803) (lf 3391803))) (node (node (lf 31338833158153) (lf 131954818023496) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 9445777875628221857800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057627309) (lf 8560054953404329705510) (lf 132507057627309) (lf 132507057627309)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3277185) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 950349690455752712) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 747687700647411724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058063) (lf 8707709970787567370278) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 900803498022609030) (lf 900799095143514128) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825508373) (lf 1098994318561935396) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 1098992666072973324) (lf 1745107) (lf 1745107)) (node (lf 140753864818904) (lf 9445561725935851864114) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 12013756563) (lf 7527136360068471586846) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860077) (lf 1153044114113036368) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820749) (lf 8560054943508725055508) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 9002947960054632546364) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 1080969471201902638) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111478853765) (lf 7231889363602151653384) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 9445534696641506197540) (lf 1908841) (lf 1908841)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 13087637548) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 1071972718918615048) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 1044926379994693644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 70926084202577) (lf 9445804913718660546598) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9887797121270329483274) (lf 9664692240) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12013854871) (lf 1044951123436044330) (lf 12013854871) (lf 12013854871)) (node (lf 9003002018649834406036) (lf 6789140487533087719438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926889558077) (lf 9445795913116475555890) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10268893319) (lf 11543085096) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956063) (lf 801715503818178568) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 9002839851673342902292) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 9445777905315035807806) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 109963645616186) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 8560117987306438590472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 9002857874867945439268) (lf 7449976939) (lf 7449976939)) (lf 3473749))) (node (node (node (lf 2617368583) (lf 13423108168) (lf 2617368583) (lf 2617368583)) (node (lf 61027123585039) (lf 127558314950668) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125265038) (lf 1044932977064558604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248952559) (lf 7231970447087142141994) (lf 17248952559) (lf 17248952559))) (node (node (lf 113809185431687) (lf 10200924184) (lf 113809185431687) (lf 113809185431687)) (node (lf 1531963) (lf 950362887816708152) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 8781478919489890746382) (lf 1630359) (lf 1630359)) (node (lf 141304358985967) (lf 9445588750832151019576) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 119307280490633) (lf 109959484866600) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019871287689374) (lf 6789068426640514777096) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315726437) (lf 6272640672762163413028) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 8707908152260916215888) (lf 3195179) (lf 3195179))) (node (node (lf 10847144907794660253730) (lf 131954281152576) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 128106595147913) (lf 9445588724443871952904) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930661) (lf 9003056033251550101540) (lf 68727060930661) (lf 68727060930661)) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 17047249022) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550824083) (lf 950352990869733412) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 1044938474622779404) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 9445669807928862441514) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 927828389891735582) (lf 5435957263) (lf 5435957263)) (node (lf 105015911276715) (lf 950367286265937982) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827037) (lf 6125057704176870785044) (lf 1827037) (lf 1827037)) (node (lf 17249067201) (lf 7231979464182001549372) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671579275) (lf 102266124582956) (lf 10671579275) (lf 10671579275)) (node (lf 17248559293) (lf 8781388844198808289288) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 7231889378995314442276) (lf 15906676901) (lf 15906676901)) (lf 3277117)) (node (node (lf 10920724715757726105608) (lf 116561923440716) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663051) (lf 9445804897225986129928) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 6789203551122010554406) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 878288798956634136) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 950360685572194312) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301381) (lf 846766893925957644) (lf 121510062301381) (lf 121510062301381)) (node (lf 9372026984762366017742) (lf 9445588740936546369574) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2885787659) (lf 9371783738148436525072) (lf 2885787659) (lf 2885787659)) (node (lf 7852236837) (lf 950352991003951142) (lf 7852236837) (lf 7852236837)) (node (lf 1744981) (lf 1153049056546455564) (lf 1744981) (lf 1744981)) (node (lf 140753059381432) (lf 9002857882564526833714) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 5704458261) (lf 9371810767442782191646) (lf 5704458261) (lf 5704458261)) (node (lf 8389107757) (lf 1099008065611399276) (lf 8389107757) (lf 8389107757)) (node (lf 1810645) (lf 9445498659048394145812) (lf 1810645) (lf 1810645)) (node (lf 3260685) (lf 9445777904215524180028) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552427150) (lf 1144024264971190318) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7822338331541218279556) (lf 8781415865796572561416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807456308923179341512744) (lf 7674674287159932289060) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457357))) (node (node (node (lf 4630683653) (lf 102259078152238) (lf 4630683653) (lf 4630683653)) (node (lf 15906349229) (lf 122606552645644) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644899552838074382) (lf 801734195516096524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084153425) (lf 8560090984400371990570) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 25840603766799) (lf 6862900447727854010392) (lf 25840603766799) (lf 25840603766799)) (node (lf 101167016493206) (lf 1071972721200316458) (lf 101167016493206) (lf 101167016493206)) (node (lf 729111) (lf 8781388847497343172622) (lf 729111) (lf 729111)) (node (lf 114852675792889672658419804) (lf 7010609525898806263864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671546503) (lf 376872) (lf 10671546503) (lf 10671546503)) (node (lf 69823216607263) (lf 936823494652559368) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925351) (lf 9002857866071852417044) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 9445831948510564352062) (lf 3178789) (lf 3178789))) (node (node (lf 3020234789) (lf 131953878499386) (lf 3020234789) (lf 3020234789)) (node (lf 48933166948361) (lf 9445561702846107680776) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846266603) (lf 8781505953182282924068) (lf 16846266603) (lf 16846266603)) (lf 3490139))) (node (node (node (lf 13355786375) (lf 1080976073842098252) (lf 13355786375) (lf 13355786375)) (node (lf 16174653585) (lf 140752454680588) (lf 16174653585) (lf 16174653585)) (node (lf 62127843434573) (lf 1153019369732063244) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177961) (lf 8781496949281563050026) (lf 16175177961) (lf 16175177961))) (node (node (lf 711647915559436422) (lf 7822320290746845429784) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638576115755) (lf 1098994319904112696) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 8560136005003482988558) (lf 5973385241) (lf 5973385241)) (node (lf 1153061709118554334) (lf 8560226100085774745656) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 972861642219094152) (lf 112158508154920) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592313) (lf 9002677715489687502856) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 7010510435711887654948) (lf 7852630117) (lf 7852630117)) (node (lf 3440941) (lf 9445795929609149972560) (lf 3440941) (lf 3440941))) (node (node (lf 15503515783) (lf 1144019866925105216) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906181) (lf 9445615746041636225032) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 9445795905419894161444) (lf 68726792233005) (lf 68726792233005)) (lf 3260783))) (node (node (node (lf 79791760605869320014209030) (lf 83572547584016) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3825623077) (lf 950360687451242532) (lf 3825623077) (lf 3825623077)) (node (lf 114912858284177) (lf 1153024867290284044) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443547861) (lf 8781713122063677227050) (lf 16443547861) (lf 16443547861))) (node (node (lf 5435957257) (lf 1144001175226744862) (lf 5435957257) (lf 5435957257)) (node (lf 138001260109995) (lf 1153044112905076798) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 6936714443421567451156) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 8781505966376422457404) (lf 3187075) (lf 3187075))) (node (node (lf 12684845205) (lf 112161729380396) (lf 12684845205) (lf 12684845205)) (node (lf 1614019) (lf 6567788562548890320904) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 8781415881189735350308) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408193)) (node (node (lf 90067113590792198824411146) (lf 1144026463994871884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980235) (lf 846754799297871884) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9445534697741017825318) (lf 1957999) (lf 1957999)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 102815948431499) (lf 131955623329876) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 801722100888010764) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567834670) (lf 8781478932684030279718) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84122371432581) (lf 927820693310341136) (lf 84122371432581) (lf 84122371432581)) (node (lf 7852236851) (lf 950367284521107492) (lf 7852236851) (lf 7852236851)) (node (lf 132505178546321) (lf 936856480001851404) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443580633) (lf 6936804531906789441586) (lf 16443580633) (lf 16443580633))) (node (node (lf 114358941237384) (lf 918821190502826014) (lf 114358941237384) (lf 114358941237384)) (node (lf 9224218816401005428890) (lf 1071972722945146948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 9445471637450629873684) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 8707746011679214305340) (lf 3350935) (lf 3350935))) (node (node (lf 14765490330) (lf 139649520484396) (lf 14765490330) (lf 14765490330)) (node (lf 97926681079912863791333380) (lf 7674593206973476683784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 7010564478907416199204) (lf 16040927463) (lf 16040927463)) (lf 3195205))) (node (node (node (lf 1335443) (lf 878296495940796446) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1004407179635572744) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769924) (lf 1071946878649925644) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1144045712696983758) (lf 8707800042780114944038) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476885643) (lf 109960827043856) (lf 11476885643) (lf 11476885643)) (node (lf 12416606375) (lf 1153037514224697382) (lf 12416606375) (lf 12416606375)) (node (lf 119311307415701) (lf 1153052355081388044) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114816755) (lf 9445588747533616136242) (lf 17114816755) (lf 17114816755))) (node (node (lf 117108257235077) (lf 113260301500446) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565801365676) (lf 1153052361456877678) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827023) (lf 8707664924895688933396) (lf 1827023) (lf 1827023)) (node (lf 3260687) (lf 9445831947411052724284) (lf 3260687) (lf 3260687))) (node (node (lf 4362280977) (lf 1015854) (lf 4362280977) (lf 4362280977)) (node (lf 5302198343) (lf 8707664918298619166728) (lf 5302198343) (lf 5302198343)) (node (lf 15638257865) (lf 9445561718239270469668) (lf 15638257865) (lf 15638257865)) (lf 3490127))) (node (node (node (lf 11074183301) (lf 12483584058) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 122608163454988) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 1044928579017981964) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132188991568) (lf 7231952432688632627242) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 81605370651179753903570950) (lf 954846689523728408) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4362543129) (lf 1004403883919212594) (lf 4362543129) (lf 4362543129)) (node (lf 1827033) (lf 6789167509130851991566) (lf 1827033) (lf 1827033)) (node (lf 114852675792886373586534460) (lf 8781496956978144444472) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3825410069) (lf 1144016568389681192) (lf 3825410069) (lf 3825410069)) (node (lf 12953575583) (lf 1152996279987568648) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 8707745989688981749780) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 8707908145663846449220) (lf 3162407) (lf 3162407))) (node (node (lf 125355869642914) (lf 112163071557696) (lf 125355869642914) (lf 125355869642914)) (node (lf 99135754527523827993837576) (lf 8707709954294892953608) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943787) (lf 9445615761434799013924) (lf 16040943787) (lf 16040943787)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (node (lf 131954281644176) (lf 1153037512614084622) (lf 131954281644176) (lf 131954281644176)) (node (lf 62127843418185) (lf 1062950674377408524) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952529) (lf 7674728333653995716650) (lf 17248952529) (lf 17248952529))) (node (node (lf 927828394254614662) (lf 113259898847256) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105016045559963) (lf 1004417078730031164) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777865) (lf 9445588727742406836238) (lf 1777865) (lf 1777865)) (node (lf 2105473) (lf 8707908139066776682552) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 1015848) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 6789140484234552836104) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 8781397866791225835556) (lf 6778560549) (lf 6778560549)) (node (lf 3473717) (lf 9445831971600308535400) (lf 3473717) (lf 3473717))) (node (node (lf 31338833174537) (lf 113263120072776) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 9445669789237164769288) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 6936741474914936373286) (lf 132507057873069) (lf 132507057873069)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 139654083887216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388872717) (lf 1062930883167813644) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 7231970444888118886438) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379382255801213173892) (lf 1143993478645350416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094107685) (lf 1062965521542905892) (lf 4094107685) (lf 4094107685)) (node (lf 1080978823360086160) (lf 1153029265336860684) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17248886969) (lf 8707691962986127622194) (lf 17248886969) (lf 17248886969))) (node (node (lf 10403094675) (lf 7084387480700872769566) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 1062965524495695952) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 6567806583544469602324) (lf 2056347) (lf 2056347)) (node (lf 3211529) (lf 8560226102284798001212) (lf 3211529) (lf 3211529))) (node (node (lf 4228112399) (lf 918839882200645678) (lf 4228112399) (lf 4228112399)) (node (lf 125907840344261) (lf 9445480638052814864392) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 8707664933691781955620) (lf 16040911015) (lf 16040911015)) (lf 3375433))) (node (node (node (lf 872488965) (lf 131954482479144) (lf 872488965) (lf 872488965)) (node (lf 11611234469) (lf 1044951121154342920) (lf 11611234469) (lf 11611234469)) (node (lf 1062970472298815684) (lf 828753594659684364) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856946257) (lf 8781695105466144456742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887652990688889487364) (lf 113259361976336) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416508055) (lf 950363986388828202) (lf 12416508055) (lf 12416508055)) (node (lf 134704470204565) (lf 6125057700878335901710) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 9445669812326908952626) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080579607) (lf 10604216350) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956091) (lf 738665108095467528) (lf 69823350956091) (lf 69823350956091)) (node (lf 876647) (lf 7010591491709087449108) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 8560226103384309628990) (lf 3490073) (lf 3490073))) (node (node (lf 352291) (lf 105565599039546) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 7010591485112017682440) (lf 15503843527) (lf 15503843527)) (node (lf 16175145161) (lf 8560136017098110894116) (lf 16175145161) (lf 16175145161)) (lf 3375445))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 116012436029452) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 1153014971685486604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363561) (lf 9002839863767970807850) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87420906365067) (lf 94568200896536) (lf 87420906365067) (lf 87420906365067)) (node (lf 1581241) (lf 1099000916571226162) (lf 1581241) (lf 1581241)) (node (lf 1728663) (lf 9002812826777043746830) (lf 1728663) (lf 1728663)) (node (lf 115457138711704186634616894) (lf 8707718987882426777656) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101715094462613) (lf 927851479636181032) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325179) (lf 6051198663690790535176) (lf 17114325179) (lf 17114325179)) (node (lf 1597603) (lf 9003074038853966594068) (lf 1597603) (lf 1597603)) (node (lf 3326247) (lf 9445795923012080205892) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 113262583201856) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 7231979435594699227144) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 9445669804630327558180) (lf 1941613) (lf 1941613)) (lf 3342697))) (node (node (node (lf 22541666230281) (lf 1335420) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959840787) (lf 1153044110086504468) (lf 3959840787) (lf 3959840787)) (node (lf 101553901283135817486237712) (lf 855787287454646284) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443662515) (lf 8560226092389193351210) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 139648178307096) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001394393267) (lf 1153024867290472508) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007709) (lf 9445777878926756741134) (lf 1007709) (lf 1007709)) (node (lf 70926889525313) (lf 9003074058645175894072) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1269899) (lf 918828887084220460) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 7674584199774221926408) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 6789167521225479897124) (lf 15638241445) (lf 15638241445)) (lf 3506491)) (node (node (lf 57728185999397) (lf 13422788680) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 8781713103371979554824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307497500845) (lf 8707628905994274553894) (lf 130307497500845) (lf 130307497500845)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 878288798419763216) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 1004392885984198664) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 765702099425329164) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735759) (lf 8781496947082539794470) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 900803498022609028) (lf 918813493921431568) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7852204069) (lf 1099000915631702052) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 1153035862406725644) (lf 1728707) (lf 1728707)) (node (lf 140753864818872) (lf 7010609522600271380530) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7748434236364146507923) (lf 105563719991326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 1062977070374420584) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 8707628896098669903892) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 9445669817824467091516) (lf 3178765) (lf 3178765))) (node (node (lf 999886538786652302) (lf 1144019866924613678) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 7674611221371986198536) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 6936804524210208047140) (lf 62129453998121) (lf 62129453998121)) (lf 3490121))) (node (node (node (lf 2483134469) (lf 1080971124496269356) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884139) (lf 1153037512211431432) (lf 130304812884139) (lf 130304812884139)) (node (lf 100948774286038799349235726) (lf 1062940778772611084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084186217) (lf 9445831935316424818726) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887797121270128132100) (lf 139647641436176) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819161239) (lf 1044957720505810986) (lf 12819161239) (lf 12819161239)) (node (lf 9002984002601856041108) (lf 6936714440123032567822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926889492541) (lf 9003083062545895768114) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1253527) (lf 102258474074152) (lf 1253527) (lf 1253527)) (node (lf 34638576082975) (lf 828737101985054728) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 9445561709443177447444) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 9003074061943710777406) (lf 3473695) (lf 3473695))) (node (node (lf 1400995) (lf 112162668904506) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 8707691939896383438856) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 9445579732637779984420) (lf 7315742763) (lf 7315742763)) (lf 3490133))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 129756532932620) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 1062947375842476044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194321) (lf 7674692304856976687146) (lf 16175194321) (lf 16175194321))) (node (node (lf 113810124972175) (lf 102264782405656) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638710399027) (lf 1004407182856798264) (lf 34638710399027) (lf 34638710399027)) (node (lf 999917878626533526) (lf 7010609502809062080526) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 141304358985919) (lf 8707746009480191049784) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 119309428007061) (lf 1144024264971190312) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 7674512142180183867400) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 6567788577942053109796) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 9003056057440805912656) (lf 3244331) (lf 3244331))) (node (node (lf 88859811084653856798556166) (lf 12885917760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013061) (lf 7674728314962298044424) (lf 119311039013061) (lf 119311039013061)) (node (lf 68727060930637) (lf 9445777891021384646692) (lf 68727060930637) (lf 68727060930637)) (lf 3342701))) (node (node (node (lf 79790579942186610048679940) (lf 131954482577520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16308986035) (lf 1004396186398179364) (lf 16308986035) (lf 16308986035)) (node (lf 132505178595533) (lf 1062952873400696844) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389566579) (lf 8707908131370195288106) (lf 8389566579) (lf 8389566579))) (node (node (lf 1140957193) (lf 954849988058611742) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 1044957721847988286) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 6272631656766815633428) (lf 1810643) (lf 1810643)) (node (lf 17248952513) (lf 7674701321951836094524) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550660251) (lf 105564659515436) (lf 12550660251) (lf 12550660251)) (node (lf 17248559289) (lf 9002749773083725561864) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 7674611236765148987428) (lf 16443547845) (lf 16443547845)) (lf 3162431)) (node (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 9445831918823750402056) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218401956012) (lf 7674647266661679644710) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 878296495538143256) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 1004403881100640264) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323589) (lf 855774093314916364) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374758) (lf 8560172046994641551398) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2885804043) (lf 7379562399781945344016) (lf 2885804043) (lf 2885804043)) (node (lf 7852236821) (lf 950362886608748582) (lf 7852236821) (lf 7852236821)) (node (lf 64327135043605) (lf 1071986461069115404) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 9445579740334361378866) (lf 2056315) (lf 2056315))) (node (node (lf 10268876947) (lf 109961766567966) (lf 10268876947) (lf 10268876947)) (node (lf 11658900736126696767532) (lf 1099008066416705644) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1810637) (lf 6789203541226405904404) (lf 1810637) (lf 1810637)) (node (lf 3293453) (lf 8781713131959281877052) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140077751713934) (lf 13690830894) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 9445498652451324379144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960348811304) (lf 8560118002699601379364) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 112163272884270) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 116009617113100) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300615) (lf 828755793682972684) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991999184976) (lf 8707664936990316838954) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 43432789811215) (lf 86871619387416) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465954029718) (lf 1098994318964588586) (lf 104465954029718) (lf 104465954029718)) (node (lf 974931) (lf 9002749776382260445198) (lf 974931) (lf 974931)) (node (lf 114852675792889672658419772) (lf 7231970454783723536440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1302679) (lf 131948911902760) (lf 1302679) (lf 1302679)) (node (lf 11732417495893935505438) (lf 1044909887320064008) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1990887) (lf 9445579723841686962196) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 8560226106682844512324) (lf 3195173) (lf 3195173))) (node (node (lf 2751766533) (lf 12483264570) (lf 2751766533) (lf 2751766533)) (node (lf 57729259970569) (lf 7010609499510527197192) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 9002866882067200196644) (lf 15906726091) (lf 15906726091)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 112163273277516) (lf 10134610055) (lf 10134610055)) (node (lf 16174817425) (lf 1004392886386851854) (lf 16174817425) (lf 16174817425)) (node (lf 44535523155985) (lf 846777889042399244) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248952557) (lf 9445579735936314867754) (lf 17248952557) (lf 17248952557))) (node (node (lf 7600770206283894702214) (lf 109961363914776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 94905178124558541550665754) (lf 1099000916973879352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 8707709957593427836942) (lf 5973286937) (lf 5973286937)) (node (lf 1153061709118423230) (lf 8707800052675719594040) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 972878684850667668) (lf 13825065000) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8657575999) (lf 9445399573259522048008) (lf 8657575999) (lf 8657575999)) (node (lf 7315693637) (lf 7231871364596804927524) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 9445804936808404729936) (lf 3457325) (lf 3457325))) (node (node (lf 126455045701766) (lf 112163608428616) (lf 126455045701766) (lf 126455045701766)) (node (lf 119310502109321) (lf 8560226073697495678984) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824881924623630630956) (lf 9003083054849314373668) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3285391))) (node (node (node (lf 79791760605869320014209028) (lf 86871082516496) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3825623061) (lf 1004403882979688484) (lf 3825623061) (lf 3825623061)) (node (lf 132505178595473) (lf 936853181466918924) (lf 132505178595473) (lf 132505178595473)) (node (lf 134706416615636) (lf 9003074050948594499626) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9731956873) (lf 94568603549726) (lf 9731956873) (lf 9731956873)) (node (lf 7010609527555859234970) (lf 950373883738456132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 7010501419716539875348) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 9002866895261339729980) (lf 3219847) (lf 3219847))) (node (node (lf 14832607381) (lf 113261241024556) (lf 14832607381) (lf 14832607381)) (node (lf 1630403) (lf 6789149491433807593480) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9002776810074652622884) (lf 1892455) (lf 1892455)) (lf 3473729)) (node (node (lf 90068884532267570048622626) (lf 116562057658446) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15772278987) (lf 1062927584632881164) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 6936804525309719674918) (lf 69826572574799) (lf 69826572574799)) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 129205167038635) (lf 14228095060) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 828743699054886924) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 9002839861568947552294) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 110510650499205) (lf 9664004112) (lf 110510650499205) (lf 110510650499205)) (node (lf 3422855189) (lf 950373881590972452) (lf 3422855189) (lf 3422855189)) (node (lf 1080978823360118984) (lf 1044942872669356044) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443580601) (lf 7010591508201761865778) (lf 16443580601) (lf 16443580601))) (node (node (lf 1204243) (lf 927828389891784734) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 1098994320709419076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 6789149498030877360148) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 8781532987974186729532) (lf 3514795) (lf 3514795))) (node (node (lf 120958896783508) (lf 864793387331960878) (lf 120958896783508) (lf 120958896783508)) (node (lf 97926681115941660810297348) (lf 8560036922513145774088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 7231925407792333471780) (lf 15638257863) (lf 15638257863)) (lf 3227973))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 950367282642059272) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062963875027697860) (lf 1098968476816801804) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974385) (lf 9002947947960004640806) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 9371846788543219826704) (lf 13624500363) (lf 13624500363)) (node (lf 12416606359) (lf 950357389318963242) (lf 12416606359) (lf 12416606359)) (node (lf 134704738771093) (lf 1153055653616320524) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114816747) (lf 8707746006181656166450) (lf 17114816747) (lf 17114816747))) (node (node (lf 14295408773) (lf 8855364983772758523934) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1153055659186454644) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 9002812830075578630164) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 7674728344649111994430) (lf 3293455) (lf 3293455))) (node (node (lf 1297071879068254224) (lf 17046683694) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 13893181639) (lf 9002812823478508863496) (lf 13893181639) (lf 13893181639)) (node (lf 16175145189) (lf 7010609514903689986084) (lf 16175145189) (lf 16175145189)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 13087752250) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743823) (lf 116011227922444) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717255) (lf 1062942977795899404) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 8560118005998136262698) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81605370723237347941498886) (lf 10200875032) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3825541145) (lf 950367285460631602) (lf 3825541145) (lf 3825541145)) (node (lf 1777863) (lf 6936741461720796839950) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 9002857885863061717048) (lf 2089087) (lf 2089087))) (node (node (lf 3825410057) (lf 900825483422728232) (lf 3825410057) (lf 3825410057)) (node (lf 17114341567) (lf 6789041405042750504968) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 9002947938064399990804) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 9445777908613570691140) (lf 3211559) (lf 3211559))) (node (node (lf 1026915284114751620) (lf 8855355995265201438784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877768) (lf 8781496930589865377800) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 8560226089090658467876) (lf 16846250155) (lf 16846250155)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107700368) (lf 950352989795991572) (lf 16107700368) (lf 16107700368)) (node (lf 44535388905489) (lf 1071957873766367244) (lf 44535388905489) (lf 44535388905489)) (node (lf 9445818464107210014928) (lf 8707746001783609655338) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1187857) (lf 116558433779736) (lf 1187857) (lf 1187857)) (node (lf 138001528627387) (lf 1062965523153518652) (lf 138001528627387) (lf 138001528627387)) (node (lf 14564270233) (lf 9445615749340171108366) (lf 14564270233) (lf 14564270233)) (node (lf 70927023841393) (lf 8781695115361749106744) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3959676955) (lf 17046683688) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421881) (lf 6936714436824497684488) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906709733) (lf 9002758795676143108132) (lf 15906709733) (lf 15906709733)) (node (lf 3522869) (lf 9445804952201567518828) (lf 3522869) (lf 3522869))) (node (node (lf 57728185999399) (lf 116561655005256) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 8707908112678497615880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307900154029) (lf 7231889380094826070054) (lf 130307900154029) (lf 130307900154029)) (lf 3441009)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 17046683772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 1098959680723648524) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090831) (lf 7674692302657953431590) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 900799099506311300) (lf 94567664025616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4094107669) (lf 1062972118612672548) (lf 4094107669) (lf 4094107669)) (node (lf 1080978823225868432) (lf 1044949469739221004) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17248755897) (lf 8781478939281100046386) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013707411) (lf 102265185058846) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 1071972723750453328) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956932425629850) (lf 6789167512429386874900) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 8707800054874742849596) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572064459407374) (lf 927847081589604398) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 112713432342661) (lf 6789167505832317108232) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 8781451909986754379812) (lf 15503777959) (lf 15503777959)) (lf 3408201))) (node (node (node (lf 2483101701) (lf 918841537910636588) (lf 2483101701) (lf 2483101701)) (node (lf 12684992683) (lf 1044957718224109576) (lf 12684992683) (lf 12684992683)) (node (lf 1695823) (lf 846767993437601804) (lf 1695823) (lf 1695823)) (node (lf 70926084202601) (lf 9445777892120896274470) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9887797105876965343236) (lf 116557896908816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819259559) (lf 950367284923760682) (lf 12819259559) (lf 12819259559)) (node (lf 9003002018649834406084) (lf 6272631653468280750094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144052310303654074) (lf 9003056040948131495986) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10268893331) (lf 139648580960286) (lf 10268893331) (lf 10268893331)) (node (lf 35738356146207) (lf 747672307484426248) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 7674674278363839266836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 8707800055974254477374) (lf 3522841) (lf 3522841))) (node (node (lf 417827) (lf 864793391358541882) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 7231952413996934955016) (lf 13893165191) (lf 13893165191)) (node (lf 1080992019110461640) (lf 8707709969688055742500) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 12885450816) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585063) (lf 122609505796108) (lf 61027123585063) (lf 61027123585063)) (node (lf 8191291231262545068174) (lf 828760191729549324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 9445561721537805353002) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113809185431691) (lf 900803493190025240) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515673) (lf 1153037515030003762) (lf 1515673) (lf 1515673)) (node (lf 1827015) (lf 6936804512115580141582) (lf 1827015) (lf 1827015)) (node (lf 115457138711704186097745982) (lf 8781505964177399201848) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101715094462601) (lf 954873077803057192) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551866527) (lf 6124985639985762959368) (lf 140200551866527) (lf 140200551866527)) (node (lf 8929278100447367282850) (lf 9445795896623801139220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 9445804930211334963268) (lf 3457321) (lf 3457321))) (node (node (lf 25841275035655) (lf 8855365002464456196160) (lf 25841275035655) (lf 25841275035655)) (node (lf 110514274869385) (lf 7674701293364533772296) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930667) (lf 8707908128071660404772) (lf 68727060930667) (lf 68727060930667)) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 1597564) (lf 40133852274697) (lf 40133852274697)) (node (lf 7718002739) (lf 950350791846445092) (lf 7718002739) (lf 7718002739)) (node (lf 12396716465226540220432) (lf 882808885621522444) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846315699) (lf 8707800044979138199594) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973577) (lf 86864505929758) (lf 1140973577) (lf 1140973577)) (node (lf 103916399583387) (lf 1153037515701092412) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007691) (lf 9445795893325266255886) (lf 1007691) (lf 1007691)) (node (lf 1729453183866896448) (lf 9445795916415010439224) (lf 1729453183866896448) (lf 1729453183866896448))) (node (node (lf 1532059) (lf 11543101484) (lf 1532059) (lf 1532059)) (node (lf 17248559295) (lf 8560027915313891016712) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 6936741473815424745508) (lf 16443613413) (lf 16443613413)) (lf 3522875)) (node (node (lf 57727112224777) (lf 139651399532616) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 9003074032256896827400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152652) (lf 8781415882289246978086) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 1004393985495842824) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 801730896981164044) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485263) (lf 9445579733737291612198) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1138699) (lf 9664053264) (lf 1138699) (lf 1138699)) (node (lf 7852204053) (lf 1153037514090479652) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 1062977062656868364) (lf 1990867) (lf 1990867)) (node (lf 140753864687800) (lf 8707709977384637136946) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1220629) (lf 8855301933377975222302) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 1153049062116687976) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 8781415872393642328084) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 8707908141265799938108) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 927851479636181038) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 8560054936911655288840) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 7010591500505180471332) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375437))) (node (node (node (lf 4630618117) (lf 107213927448620) (lf 4630618117) (lf 4630618117)) (node (lf 12684992677) (lf 1153044109281198088) (lf 12684992677) (lf 12684992677)) (node (lf 100949364644900102929465358) (lf 1098969576328445964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 6789203553321033809962) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797121270329483268) (lf 1143993478646038544) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 104465954128038) (lf 1062965521945559082) (lf 104465954128038) (lf 104465954128038)) (node (lf 9003002017000365523092) (lf 8560027918612425900046) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926889361469) (lf 9445804920315730313266) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10671546515) (lf 109955994992680) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705583) (lf 846751500762972168) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 7010609506107596963860) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 9445795919713545322558) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 113262180548666) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 8781478916191355863048) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 8560145024297365651492) (lf 7449960491) (lf 7449960491)) (lf 3539285))) (node (node (node (lf 10134560903) (lf 13691543628) (lf 10134560903) (lf 10134560903)) (node (lf 12953428113) (lf 129757338238988) (lf 12953428113) (lf 12953428113)) (node (lf 1712209) (lf 1071954575231434764) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 8560136020396645777450) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113810124955787) (lf 105563317338136) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638710399019) (lf 950373882933149752) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 7231970431693979353102) (lf 1777753) (lf 1777753)) (node (lf 141304358887615) (lf 9002893914660080746552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 119309428007049) (lf 13690830888) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592317) (lf 8559955857719852957704) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 6789149506826970382372) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 9445777915210640457808) (lf 3309867) (lf 3309867))) (node (node (lf 10847144904496058220550) (lf 139650862661696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035269) (lf 8560172030501967134728) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 8781713118765142343716) (lf 68727060930605) (lf 68727060930605)) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 684626311284719632) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1089973376418857106) (lf 950357388916310052) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858316945) (lf 1071960072789655564) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566549) (lf 9003056036550084984874) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361882121) (lf 10603528222) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001528610987) (lf 1062965523287736382) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 6567779561946705330196) (lf 1810635) (lf 1810635)) (node (lf 141304291786944) (lf 8560145037491505184828) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 12550627475) (lf 7527172396562072010796) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151800) (lf 9445471630853560107016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 8560054952304818077732) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 32438747504683) (lf 13691224140) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893214411) (lf 738668406630367244) (lf 13893214411) (lf 13893214411)) (node (lf 1067481769849749676) (lf 8560090982201348735014) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 950362884595482632) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960662733) (lf 936838887815544844) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080995317913796814) (lf 8707745999584586399782) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403045515) (lf 105562780467216) (lf 10403045515) (lf 10403045515)) (node (lf 7852040213) (lf 1004407181648838694) (lf 7852040213) (lf 7852040213)) (node (lf 102762974726248130400632900) (lf 1099008059235991564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523849851) (lf 8707718984583891894322) (lf 8523849851) (lf 8523849851))) (node (node (lf 14295408787) (lf 9371846796239801221150) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 1153051261139943532) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 6936777493816350752788) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 9003074060844199149628) (lf 3326221) (lf 3326221))) (node (node (lf 2080579601) (lf 13825065006) (lf 2080579601) (lf 2080579601)) (node (lf 8412670170696942895236) (lf 6789203534629336137736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960214593576) (lf 8707691955289546227748) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408207))) (node (node (node (lf 10000343173) (lf 1335342) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 116009885581324) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405666967755) (lf 846770192460890124) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323242088) (lf 9002812842170206535722) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 43433863553039) (lf 83565971046424) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465551376534) (lf 1153037514493132842) (lf 104465551376534) (lf 104465551376534)) (node (lf 974919) (lf 9445471634152094990350) (lf 974919) (lf 974919)) (node (lf 114852675792889672658288700) (lf 7674692312553558081592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237127) (lf 8321876008) (lf 1237127) (lf 1237127)) (node (lf 12953575611) (lf 1062924286097981448) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 8707718968091217477652) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 8707800059272789360708) (lf 3227941) (lf 3227941))) (node (node (lf 6778331173) (lf 139650460008506) (lf 6778331173) (lf 6778331173)) (node (lf 57729796874249) (lf 7231970428395444469768) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 9445588739837034741796) (lf 15906726059) (lf 15906726059)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (node (lf 12886311056) (lf 950352989393338382) (lf 12886311056) (lf 12886311056)) (node (lf 62127843434569) (lf 882806686598234124) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177937) (lf 8707718980185845383210) (lf 16175177937) (lf 16175177937))) (node (node (lf 927820697673220230) (lf 9371846792941266337816) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 94905178124558541550600218) (lf 1153044112502423608) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 8781496933888400261134) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 8781587028970692018232) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7969822186296669536392) (lf 1080977167783411752) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575929) (lf 6125057697579801018376) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 7674593222366639472676) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 9445831958406169002064) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174565) (lf 8855355999663247949896) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 8707800026287440527368) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 9445804912619148918820) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309935))) (node (node (node (lf 84122371432583) (lf 79167924535312) (lf 84122371432583) (lf 84122371432583)) (node (lf 7852204083) (lf 950362886474530852) (lf 7852204083) (lf 7852204083)) (node (lf 132505178579145) (lf 1062953972912341004) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248985321) (lf 9445795908718429044778) (lf 17248985321) (lf 17248985321))) (node (node (lf 114908697059465) (lf 837756396002197534) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227824150620029098) (lf 1044951125180874820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 7674584206371291693076) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 9445588753031174275132) (lf 3227907) (lf 3227907))) (node (node (lf 12617728148) (lf 116559775957036) (lf 12617728148) (lf 12617728148)) (node (lf 1663171) (lf 6936723444023752441864) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 9445498667844487168036) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 90068884478223274941366282) (lf 131955220676686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197963) (lf 1152999578522468364) (lf 13893197963) (lf 13893197963)) (node (lf 69826572574767) (lf 7010591501604692099110) (lf 69826572574767) (lf 69826572574767)) (lf 3473789))))) (node (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 837764100167843978) (lf 139652204838996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 882786895388639244) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567638062) (lf 9445561719338782097446) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 110511187435657) (lf 1080943082922639376) (lf 110511187435657) (lf 110511187435657)) (node (lf 7852154917) (lf 1004417077119418404) (lf 7852154917) (lf 7852154917)) (node (lf 941365585509941392) (lf 1062957271447273484) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443449529) (lf 7231952437086679138354) (lf 16443449529) (lf 16443449529))) (node (node (lf 3422724115) (lf 10603577374) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 1153037516237963332) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 7674593213570546450452) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 9002893916859104002108) (lf 3547567) (lf 3547567))) (node (node (lf 14765490324) (lf 12482723886) (lf 14765490324) (lf 14765490324)) (node (lf 97926681115943859833552900) (lf 8707610875103090622472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 7674647265562168016932) (lf 15638257831) (lf 15638257831)) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 950373879711924232) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472298815690) (lf 1153011673150554124) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129856946281) (lf 9445669805729839185958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 909820593553129611) (lf 7600977371862391160848) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12819308711) (lf 950360687853895722) (lf 12819308711) (lf 12819308711)) (node (lf 121510330671253) (lf 6051198666989325418510) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816699) (lf 9445615769131380408370) (lf 17114816699) (lf 17114816699))) (node (node (lf 954846693886673028) (lf 116558836432926) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244527) (lf 1153055659991761012) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826975) (lf 9445534687845413175316) (lf 1826975) (lf 1826975)) (node (lf 3326223) (lf 8560172060188781084734) (lf 3326223) (lf 3326223))) (node (node (lf 303139) (lf 131949717749806) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 9445534681248343408648) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388489) (lf 7231970443788607258660) (lf 132506789388489) (lf 132506789388489)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 102265521143866) (lf 13221798021) (lf 13221798021)) (node (lf 61027123585067) (lf 122608297689100) (lf 61027123585067) (lf 61027123585067)) (node (lf 113813078204559) (lf 1071950177184858124) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107217) (lf 8707691958588081111082) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81605370723245044590043146) (lf 83571205537816) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 35737953443865) (lf 1062972119552196658) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 8781415869095107444750) (lf 1777815) (lf 1777815)) (node (lf 70927023726655) (lf 9445579743632896262200) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 84628054252196339615170568) (lf 918839882200645672) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140200686117023) (lf 6936615357632695353352) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990851) (lf 9445669795834234535956) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 8781713136357328388164) (lf 3227943) (lf 3227943))) (node (node (lf 125355399856260) (lf 918839885421969472) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135754527527676485861384) (lf 9002857859474782650376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 8707800041680603316260) (lf 15772246187) (lf 15772246187)) (lf 3228009))) (node (node (node (lf 1122313) (lf 16107462768) (lf 1122313) (lf 1122313)) (node (lf 131954281644176) (lf 950367283447365652) (lf 131954281644176) (lf 131954281644176)) (node (lf 62127843418129) (lf 1098979471933243404) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852679219) (lf 9002893906963499352106) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 131951596797976) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399648939) (lf 1062972120223285308) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777817) (lf 8707800029585975410702) (lf 1777817) (lf 1777817)) (node (lf 70927023841345) (lf 9445777902016500924472) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1302683) (lf 139646433460264) (lf 1302683) (lf 1302683)) (node (lf 12953575613) (lf 7010501413119470108680) (lf 12953575613) (lf 12953575613)) (node (lf 16443580645) (lf 9445480653445977653284) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 9445831973799331790956) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241161) (lf 954873080487510088) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 8781695088973470040072) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823949) (lf 7674611237864660615206) (lf 132507057823949) (lf 132507057823949)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 116007603634184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 1153002877057400844) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 8560136018197622521894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 900803497552822404) (lf 837748699420803088) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7852236857) (lf 1071979317867429924) (lf 7852236857) (lf 7852236857)) (node (lf 696403) (lf 1062963868517138444) (lf 696403) (lf 696403)) (node (lf 15638143161) (lf 9002839868166017318962) (lf 15638143161) (lf 15638143161))) (node (node (lf 12013723795) (lf 9371783745845017919518) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 1153037517043269712) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 7231889370199221420052) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 8781587031169715273788) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031887) (lf 12885426222) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 6936741458422261956616) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166769830) (lf 9002812838871671652388) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3424585))) (node (node (node (lf 4630585349) (lf 11544059948) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 1062965519663857672) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 936839987327189004) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913489) (lf 9445795906519405789222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017446539126980612) (lf 131951059927056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819259543) (lf 950373881993625642) (lf 12819259543) (lf 12819259543)) (node (lf 8117540287063797563540) (lf 6567779558648170446862) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926889558125) (lf 9003074055346641010738) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10671562903) (lf 864785690750451752) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956079) (lf 765686706262343688) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 8707691946493453205524) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 9445669818923978719294) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 9371810782835944980538) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 7674674271766769500168) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 8781496945983028166692) (lf 1925227) (lf 1925227)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 127557509644300) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 882803388063301644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194345) (lf 7010609518202224869418) (lf 16175194345) (lf 16175194345))) (node (node (lf 87420906365063) (lf 918817891967942680) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526425) (lf 1153044112099770418) (lf 12953526425) (lf 12953526425)) (node (lf 1826967) (lf 8560117990604973473806) (lf 1826967) (lf 1826967)) (node (lf 115457138711701987074490430) (lf 9002866893062316474424) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 101715094446217) (lf 13422362664) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 6567707497755597504520) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 9445831925420820168724) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 9445831951809099235396) (lf 3162411) (lf 3162411))) (node (node (lf 56628003282983) (lf 116561118134336) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107132035271) (lf 8560145008904202862600) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 8781695104366632828964) (lf 68726792478765) (lf 68726792478765)) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 17046986878) (lf 40134926016521) (lf 40134926016521)) (node (lf 11289920815357025861650) (lf 1004393987374891044) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12396716465226540187664) (lf 936852081955274764) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1126034063570387122) (lf 9002947950159027896362) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 44531361898505) (lf 837756396002148382) (lf 44531361898505) (lf 44531361898505)) (node (lf 138001394393259) (lf 1153044112770859068) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608356753915930) (lf 9445804900524521013262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249067249) (lf 9445831945212029468728) (lf 17249067249) (lf 17249067249))) (node (node (lf 10671579283) (lf 94566321864748) (lf 10671579283) (lf 10671579283)) (node (lf 12953559225) (lf 8707601867903835865096) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 7010528450110397169700) (lf 15906676933) (lf 15906676933)) (lf 3178813)) (node (node (lf 57728185999369) (lf 113263388508236) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 9445795890026731372552) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080994218402152620) (lf 9445498668943998795814) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 950352988990685192) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 828752495148040204) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452495) (lf 8560145025396877279270) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1006739467) (lf 102264245534736) (lf 1006739467) (lf 1006739467)) (node (lf 4093943829) (lf 1153044111160246308) (lf 4093943829) (lf 4093943829)) (node (lf 1728659) (lf 1099005860212703244) (lf 1728659) (lf 1728659)) (node (lf 134155989614776) (lf 8781496953679609561138) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5704425491) (lf 864777998195752990) (lf 5704425491) (lf 5704425491)) (node (lf 68723839311917) (lf 1153049062921994344) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832804045) (lf 9002776801278559600660) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8781695117560772362300) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459918) (lf 13422362670) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172896167502018) (lf 8707628889501600137224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040680) (lf 7231952429390097743908) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391821))) (node (node (node (lf 2483200005) (lf 102265520603182) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 116009482878988) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929432590) (lf 1153012772662198284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186193) (lf 6936777505910978658346) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1171471) (lf 711652307095502872) (lf 1171471) (lf 1171471)) (node (lf 104465954128022) (lf 1062972119015325738) (lf 104465954128022) (lf 104465954128022)) (node (lf 974937) (lf 8707601871202370748430) (lf 974937) (lf 974937)) (node (lf 68727329366077) (lf 9445831941913494585394) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237139) (lf 113254932529192) (lf 1237139) (lf 1237139)) (node (lf 69823216705567) (lf 882780298318807048) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876131) (lf 8707709960891962720276) (lf 1876131) (lf 1876131)) (node (lf 3277089) (lf 9445804926912800079934) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 9002839845076273135624) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 8707718976887310499876) (lf 16040960235) (lf 16040960235)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 13691805772) (lf 11208302727) (lf 11208302727)) (node (lf 16174817453) (lf 140751649374220) (lf 16174817453) (lf 16174817453)) (node (lf 44535523156041) (lf 1098976173398310924) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856721) (lf 8707709972986590625834) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113810124955783) (lf 7527172385566955733016) (lf 113810124955783) (lf 113810124955783)) (node (lf 33539064487979) (lf 1071979319209607224) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 7674692289463813898254) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824383) (lf 9445615772429915291704) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 828746454143238280) (lf 1080976068271767592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 70922862583869) (lf 8707529810309797806088) (lf 70922862583869) (lf 70922862583869)) (node (lf 7047258149) (lf 6936723459416915230756) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 9003074071839315427408) (lf 3326251) (lf 3326251))) (node (node (lf 10847144907794593103878) (lf 1080969472007602240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 8707745983091911983112) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 9003074047650059616292) (lf 62129722466349) (lf 62129722466349)) (lf 3211631))) (node (node (node (lf 79791760605864921497911300) (lf 7084234350616960499728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094107699) (lf 1004400584444756004) (lf 4094107699) (lf 4094107699)) (node (lf 132505178595529) (lf 1098981670956531724) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662549) (lf 9445777894319919530026) (lf 16443662549) (lf 16443662549))) (node (node (lf 5435957261) (lf 86869740421150) (lf 5435957261) (lf 5435957261)) (node (lf 102816351084699) (lf 1062972120357503038) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 6789140490831622602772) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 8707718990081450033212) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 109962706092076) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 6272640657369000624136) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 8707628904894762926116) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 32438747488267) (lf 139651667968076) (lf 32438747488267) (lf 32438747488267)) (node (lf 15772262603) (lf 765690004797243404) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 9002812839971183280166) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 13087473688) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 1004406080123928584) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629957) (lf 1044925280483049484) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788374734) (lf 9445615762534310641702) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 11476787339) (lf 8855301925681393827856) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950965997588) (lf 950373881725190182) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 102762089264516544363790356) (lf 1153051255569743884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389615675) (lf 8781505960878864318514) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876933) (lf 112160789856286) (lf 10268876933) (lf 10268876933)) (node (lf 12685107373) (lf 1153051261945249900) (lf 12685107373) (lf 12685107373)) (node (lf 1040479) (lf 7010564470111323176980) (lf 1040479) (lf 1040479)) (node (lf 3162383) (lf 9445795918614033694780) (lf 3162383) (lf 3162383))) (node (node (lf 4362330137) (lf 14227767342) (lf 4362330137) (lf 4362330137)) (node (lf 8412670172895966150788) (lf 7674647250169005228040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 8781478931584518651940) (lf 16175145191) (lf 16175145191)) (lf 3440975))) (node (node (node (lf 11074084997) (lf 1597486) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743847) (lf 122606955347980) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967751) (lf 855777391849848844) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323242064) (lf 9445534699940041080874) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 43433863667727) (lf 900803493189976088) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 1153044111562899498) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 6936723447322287325198) (lf 974871) (lf 974871)) (node (lf 114852675792889672121417788) (lf 8560136028093227171896) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 139646432821288) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 1071931485486940168) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892515) (lf 9002866873271107174420) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 9002947964452679057476) (lf 3309861) (lf 3309861))) (node (node (lf 88255274378863047984037892) (lf 7600959383852160712768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 7674692286165279014920) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846282987) (lf 8707745998485074772004) (lf 16846282987) (lf 16846282987)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 16107700396) (lf 950362884998135822) (lf 16107700396) (lf 16107700396)) (node (lf 44535523123217) (lf 936849882931986444) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248952553) (lf 8781505956480817807402) (lf 17248952553) (lf 17248952553))) (node (node (lf 927828394321764490) (lf 112160387203096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105016045559987) (lf 950363987596787772) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777877) (lf 9445579720543152078862) (lf 1777877) (lf 1777877)) (node (lf 1153061708313116862) (lf 9002947957855609290808) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 972878684850667656) (lf 14227767336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8657575997) (lf 6272631650169745866760) (lf 8657575997) (lf 8657575997)) (node (lf 7852564549) (lf 8560036937906308562980) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 9445795942803289505896) (lf 3162419) (lf 3162419))) (node (node (lf 22542605918217) (lf 918844283468480584) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 8781587002582412951560) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016824868412175078228012) (lf 9445831934216913190948) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342703))) (node (node (node (lf 110510650499207) (lf 864770297587630096) (lf 110510650499207) (lf 110510650499207)) (node (lf 4094058533) (lf 1004406082002976804) (lf 4094058533) (lf 4094058533)) (node (lf 114912724066449) (lf 1071961172301299724) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248985305) (lf 9445804915917683802154) (lf 17248985305) (lf 17248985305))) (node (node (lf 14026940559) (lf 864777994169073694) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150620029082) (lf 1044957722250641476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 8707601874500905631764) (lf 1826971) (lf 1826971)) (node (lf 3252619) (lf 7674728343549600366652) (lf 3252619) (lf 3252619))) (node (node (lf 14765211796) (lf 131952938975276) (lf 14765211796) (lf 14765211796)) (node (lf 1613893) (lf 7010510420318724866056) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 6789203550022498926628) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 90068884532266470469812234) (lf 13825441870) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772246155) (lf 738671705165299724) (lf 15772246155) (lf 15772246155)) (node (lf 62129856700463) (lf 8560118003799113007142) (lf 62129856700463) (lf 62129856700463)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p34946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c1ad86af0d8e2762822c6250c9e196432f8bdf17ba2f8c2c085b1049a1b1c30143ef9f722dac0d38a2714520e7c1ce84031f3e2f6c0f083ef000a02cc59c4fb7842241147db8bbea08b3ee45b5821f167107ee11f82d503f607e4295800503ad410e2d985dea0830dac132503d8752009a81cc099016540de1bb849b07093db62da8f6ca00b3ee45b5856117c23ee45b58557200940be7dc8b6b00662ce23e3c6250bd91bee04c8fb916d62f340d386fb03fa07e42d982d5206e2f7237dc7c717061d4437d87450f9a1e0439c8fb916d600cc5138a29205e2f742d9855d1ed607740f08baf17b640cc5f08287053a40045cf8b5317a60de42b480450d162f8c35785df08060e6c1528f9ea0672e0c7dc8b6b0e7200cc2ae90331ed540be7dc8b6b034e40bc5f090391ed614a40e850399f722dac819c1dd03c240145d7503189ba134a817cfb920722daa3e3c78103e63ee45b580330f8e2f6c2c3902f173e40cc8188bd320822f74821903d17c1410e5e9866b0cb215941bb85ad07660e1424c867aa0830ddc7dc8b6b00661f343c085b31f66103c800862507062f841d9903f8ace16b2818c1b11f722dac818823d207e2f843428baf05222d4c086831f1f8d40fe7dc8b6b207b0a4c1518baea0773e7c2d650319f722dac8188be120730a6481bc239177d40d632285aca06315a47dc903116d540ce7dc8b6b0a9e15842b18be117a640c6335867b0d0a12ac5d7829116a540be3e38bdb1f722dac13c8287175e40ae3428be08f8f1f3439c871301323ee45b580330aae3dac0f58baf205208e41b78bdd0f8e189413280e5054602bc5cf8403081e40ac5e947c78b6617747d9840317a640ac3e3502d8b1a134a815cfb916d60a141438b5317c23e4e0228f92a0533ee45b58bbf04fe1f1e1518b9e82ef1fb43e3417582ee05d401350278e8a1bec3a890268e2b1fcc38a502783fa026459c50258ea61bfc39750238a82186a37bc6f70011405637d87150155192e2c1864b202940862b885ee8323064406c501f86ee157c24d83869edf06bc7b7475f883e105c286472d8fe21d7a383c7070e5940762838426838f06bc2b581c6a03706bc0e3501980be134a80bc379073d405636a861aa027160c2d64fb38b6606ac04c840f1f65404602e81daa01f027c310500d8aea070e0d781c29f673ecc0fe500b9fae1772804c10d1f8d1c0e38187d2a00f1fc43a150058d0a2f6a801c099081e3ecc0ff4fe3835e011c7f150018ab20ddc01a840f070e19d42ef4747880602ca37cc6f90e851bfe37f87468e6f1f6c39b444986f6017c224858907613eee7dd8b929fff16cc0fd4ffd8bda3fee2dc85bb0a193fe60bd850c9fef153401381d91fed20ee59c8bdd06f22f4c212840f10753fde013813d05751be637c87c30b2d3fd63a28fcb8fe61d420e2c1af1fe6071429785311f953fce005800d03b614e41054fb5847e3ed45c94ff18cb617ba0e4c1af001a07227dac24d04963ed27f7c1af03913fb67e287129fd70de4023857707353fa61bc80470aee0e727f3c1af0ad6070a7e2c7f10e9d3ee67dc8fc49fcb13840af4fcb83b60054105442b898e0aea212c42b09ea10927dcc1af046e08d41158bdd177e2ce45c98fcb1f722f4c7f1c577038d3f861bc839f004e146c7efc3f9084d3f7600b83a9024e13941f64fdb9f1a06127ecc5df1faf02cc7eac7d11fa71eec38d4fd18a3212c27e7c7171f9b1fb43c24fb9967200d411b8bdd081e156c1bb8235177e08ac5c98fcb013216cc0d58211035e071c299857517c21adc2ef87cd0f9e1be437f874f0f0a07fc1c382d105ae126c5cf8fb916a53f2e04c85b3035608440d7800f0052011c0218bd316a60ddc2ad840f01661c4c38b86f90dfe1d3c3c281ff070e0b4416b849b173e3f265f08fc78cd609d27e2c1af1f222f4c0e081c300862d4c59c8029001a0ddc0d785310a9e15c42ba8bdd17c2103c24d83870f0a1bfc38b820b17263f0e04c821d016507060d781c09f2306bc0238f909f831f3c7dfc7ed0e793ef6086866b05ce09d27ddc2e7177d3ee608682749f6f0dbc1914fb596922f7c04f85c304153ece2ee85f78e9e1fc43e645f38be614c42fb4fb1847217ba397c1ab00a209040e940e1900a1cba06fc0df002a03827d7cb6b177e0a5c5a94fad836a05a40b6827497ab2f545f2840f16753eae027857f03a53ea626184c102d63e9e052850c8f231fa43c84fa5819e3e8a5acc66304c92d2e5a58b59050a2dca5a5c289050e2d2a7d1c16703253e162918f849f4306a40d381ab1aa13e7e1ec83cb09a5291e2e1861c948b291452384d29f3b17141054f9b9f1e18627ccc3031f2f1aac354854c9f2b05c401343ef8afe07521f4c3ef098a0fa27c9c379095615cc1cf4f918aee07227c7c5c10b7e14327c6c16902d6009a7c5c4e502bd16763fc87ac8b371674294859a9f1305c405347a387fa114a382c7050f453e1e29183a507ea11c42264f85874a11427c1c6a70db93e06353866d04e918862e1820e8c3f188429c861e9eff0b347bec4e702bd1e96103820b02da17140b0c5c70a19055e0b084c702ad0bf63c187f30f490bee17e850b05f53dee2d985da9ef315f42da86049eef05cc0ca4f758c5e18ac78a4f7382ce06527b8cb5302862eba7b7c04303913db60d5824705aa07ea7b5c1a7037d) (ReplayFast.packedGroup 6 0x12ba3a1c0770e861fc43844bcd8b86186a5c1c6a70db52d262a9859687df06c4269858d07dd2ce62a08545022209d2514c5450a72015c0ed472b8f7a1caa4b5c5650be10e7e10885ee867715b42fa41fb83f62ebc7dc8b6b06760a2c1cf82df177d25a6051850c86770e7c7dd839f03f62ebc7dc8b6b06760a2c18e8bbe925f138c269433b979a0cec0fd8baf036a3ee45b5829105260a2c5a98be1177e3ef45c98359125e07740f58b8317b61dcc5a4824512d11f562de82088e9f15042f7474782663dfa39ec4e70d2d0e7e0fd8baf1f721cf45b5433b83f62ebc7dc8b6b034e084419d822d04722e4c5ee8b390aba16cc0198099073e2f6c0f581bf0e721fc43a781ff05a21cf6148829316a63dc45f0439f867608b45c98b3901323ee45b5803304722f742ae839f042207ec5d781a7144e28a43ea82ad170607740df873d0fda1c5c157874717a6103c05947478e8e3eba3eac33b045a2e4c0fd8baf036a2f344b587d5170609145ef4faf8ad20de47cf839707361384022815c9ee306d48044bdf8ee62d224fcc5b704791e1e2da8249013607f21cfc33b073e27e23b9c58720210e7e1cf8b930f0e2e0c3b981b51ee22f341238bdf0b1640427b8c787055a2e0a3b9c78717060e7c5c98b490ee609141568bcc8ee707ec5d78fb916d61dcc4fcc78717060e7c5c982ad0fa91e1e1cf8b9303f62ebc3c3896b9f722dac5e6823f0ee61f561088fb916d6069c11c8bdd13f22ce23c3c1fb175e3ee45b5839f172606d43c3896b17be27645f1833b05be1f547b8810d05263f224ecc65112df1b5437a496b83f62ebc7dc8b6b03ba08440d385b50486160481381d09077016c26947718fb61dc23eacbaf06c223523c3c36706751dce1458bbe8edf160c30d471b813609040fe43ef80c6076a1cfc22d06772efc7dc8b6b03f60a2c5d741fb9452276415282a1054609c45e68b830e360e7c1648f7707de1e1c12a81fb047e092c5c98b4905ee080c06c800b0fa507ee1cf878704aa0fbc82b8a29054227641528f7706e62f8c16483530e362efc1518b83179a09c416881fb17260bdc117820317ba1acc18d876f0fa61fc4005877301b20cec0c58b488fa7049c37dc519030507ee5e68fb916d6069c0fd87f10df62ce23c3d05705420a8c5c18bcd036a3ed44b64785813e082a1f7c71b07dd0e7e38d839f07df3ee47d7439f8e362efc1518b8305422f347dc8b6b034e0e7c1f78211045e2e4c59c823f03f61fc437d41fb8e861d3c0fd43ef836a0a8c5c182a10e3627647dd8bcd1f6a2efc4b4831512dd0e7e38d8bbf05462e0c1508bcd13b209c415281b51f722dac0d38bdd04421e1439c873d0fe21fb43a1874f0e2e07ec59c8b93073e3ed41f78bd3084a103c4b543ef9f6a3ee45b58b3900662efc5ee822106f21e1c1f7809f020609723c3cbbf1f721f4c5b5439f9f722dac0da89d9054a0a8413882a317061c6c5ee87850e721fc43a18b390066069c5df82210e9e2f340fd8b930e7e1eec3c3855d144e28a4101883b04962d241cf84990ea22f4c1bc804509464064013439f9f722dac0d3871b177e08843c287390fe21d3c1518b8305422f343a181fb1726276410181b504e22ce439e87ed0e2e1f3c3ea90050806103c5e98379008a0e7c1cc80270ad23f72802cfb916d600cc0d380b3016a0014072900503aa0784132904517b540167dc8b6b0aba14ac2ee8fff8c4a099241dcfb916d6069c38d8bbf17ba08843c287390fe21d3c1518b8305422f343a181fb1726276410181b5054a09c459c80330e7e1eec3c3873d0fda1c5c3e7855d10763ffc1f78bd3084a103c4c580b3062a00142ef852b03ad0fbe7dc8b6b034e0114013804b07de075c2b4857f17b53ffe7dc8b6b00662f742ae8bbf09321d445e987d389560a645f047858e362efc7dc8b6b04422ce40199029053240ac5ed475186ee103c1c3471b85462e0c1508bcd13b20a9416881b5200a0b9c5c9823f20ae413c5ee8b391f722dac0d38bcd170608fc7ff87570eea1f4c3aa87bb0e361d443f987d70ea61fb43c2873d0e9e1fc42d9836f144e28a401980990df606fc81981e117c22f6c14e9001208a2d4c5e9826306f201147cf856901ca0e6c20180aea09f0dbc7dc8b6b034e08e459c803320a607e43a987550fda1eec39e871b037e07845ed8659209e098a82bc9d91f773eec59c50558f761e1a7ddcfb916d6085410f8fbaa0a7025404c8b93045e41462de820aa09f0394055504d8aca17b2825c0e504c941268038738a08f0dac12f50299f722dac2ab81a7037e40a4807502f8a6615042fa500f83c22e0a7dbc2390ada19ec3438519095e14343af85bb0be927e62d980990df63f140fe49d985963edc0da8fb916d6069c15082a3179a2e0c81789d917b6155c2bf81e1037e1ce43f8874303aa0744028823f049a2d245c9900f17bd2766815902f05420a947db81b51f722dac5138a290ac20a6414e8bbf16a605ec0bc810d167209d4299853b0a82151c336850d13b22f4c1bb89f90766411c201842507f20e0c11c86590f12083413387751726039438e80990155411e3388a2714520b3427184d3095a0e94093800d080127e65e98b39179a28a42d6868b0c9e19645f186db17be2f7421286c70d5e103c4fc49d9979a289c5148f9f008a0e6c2d6868b0ebe193c5f186db17ba)) (q (ReplayFast.packedGroup 6 0xe04864849ea22b059c0bf47058e0a1faa889c135004d1b2e34e86caa223174c31f510f8ae60e6a886c1fb04f22daa885c3f5089544262ff8436a20f155c7b5510582ce440e28c817e822704d408947b79f1e1872380c7010f6d44062b4839aa1ff0fcc21850fd808a0e6a87dc3f5089943e620a850ca1ef17ec218506d8d3a41b287ac569072d43ce0048716a19f1cfc7e980b4a11b0e941f244b3811e00f402084b2a00b3f84801c08f1fe700f402084ae9fc304f47e4c05909a53ece1c980929f6315b43484fab826e009a5c4c4df0cfa0f74049481188b2174c402c41108621e6c3ca47f9808a3f823f9c6771f911fc62ad90028f4b06cc3d247ef8dde40123f6c21d1f651fa60ce88d48fbf0a6c86747db88ee2e223eac523211906fe2b181be8f9706c43ea47c183661f5238dc1a90e351d462ad87508f7f16e47d847bd83ce3eaa3bfc1b31fe508260d8820884df06b413741d38352074a0ebc1a903ad07460d481d083fb06ac0fe41f9835607e20ffc1ab03fd08060d5820087070ddc1c1438586ee0e121c3c377070d10ce28e84328943123c250449d891e1272365c51f0d950636290818c8d9b147c36646c98a3e1b2221cc51d087110de28e84368863147421844358a3a10d23b6c77f0ed91d963bf876489df1ef427747938f7a1e4a004c7ed00111c363f6870c8f071fcc3c1473b8fe61cea3ccc7e90f311d6e3f4875a8e9b1fa43a647618fde1d823cbc7f90f2d1bf640286fc8ecf20143b347758eea1f7a3ddc7750f951e263ba87888f531eec3d447258f761c92387c7bb0e1d1ee63ed88108a5b1fc429646f78fe21bda38fc7f10e3d14b63df852c8f6f1f0429644ef8f7213ba37ec7b709dd002637e800883ab06a40ea50f185e243be5cf8541040e007413a44ad89ba145c25650ed82ce43ae09781948d9f147c36750098a4a402285fc4e7217d430e27290c29eff149c7bf5065859a41925f0c49117c1407e01c901e8f0f06ac3c3478583661e12808c1b120213e962938fa49f47149c7d14fc7836a3f1a874c58b148d3e760d98f9c9f0714947c147a38a461e8a7c0c1b51f0118860d98620872f0de41cb439d86f20e72337c4950cdd044e24b8112840f06cc10341db8362076a25ac491096912be24884ae89671244259440186fa10021ccc37907310e6e1bc839a889b148c22643b186f60ec2107c1b3041d2e7e0d98208841b06cc106420b8366082a227c523089d112e291844a88a3148c22844538a46114a370c5250dc11b6629286d88dbb149436e4b6b9f722daa0fdc1fb173d09d60da82748333149c0cc41938a4e064a0cac52703291b6e29286da8dbf149436f4173869205ca3b9c1b10ee5071611581c4a1cf009c82c812d02b1439627185ab0d2d066e293819a9ee7149c7b950e3874e134a870c11521bf146c0bf50dd802e049a86dc3f5084d43662d58690832f149c0cb50d58a4a435286bc47f07cd435609d834f1ee5434e28c812502fd434629183a509a5433e14a829d1b251cc63b48730a0c3149c83047e587a2134a3c7c7e50f1d43363d987fea19715ac2d650c98f5a0efa863c0cb019e009a862c7ef0f1d430e097808702b1430622b89789007201428f88030d9542fe1668698a17b149c1a786daa1771e6c3c5449f891e127a1e2c3a307891f963f787e4a1731a6485bc58509a51c0600487bb0e012e0e2928b82a10707bc5ba4b89874a420a3d9c7bd0f652dc65f38b7103c22e223cdc8050f3541460d99050a16b41743f050b38bf625fa256c49109592f7e2488bde8fcf1fa43f350b1898e1a52857c59f0d2142b626986910b560ec2855ce11081a30b2854c4771f091d763f4875ca14f415c3bc41738a4e04ec0b9819aa14b0fd428646bd861e1af2851c121026613840ad50a189ee13e417f50458a4e41125c1c34b1705427e22180dea0d313e42789068a13b021c7c5509b9f1a05fa84cc08300fa009a3b4c7f90ed1425e24783810939416e28c905aa0cf419c0ab4fd189223f423bec77f0ef9425640587a18fd21e827bbc527069a3dda836c51f067241b2849c16720d542462c385aca11f00f403e8f8d0305423623d8450a113149c844508b80a60232844c33f1eed421e14c8d908fef1fe43fb86bea10b200c402877706c5420e309844aa10314941a386db0a16065283fc6a50d46153283ec4950d4619ba83dc5650b5912c62488517096141e624884b0895b0e2425650778a3611d41fa8422a0eb15942f74093892212b2048c0910016024a802c5a5200940d62c18565206941ce2478119094141c634f830b0d79183e305860f0a9941be273815aa0db17f4366506b8a4e0d0c834c13b0329419e03e80831f1941962738fdca0c7059c0c14fa582723e92830c1710196064a7ddc3151f75417e27185ab0d3141764028802a0b704840c05059823e046c01350578ff21fda3d7c7af0d7a1fbc3fd47ad8f5a1fe43c6505389ce0b3c80c504f8fde1eba822c34902763dda819c51f0d3a1b9c7dd86cb20571fdc3fc8806a0531eb43fc8728a04f1a9c29286f106821b6a80cc12f02b540262c186d8a00b14942cf854d0d4a182c36c4fdd8266056a7e4c4910cf23e3c2a647358f7a1cd27dec133056d3eee3738fb58d3a1af21ffc3ff0a193ebe26f86949eff05c40ca41bf807606fa5f0c4dd0a3212ba5efc5170712) (ReplayFast.packedGroup 6 0x133426784c315ee291251fcab7147e085c52a4ab7842a088c55b5293947229cc10e8a8ca5232afc10a8a58a51f067c465528d85c21f02945c56b251300fc7f75281a502088c10f8ae6a50f01dc942c70f0e7d4a0e29c85f0a50329fc1128a8c95ef088c57b527f8a4a130c37a865f0d2d49f629286630de9099e32c8266a4f73fb43c347ed8ab61fb2939c5b303f926be2939253135e0ce419a890a935f14942938919066626ba8d3c5b50486469a929d25324e549e619c89aea4ef26a437289a0a4eb16c42ee52738a4a149c9398989066223f2939c5250a4e0ca41958908a4e310bc7bc526f8dce2692936c03d0119497e2c3925ea4d7015c0ed526980ae499e2c381da91e302f405c88f0a4cb0ecc2425263a38a02aa930c5250de9497e0ed801b0a9949767e980aaa4b71494293898511fe0cdc4c95247809e491a92cc58b03b5495e122809b03f9495637486eb1419494e2928527065e0cb4193890ea4a3013c0ea524f8e72401c0e8524d8afa1662925c051049e491a49fc057004d24ce499893f066e23b2924c4ab1f61491e2c081d2a48b189490b52438bca1532920c09f0c4148fe2cc87bb0e9548f647a923b918a067444252398b16404291bc5230a4e027c02e80e2a46b139c34c5233851a0a446d8523189c6139c047522f806a0e0c7e780aca45b00b47b5522b80c6017422652298b7a08bc3c252278aba488c7e085dca44b15f42ab91e32445191e2db858b0c8e110c30e522380663daa910c3d71fd5346e9108d1b052e35fa910c28104fe33da90fc6010d99487615986daa437486c148827b1b15486e6ce82851d15486622c845d13b5485e2db85eca42b01540a4920aa42718441d5844a8727145c1fa84730bce0e4c2104f8981aa3e227d8c3dd0ad201041ce410b8aca3ec204ec10b013a009a8c5c6a123154846270808302460562907c12122054836020856907ba0e6a6ffc23123e137d612b861a970b04842574b6d970a366c6af81e316d92e166fa81dd03d22e126facbb103be37fa5d0cd83031632ba5bccba103da07845bc4ba19bea077c5d0520b807a023a904c44d0c39481e9038da9042a31ba903c21904263072902ce531882087c6b951fba40a47ec61e8217183147ee10e91faa40b31cc6d682151cad480e9018219043e35da901cc4504263082900c21d1e1947fe8ff92011cba086463e52018436089461f51ff9dee393c10e8c6aa3fb31e410a8e5aa3f7088c6b647658f6a1d9414f51f9850e353a8fbc5c3173d47d68fa91f7042e085462951f79b16087460a51f59c7635a41118c38a3e747cc8fa8d8f052a33d28fac293052234928f9ce8f1a360a746bf51f18ae2070a8f7c0d701aa009a8f6c043008e12ba8f5c5310c3947a628c8092a39714648e551e782da060a8f2c4f709f20c02863c48b17be12227cac3fd004d2f7e26e8bde830f146409281868273476c09c46fb9f1a1bea09cd0c723b606640cb81391f2905f60be84f9030d478e2cc91e18f761d028efc51b030147761d680d10899476e0b78135032946068c08382822705bc08951d98b3201dc8ebc70f0f9147562218488886b0fcc21a51138272444a87bc3a321ed42062639080a3a713dc8e8c3470db5473e34f85d30d7d4736200850ca33346640c651cb82da0c740c044ef89de1ffa8e4c6a50dc1471e7ae8eab050e372a8e2cfbf0e2d470e2ec86bea1bb002c86e51c1808646fe2ba8feea37b23ac496819d116546ee006801d024d46e60229016a36b144425043df87be0f3c26951ad91ce46d44945087a35a46e48438e9aa3730a0c1438db2a35b377c8d68f22a36f2434469819d112d46d60ce88aea3670434093449f8702127a8d8d0cd1f6946be006820aa35b09fc75b51ab8a36060a8d4c2050a992f861d2847707d90e461c8812517c1469e7e281fca34b0b2c8cb51a384e619ea8d0c2cb0d29446626b9118a33f027c013519d8886122a8cdc5c3041540862de9020a3331ccc21b51978de6417a8cac6130895464e33a86bca323160c83f518f85961b6c36f91850d321a94351918d8b06159c2a6518b866a449a8c4d07f0db1461e2db854ca30b1bc434a46bd8d3e1af230bc61723093f6e006851b1fb546161a2907f0db5460e4be84d9119546063c48740a2ff185c30a854ca2fb15bc1cd517b82e203540c951798d02055a8bbc69f0df945d61498c2698bf317c1498c1ca2e715cc1cb517185b61db63b68800a2df0fe4214516d826202328b5c6a70dc145a61d2844aa2cf04cc0af5165826205628b1c08702ad45861f986fca2bf1204213515d88aa0f028adc509084d45662b9839ca2af0e8c87f515581a2009a8a9c51b20ee0fd48a8c39d0ade109a8a7c6ef0d31453609790611f4a41628a5c2730cdd45262bb9016a28f04bc7d15145825e057a8a1c5ab07d9439e09890e6a2830e94244513f8b6e17c289ec34f032944ee24e9139a19a1ae289bc0d71f4544d609d8fa2a26701140bf51318a26046433a84a0a25f04ec1a782b6a25b141c214438f89ba19e41c780928117014c045512b869a44a635386da8e671e8439951278bfa1b32892c04108491eb61fb854c878f0f1c3d6849ca2470e94226512187f2108a88fc041073144762b685eea2370fdc2864fab827a3eaa84dc51b213544661c0849f08221e643d85117886e425436650c98a22))) (q (q (ReplayFast.packedGroup 6 0x1dee3ad877aa6cf0a9426953658a5e187281ec37b20794d8e2338704a6c31c54385535f82321eba7d3cfa70f494d760d4804f0e854d5627b9354a6b70cc419689a48edb1a7c28a876ca5c7116405f92e28e67116405f818d0e664b8a9acc9ab26af067c46953558a1606129a9c333131d4d467d59338a69f067c47551719d8a0a5c6d04d1b9a36364c74182851a511af68b886bca65714bc99552b98a8e150c1be92b8a69b05ac282813325a64b747f090589c5714f41bd854306fa38aa9a5c22f0be54d2602980d8a293011c8a45347873201140be53458b7a083a9a1c04320354c2e021930aa68314c429986aca67f043413a52a1a542207a99ec1db00c20ada99dc0a5041d4ce61d48c76a66f0c842f95335a5f623a2999c4c7057140c681887fca2030f548805331867a0c02997c16d0d4e0c02996c56f0b7617b2995c5390bd94ca60218126a64f1a7c3d753258d6e3d7a991c4c7056d4c860298088a63f0dac36d531d846e17ca98dc2b5057604dc13a5319a43634bc67f82791a454c5e34f869d13794c56261850ca62715b42b784b4a62314cc2a085eca61f0c3c4b85177861e234a290c52122ed10d630080bd08694c36070818ca61715c47f75155819a4552984c20306014c1e0ce8894a60b15d480d5303a6060cdc19c8986a60726f419989a4a6030eb422952ff8a32143297ec1f511a14bee0ce88b0a5f3148c1d28c76a5ef07d472d52ef8a924bba3b6d2f7062207d43b652f78d3e4bda3b6c76d05b94bde18891c2a187453486152f581a63e8a8a0c3eb22820fa2979c56f23714a7e1d2929ea5e3015c04652ef874a434494f8faaa5db113c22983a509194bae90b91c90bd94b1627092c4a5d307d416e52e782da0c7c0c152e586c6429c27547058bfe4b8c382863ea5c717fc21a52e1823a049401352df82d6060a169c2d31cba3a7416b8ef685a74b7c72b82d31c754b7e16c82d51d294b761bd849309a54b6e5c284e1221e4b12873c4c721cd4b66652828718b14b5e76b8eed081e31a23b2c76523694b5627b850b02fd0ff60b583fd014d4b4e0da81b105714b4624a92cf84ea0ae2966c3ed07ce4b2e2b49016a5930484430886520b101ee45681a1124d01e603c800100f542563679095086945de0b29176a4232e149629211221d4b1e098808102b14b160908fd0a58711e4891449f8a22127a960c8bb034221e292fc1b124bd489e1119226a39f14548e7525b813e081a864c4d7219126be4d7925a826b04d40c95233852a48ca836c6e520d9457e28d915e8fd306843f446c38ae61b0a946c23925193e261fe8f88a57b00fc0e052b78a36448289ec13b227944c626c91308fb714943ed41bf834e06fa3e5c22f0f95458e11787c08ea300d43a8466d8a8214ec30e866d0dc13e56228844f075a3e52818c7e70c8531de2489030963701641e683b0900b0fcc402481187e6145440848738616473a42dcec118b6103c75d420d86f22e142a3853d0a6a19ec273885b041a458c58d85ad0d2d216e12d816d063a46ac1bc8b85002614d480d85470cf6150c2f68255105a20d663b8835051e0a646ce48359d823c741498dac905b20b441a885b0bae21ca63bceeb1bae0a2c78e4b1b89ce1bcc34a420d80260df42a1854709260094010853504ea31dc108820d1fde4adc35692bd0bea21b418c825b257e4b04286882d158f2b1c546828716354b060bd91faa57f05e48fd52bd8a8614d495e85ef1e0f0de41be851b0902108a3d7c6750f5e128263bc255106121667838f1d081e31da419c4df23d120b641685d30bb220ca416c8590baa20b295ec51b2569358e2e98be7900e415c35c4b858a322e125b8cbe716e2079c0f68d62a5770b3c3789234a5731ab428652b7859e139c8c252b586f20df421452b388fe108a957d1f31a6209e46804e2b8c36114a6e7c817033a207a5f3cbe71c56077c6e7520789064aba902d20724094ac60db91fb0442480a179c2f30a192e162708b84a55f0de41bd808709ca0f9a956c47b232b0df41bd9194a557137c954c519095d4a9e26f84aea547139c249837b20df04cc269506b859e41ba766c13b05753a362a68e8d109e1bac4364e9f833e209a74bc2df04e93a362a686e30026009480d8e97108a09d4746836706de3b3474f837d06f60ad415b86df098e21c434c85fb0ee64a8a766c36f06ce004c80d8625107e186c43686db09ee142c3df8ecd20d63a7476582791b6d41ae1bc837d0ba610a442b4ecd866641ac4134e9f908a3a7c41f83350dbe21c274fcecd1b7209e474f4e8d804a09d4009901b0c4a4a9c1b58345107e186c43885fd1d1a4aa46cf827f1d854aa613c82771b5d4a9e37192a585960dd274bd02725493a366c68e8d05163a5a952c8710dca21b2951c45310bd4a86413819d102d1e3e22e83c50f1e190a94fc0cd07fa113294ec6ef0db14a6e90b85ed0b721b6289cc51322721282888c46722214a0623b908c8d8712ac1ce46bb8b0616fc2a644eb8d7613ac3614af7813e466a550c00b001a038a544c5870ad63fbc52ac00b03b5290e1038b9f001a2bda516c39d084528569408a431472088452a47bd8b9215320d4c1a90f79284e50a8a6f1512079c5094a15954228540f08a2c9543077c0f68aa0a533015c0445297a3c2165a94ac19f11892bde2988fee956f067c47d4a459502) (ReplayFast.packedGroup 6 0x3a0a984c10d067a09d20bac02702ea4c221e3c46507020f1aa4fc14f293d4126016925120923daaa51c16d05de3e9aa50c2352579527e01e80fb2641527615583eea1ff157411192228d931e6c82e90ff097a1b22a4dc2cb056d35067688efd05160a346de93431a81526629785870cf61a5a04ec09d0331525e0ed80570e8d4ba634f831125d1449e34e9126a92b42f4285913ca92712f421c511ba2361532a48c7ef0d464a7235ec69f0d79523e1a490ec9f1704ec7b94081826202047c5548d9fe612baa45c5650d25522634e86e50d91521e09d8194a90b1a9c1914b498c662d22812d0250e35520e36a861e8f7b124c24a85010a061ef2a40c9d113aa1b944e9547f8ad20e72a3ec5b324ad51ee20483b7070551e6315842f08d551de09984e521c551d611a81c2a8e702640ffc5b303fd099e11c8266a8e3270422f89ca9d330054006808c9b63053c0be4d259b623a64a38829904fe34926d8d47328ea36c41448d80a8eb0a0414d8d8ea8e733d467c82831a0151c674c8d1d050e34e274cc29d052e0a1474c5203802a003404451fba3f6480c112821b182551be3159274a50b00bc9428076a8db026c3c380c50e4a1d52a35c13b0dc24e46285819a97bf11fc1c88bdf07124adc08e939125c14c9e2899326a8d3174c382516d80a649b20adc15b22da055a908c4e1258e459490854678242472aa32d46505220a1474854659a6609e4693546392e6068c4465141a8b245042465461a5822352a2fd45f28c2340c1408d90a8c30a5c13f8d26a8bf36cc69d82851d3551765e483bb1e11516e1d383eaa8b3138c2465457802e007406e5455881e489a942d285037d514e04f820ea8a30594399544f8042007c00a86fa813b139c167815f02b6014c01e809ca89b00fc0e353898a360fd42399388a897013401580e700ed51262a8857f077a18d42cc4ec58aaa06a41c187830e893a3e7628d8f1d320a2c7474ec5a89236c413c8ec4a89309dc13f8da0a88f0cf4a1053eb82ae057c08f84cb099e04c49f55445823e05f2a21c2c92145463e1a286f109be463aa20c01503b550fe2738694a87b4a9c33d543b807e406aa1cc097015d50de02b808ea86b33dc1448da0a867059c0cb54318b8a2e7aa17c669268219ea6a7cd4f1dde0a446ef542d8922125433d542b9706083c2e286d8a8531a9c36c542782da1f4aa12c3bb070534c617886209a5334a4698829919ed508e1679234a8430b3c27381330e8e419485f91a11ee2507e93482b8a83b144ca0dc67520671ebc25b90328b8f171c1055419a4d6057aa0bc2b50a764cf2a0ac133059a4b4a996c5a90b4641fa929c015041d3ece33c84df1f6521ce3758872935f138c0854417882e4cb224fc4d7093d05be92989ae826b05bc09a533b8b8e4cea856d0af21591bee0c386fa878f135c1e347f183561fc2439c51510e5504e335867aa823131434c540f8b162f32a06c5a50d2d502e7d88041073a15cc34b54098bd211f421354078b460e9c1f2510da21a2ebaa02c497024d4e6633a9398a80700940098126a653043499453f389564fcaa00c2df05754ffe2b6867aa7fb1ae414786bea7f71a7435f53f98dde2e0a9fbc3f526014fd62d583e8a7e7447421453f18672487a94fc4d10575169e23c929e8b43169c2d053ef81ce2f422d0c5a10a994fb61fc80a687ef17a4213842507ee4cec7f1823ca7d73e3428653e98b1218729f3c0e718e14f96214842507ea122a9f1cd7d1bb2087461349ad861a26b29f0c57308514f7e23a83f5089d4dee0b6937aa4270fd423984268727124429183f508e6484c1c950a58a4642929eecf130d6e3d629edc7830f894db61fa847122d10e4e1c9936ca7b30d1436f4e2187561f525edcbdb1b8a077c71053d78a1205fa9eac3ab09a54f4e02283e6a7a306e46d153cf8242055a9e6c339131d4f2e2b79016a793003c2998274a78f3e9c051820a896b07047f1812509694f161c088e48d87011436153c38eea1d2a257c4af221e41e29e0c0430381454e23a9152a77f06d40d982faa77b010c98253bb854e1b6a9dcc19f11b543a61a5916b057a43a418253b78746115c1e053b58ade15b4049519988ba0e8c05f9198a76715bc2f7470184d61c0287dc47521f54ec61998992a0cf14e42f74a2d8a36437c0ab90670a12020c29b8a2ca75f05b49d75067a0ce437a9d7c31d23554eb628987aea75714240c153a98a8a17ba8ccc3330bfe46629d3cfe3085144261d19108a7330c649cc535f8a264d7a9d2c47f0712108a41dc05f10754e8e32d85f2a74309241005151a2a2108a9cfc48108494e767ea85dca7370fd423a8426a7331754275539780ba03628abc45722ad4e560cf88e8a7270c244dd5165a41e13840908b8502d605a41ca8027213245929c8c38909ba40f403f83e6a71f0e245ef92b726a30e449a892e0a71b05b48d5538b86464e262f48426a70f10fc26953858a2a1afc2768410a7071f9c3fe5381970a4b6c090804102ad4da61f99368a6ff2684309899ca6fb3fcc0ae537b863e06129bcc34b22d54dc62b78396a58f13940908391258e2e141bc9370a6ef429c1b15375863e05f29b9c3a508f24b329b8cf8d241d470e28a8317238541c628a90709d473a8c6a082851b794dbe37f8716a6db3e5c28643bfa18a0efa9b5ceff081e31ba9b4c45b0865)) (q (ReplayFast.packedGroup 6 0x1e848ab503d87da0fa41c6903caab73f847f98088aab310fc30f5555868a0b2c37894ff0db5554e0909104aa9f0b248b35101808a4402879d0f30155552e26f8fd0aa9306844b9552f869e1b7a9b2d53b223e055a89fc5b726ca44fa8f6d1ed237d05860b08304a61f3dc415c4df19c0a35541438df0a00b144caa74ab782660ae419e8f70886f10dcaa486e3156e4014a97930f12e555263718ab7086e4014273898113061b944bf944729d304cca0c54478b3e1a62987c133288e0aea8c1c52309a5401649888cb29d223ec0958981086e260c372897f2a5e25cc80291832a9225f2802d4e911f610dc4c1896d0672232c16289810dca25fca978973156e137c28c954b2aa6401419e930f2aa94016569900517555556aaa825b012155561b38ba8a00b12448025553886e26044c186e512fe2adc371905eaa972adc371807120be25daaa4c2c5226204643da8707028e01c48d28976aa6304540be54e9886e54bc8498972a84b025ca7450c58a76420613a82b68fdf0cf41ba4437886e26023cfc02f284910de55b86e3086e1a54271897721621a4caa588cb12da24c4038879f2a6225cc813908112e223ec19982c5156e1fbc2c381db068a015c5d547ef956e0d1415d479f956e1b8c21b95490d2510deaa588cb0fde223421b806b126110de21b954b11961fbc4469553034625cc418882f156e1b8caaa86db0d4a1a8c3cf897b22fe159c34c90812aa11e7e55b86e3085a067430e88fb0b06420434c4437aaa617e43f7888d2a96232c4b68ab70dc6417c309897712f6136c1d180bd08be10dc3ce879f0b3a431489883c512fa1644aabc4df0d31554eaa588cb0fde223437186df0346554c4655555aa62554e4b983472aa3067447d54ff89c64cb434c47ef906220bc55b86e329fe14bc29d867b09be1a643f79531231e25caa7fcab70dc64034aa8897329fe0d141ba54ffa01a55444b99027126225b4aa9897f12e2552c46582c5106220bc55b86e306ce1b7c36d826f0d4a1a8c83f861d29fe15cc83b88fb12f20ccc2e98ecaaaa74034aa8825b12e55546498954b11960b14418882f156e1b8c1a99531062a417c4bb80712aa2364ca568ebf03c237ec9358ba8aaa32e0c191554f89ae1282aa5c6e3156e48d44178831287e159c8c8954b2a620d144b9554da9522df2aa5cab70dc648d4aa4c831105e52b2aa3c51b2a8b11fc21351918dbe464436d5539a92248d255bc2cd059625cc46586e32a72525455b55438a160652aa0c5030db154fe28584f7030554f601e8126aa7701141cc5539859654bc4b943938a2e0e4aa9bc1530296134a8e8c1970a1647421e3c511078d40a68148146896b403425a5535833e25caa99c40d244d54c64c086eb12fd54be4c086e7130543068608976aa5b159432285eeaa5715541da862f07064f6c2ca426f8b6e192488e4007800e09baa94c5b70c9217c2a93c635077a07bc2cd46f98afe079402882410df154962be85990f86401c12181a88e4f18ac2c0842f018a18143ba87268def06ac04d804d0ded3b160f38ec4a47f005c13a4ec58afe0eec017855b1d8a06a42eb923eaa471eec2cc5037807240da0eac04f0afe079c0ea414d80aa053404455219f620f74962809085d70bac191496b8cb225aaa8fc57f0df1547699f8fad02fd546e020917caa3315042b683230cf614640b68ffaaa2f102c07a88a084cf0dbc1335515a7b6166aa89d2db07315446a62926caa0b541424f550fa226134aa86c4e7217e40fc34a51178c02445aa49c4ed2925542e0b390deaa13019c2738158aa0f3f1c34b55058f561e6c8ab5503a16e16b23d7c51309ae1eba277c69f091e13bc8c95501a0b205faa7fcf73098e50cc0b3813901a6434c30e94fd8a5e160c33d8690a9f7138c86850e7a1ce057aa7cc51b02ce45340bf54f7a2ca4b1c96d54f589c60fb2973c4430c3d250e28d92e691f3146c9d5842891df23bc199833511f123be4778339128553ce8f291e69113221c44586e5111153c626983d102bd53be4b283350672424c47754ed836a06c415a54eb8dca258aa12c555284953a607980aaa9cf401c7e2872f0a561c6aa72c4cd098a134426490b707a216b2a71ce551c1e090466c54e1a9c235740f38bdaa9c306dc0f68bda8df31be40e94b939cc60eec5c954df9e42396c1218e14a9bb0b3427390bf0d2a159ca095137826244daa6dc2791d5d006600c801f01b953662d980990166535e7f681fca9ab125413a54d3a6ee21caa68c05724d9533e08f817ea99b05b40bf54cba5aa1b82a64c0a101b9433e11190cf21fd3f3e7e780b2a98f0eec917506f8a4a41baa62c1311f91530e207922ea0cf14bc83353e989a63e3c9f454c18cc6098aa5fc16d05ea3e9aa5ecb83297750c48fb86d8a97342dc7cf94b789be0e72497c92f0b5952bea578f751e16189c78654af9e1e3c5c31a8f1aa60f4c1c19e8986a60f0db4a2388d1068a26941a18907295e268c37289a104b64c1aa57d4af12da0c3449c836d288e23441b3836b058a3b1aa57c343120e0db4a2394aea96b01ac0a354b39d8e36cc0ee8e14a963135c89c54af84aa4c1c46854ad8c9e5242a55c12102f94c969928f62a95307a40f18d56a2e338340ee8da89a531b944d147df9a521f7c8b854a7853235faa52c2831d1d3a0e741827d05263602741cd93050e) (q (ReplayFast.packedGroup 6 0x5644377958eab2743fc51e558b956a562c4c05591ab12563c33884c1157a1a4485786590b4a2ad4357864f10d61ef2ac7c25f2b1b56241ac8aa706de0a6455455899576545cac48ab52b17088c51e558995760d6455384370d022af28c3c495092615948c355878c9256162db861cab07198434c55818a0a13cc0bf4359892a0a2c148829304f22aa45328abb154a3a5c99f8aab2a2e2ad451e8223063e0c741ac8972a787141427981829d2f125424b8e96a62b140424884f322a20e62235c4c126290bf61c182fd08d51e9e28d84268c0b03bc30247158e2a02b2393c0eb0e4d181620487a68b03160492593c30c091d26217924b0e921c9406251e38afa00b40f683bd23c63daaabcc1eb244d536e14994daaaef136489c552d881e2beaa8bc56d285953b629785310c3553ae2068b00a5ff124497f4f639c663d8c0f38bf2a12f135c84b54e985523f02a52c51b22a148ce4ed8467114534e669c8c8b1e8210347a55207876e545a223c5230992111c2864e8f9dc23c4c1478f5c9a7334e47ac840b193d34e6204840f1925340636c83508fbf1f7c680923319f20a4c69c4e83a40e3a0c7475207a94a481a4fcc61b179a27e28bed3e5091934063ef923305160a3c6804ff5876645f217ac5b50486491c7fa81fc85e70bd41795479805603d403b472780a21c9a3d3cbdf076e3f343d394788e4f093c04b8726a8f731d46d782231e3551b61dd8384a3ab194c8ea52d1849251b28c0c03b230147461a391d097bf156ca3d481b90362f7a810c49725a13f6e0108fda8fe308743f843878ac60e1a118c2312041529e2db952ca74708e49d150378abe40daa1bc03f286d38ae71580248b8f00fc98240a5814a171a7d9c5171f6546568ca8024a55b4ab4012546ba02214e43c250ad804a42b27fbd4ed1fed4d3627f934ca5df125497750e98d4e43a2382c4590e09185e30b93d8a6c702f49b152d189964b4288cc51122313f6e00f8fda8fe316cc3f851938a26464a9d2c51727490e1e01d8386a86b161c91a514baaae19ea354c6a922954fce28d8519202d4e4604c8fcea303158c8c081bea573015c92c52b3821a128c0228126a56315747b552a7a3e6471487f51f38066103407580ae82230ba40888fc6a333366c0f38d54a24f0a141448dde9ff32584701d4eb12c9373e2de833a99c31504298867a980b496c1038171032d300e6028c0d04fa300a654c55d2459217e1d983b0908b1bac1979126904f145c9f946cf89264ae207ec37906f60f9407e83ea81b7180419786ce804b009442280db10e20d2c012884501b621c42a1853d225245ac377861c81b732a42a186c50a7a036c30c8e031b9e209c42f8021003620fc07180bf19c132a6654884f004a0cf442240db9952213c0128845067a32a44278e030d8a373c413885f0a86008429e801b04b6036c40b80bb107e188c670c33919c1380e42f8601107d32a66e7882710be21b419883791c0621945c28ca89c071a7437385130cea3eec3fa905d243e20fa6e7c025208a21126d0c6ef2851339e2e98ce69a2b138c1f543c58b260f12668c517254d331e377912a9953067c40f4ab79bb2327c10a8e7c904705948cc4813869e51aa247c34f217a04ec9c84025804a123c427881301ca424c9504813902e2adc409887104b6208a530cda123e609f414394349047150c378853d0c3a4f6240dc37906fa146c9594813891e204c42748198a2a21b2409c83f0d8a217c3008813104620641659578903314f42a1862305a20084107802510be006c40c80e3017e331c0fa82551035208e362853d0a86188c010885f0036424c07186010a860b44010820f0596208c0a18cd11c920904abe8e0290471804849854305a200841078a611a2a32a40fa80bf04aa208a530d0930c021b1416885430a8e1ab4413886d017e29847fc830f19b9204e6e790931025373e0128dcea3f74ac48fd52079d1e41bca538e82a0df3a3c1478e829ff30df42498f0782f23fe256bc67b0d252ade247884e804b123c42782d1004920a637886de804b0b3c2a380250a7a006c09981db259d13be37982cf09ce4194a748ab72341123eac088272aee217c28e8379103e20a41f9886d0342205c56b8869240e214c22b84ef091e2e14432448f8a2a123c1c084d70a421e543d584110d5e1272277c51502ca0de45c284ef10c92b5e28a837910e61fd45c28521091e2192414d581104e215c41488691e0e068440b4829aaee207c31284e710be150c249837b0a7a41bc95182cd10e218642fd8ad7058220a2ac0d577103e149c951557790da55dc74f86e721aa21c2abfc6a10bf61b32abbc19f104e55dc436869f255d55de43284df2aed4abe26c831526bd36868f992af04f60a146d0557d8a7a006c0ed557b81ba3e8aabcc53d003604ec1a181db057555de293813b25b955d608a90649f83140c27e84d28bb716c42ae85db1f8248b2304cc171876085c6314607934a0c9c4de452b8c0e14ac3045573846a4032ab8ce4705b23a2aab7c7750ead55b6116825e8e4f16c4393556b9ff641d2ab4c553077640daab3c575282555961159288aac717cc2db85ef0a5e15bc83b861ca17708dc7f34935a60a1a42466d53b02fd10ce1d1838107e64edc85d8432917b233445e806d12692336035806f119955860b391aaaabf17ec364555d9016) (ReplayFast.packedGroup 6 0x54b64fb86e713e953be27980ff0a0a2c2c1118a85278205fa8a1c561161e197c8a18afb144e2c241dd89daa287450c5128afd077a276a8a1ca4f14560ed44ed4b0f8ac22c1c5198b0f149f0edc4ed45a181fe13cc12c862501f6141432d86492452196400c85a10ae23fbc021817e8b43140427984230b42292c5078a49146e293c1db81ed129d16862d08437042a28445428a83076e102c4ed45a1960e2a545198b0f16422c5410a83b703da489224ac4d309e603fc07d85050a02124496e8fc1092a109c32c856f07da44cc1ce449584b23e4407d80ff2a5a12544449143003253bc10e82151515125628084950922193c32c856922860e5c80b85c900221682a96c2591f2203fc07d8437126256341f687730cbe23628a1c49101fe1404279842704b203ec3c2853122860e5aa77ca0f14a628dc10b84371262295c0f6865f149d53ae29285230c3d4d76015935ca96f15a47cf94b709a553564c789a1287b1bac4d1528589be134a92fc51721b549769de817ca33b0aa4269496f8c9e0db44b7419180b606428c6cc9301e62f8a88fc4e307cd42067368c8f042a371a11dc57104763dba818c6a30d4e4c6c9ec858b03b6005c09e908097bf1f7c99f8e82978f2f1c5e486af17852af672d823f1c292aee77e8abb1d35183e351860f0dbd2aee16c8e5a9573368c13d8d90954b4ef45524a5d94ba2df255ac5d313a12ac626f8ab10cf21a42558c5690ace024a557c50b09ee137c7d786990b061fca556c2911b052aae007808c9553159c34c4a658a4a50549518a6494bb29747074aa7a1320562552cfe30aea50f254cc043038d29c612082491c252996281852502660b3427390bf29fe54e485b950c94bb07b46ab4a3d892e535250bc5d3206221ca2b0c5612a5a2c2a46ccaa3152a077c51948a183b600543104493892a124c8c648898922132426093cb26e201041f64561881653aa141cfed015d0a0692e8754803300645388561046a14142818495092e2224140827505420c02140c01914e2158411a8aa9154a00645388281050629949de8aba911300645388561046a2aa44448abb051e2a9a444c01914e2158411a85cf8a0a13cc9de81848ac30064538900d1576158400c93c114e1158600c8a710a0a13cc2b08ab10ad651d40c2456194ca00645388f91155a126c2b084cb0982056426484c10ac216441f58a17155a0eec248814111b1158600c8a71257a006453885cf277a2aec2b08aa7046a0a3c55445cf803229c428284f30b9e158400c8a7109824a2494586058aea1a5a2b0c01914e24af400c8a710ac2141427985cf846a06122b0c03f0922125c0a7812686b3155c0f0857f0b3100661ac8aa70032218cac044218766024200cc501099213cc2608a17233a28f4557801914ba03bc2b085cf0aca15a455a8421155a0f9c20483b71141173e8ce8a170b9e077c54c8587036215841ac8aa709821814132911f0d0a4682302c6590c9e1ef22e7c561147a2abc50b801914ba03bc4424561947a2abc50b801914ba03bc026802d0c0a0ecc2e792870ac1173e8ce84c1099228f430283e70ad2173c12c8501003211341ac8aa7142e140c24a849103be447c54c8587054e497c0ed86db0016187c80b85e50b9118162e78259147a2abc50b801914ba03bc02684c90a0211341ac8aa7233a00b410885030d16222455683b7250a077c54c82a721221b6c2b2861f156a181455c488986b22a9c8ce868515761244a3f8045053a299200cca3d155e467450b802d0ee62a640ef804f0ac21cfc387801901ca01cc03b814107660edc5328aad008a4c5200cca17233a1dcc54c81df111200b42b087410e061cfc82a8a3d155e173c10885030a02125424984910992099432c864f156a2ae422585c90aba2f7ca3780190b422ab420190f4911328f45578359154e285c2e7850306d60dcc12a8257157a1b6c07c8888947b0d64553919d142e14142818661147a03fc3b9904115322aac0ef826506e60dbc36d830129de24e251eca170b9e0d6455385050996297451e836b04aa064c55580ed031621ea51ed19d0cc2099450b8a5d233a0d6455380e5147a025ca9e81df15320a8c5528359154e0a1c3428abaaa7b285c01685cf0422498c2b0519d95624674a9e8a16a33b285c01681ed0ac21d043dd873f0e1e3f4c2ab85cf0422562c55795891572467403b804d009e297491c8a98a33b194c1d98a3d2b1e100c057809714ba03fc8ce558f942e0eec55683b32b1b1244a9d9580ab130d645538a17005a155c0f685610e7e1c3c3a087bb2b162abc2be958d2b122ad43138596ab1b15f4ac58aaf00ee1664026862d14ba2af407f837316b1562e1de8077009a013c52e8a99202248e42bd8ab90c5e166232bc5650cae16b2ac4c49107660eec556841b26e115862e7821106b22a9c7b585610aae2aec3428ab0aa7b03cc51e51878b06461a88fca1706b22a9c0f6868b1561218e24884970ce7053ca9e45cfab22173c32d958e8b9f0d64553958d2b221a2c55895932b122ad4ac586730b9e218c88f55938afa2ae4328825e8b9f17342d885cf157219444bf4863ab1215840d384910a5a19d4431511f86b22a9cac695910d162ac4ac485610a02124427987390f86564c0f081ed1532285c95c8ab90c4e16541d995950dea198c55783b5155a01048a8911eab2b))))) (q (q (q (ReplayFast.packedGroup 6 0x34ac6ca82851d09277606991348c1327747238609042a3672181c4f906053a46270814f291928865108e911b220a4c75b4a219442368c1438eee98a732741448c52a2a7013c2bf91d888f70df423d514389ea13e4053513f86f60df42258024a1d7434c22550d9898a1a42869caf7014a113284bc511212d4306860897a88f70dec23d8024a06340c49818907066a24b2398c7310319433e36389a488f711ec22650b5840e2e7c00a801d0a7215040ed8275056941ee27391a1026641947b8949aa0634c0c4865023807e4a2c8df86929a17342c6868e4b051238d2685cd0b1a2e09ec71e4d0b852a09f46854e93a3da024a3b7d0b1057519162db86450edd2ae6a328ab91a053976262892e94eb09f453a4d4f9a9e34ce6998293052a340a699cd33053a368a69acecf1a560a746ca4aad9a6a2ab468f4d3584f209ec67d4be7a162526a587ce8b050e3baa586c3f322312c2e47789309613161ca4b4b03856a162c99e417180a6037c06e817121d6480a578d02d24d523be477833d15e12c061b6942095e30954477836d15e2508491e4af1868623ba54fc53b204523be58088ef153e095412b894312aa258c91e893928ce145437188f512c2257c2e9867515e21a745f3906c960341144774afd8a1213e49d348f791ee24f419c8966926724e447a833912c923be54f8371059623bc0be89330086406c297933d056924ce021933f0a66406a477ca9f05962bf4378893311dd2bf654f837105962bf456aceb91b4a2b5414982911df63dc469a4afd92822bee187896295e31bc44b24ad59d72369413c8e92953f0b2c1908374950b40c436d4933a3b604ec0cc8ecd218a4042477c8ef126529b685a9110949f131c7b94a418106055a51dc5070dae114a518c0bd222d28b6516811f22a50276097809d21d528be28b916e82b313e427b82a702b128ae09c816721a5289e62c8d91042a38fa510c27904fa377a48ed461123a28840ce8912944351840d1891c9423088c9534a0f941e28446b7821d183528461118217187d283e63e8db7042a39724eec609043a088c6b5499989c61bbc86c496f85820d8a48ed461113a067c43d49018c4e49d2470c55b006a0e0a46cc09f01b916860209314892b12541978331120112564cc832d12390566151830480f3134c280849109e603fc24a85a100f2056451b914913ba109a0acc15911b20114ac048d98a0a13cc510817e82b303ec50780ff09e614040ac815f008a4c5447083ed084e1dcc9148a3b0032077c46c8931042629041b7825e91b3141427988d880f3168426984f301fe03ec282850112de100c213922900322774ac08045262a0ecc1f68a21027e057c03c88d98472060a03cc77301f603943458079142228cc10a843680f3026401580790e2b1c543854079805601e403a88d9009e10dc10a8a6c94431244a0249dd846e3e424bac55703da3daa4b7c5a109a613cc07f80fb0a0a44cc470c491259a4c52430c5b5048607f22d0c49501f603fc07284d30a0213cc96e83e70846450c2d08afb144e218412a88e116120eec4b7856112ea2c2a4b7d229003225ac8088a9f03ce255c4988b0d042a54a42b88a8492d714bc941495783ce090c9ae48e184aa03fc07d8a270a0213cc21183e711c215842b2896b2a522c32470c0ff0ee62a7c07d8a2712de27744ab807103c623841648ad490c303ec07f84d30b42289c57d92dd092a450c28084f308460f9c43089db07762c244f980fb01fe289c3b98a9f15f600d428084f308460f9c5108b0d12d62c2c3148b0f144e1a2c0af8ad5028a078c460496b8ee62a7c9148019144a2a1411b90cb0a7225aa512c09903be085417a4a2181ca160c8658a8503be433c83d8b0a92df03fc3b98a9f01f6289c4b7858321962a140ef895492df14042258b0d13de17fc4cd486181f603fc26985a1144e2bec96e849522861404279842307ce02dc28284910ac2103c42a886110a227044b78a2101a20334069891b033e540446d4a21932e278c89f870504720d7c570496f8a02112c58689e30bfe265a430d229003212441dd8381161221843b99187153e2c34121899e90ab27a41c08a028b434b742698495228603fc28084f3084603ec1f38505092e28c42d08a21144a0ef457e88550ac2115c23189fd10ce461c225485581f628941de8afd01fe1404279842313e648644e1885513de112c069899b230e247c580832d0c6e2bc44b78b06944303fc07d850109e6108c20583b7076a28ac4f980ff0a0213cc21180fb2432270c42a89ef0896034c4cd9187123e28bc1968637144225bc5194a3184aa4b742698495228603fc28084f3084603ec1f385051462293ca678b06949f10dc52785612452006410a91f11505293e4f9895510aa276c2c986370c622bf45809187160528c607d840b149e276c1da8a2b29de28cc4f988550c6e18c45179187146153be28284f3299f0dc40c1514381fe1404279842301f60f9c28284971496283c52483b70b4209542f98a53081225d64ee89750baa277a2d0c9e910a2270490c89e301a6455448d819f299e236a24ac4d309e603fc07d8501092a0f9c21185a12286292c5078a531492102452751439f82134c24a80fb01fe0f9c2d0850109e6108c12c825b228610dca7785611386276ca9e8b01076e28baa9ec4370dc6087400c8af70db2) (ReplayFast.packedGroup 6 0x1c443e487f812221fc5e452f791be4f1446d523b83ea232a05ec0bd2b9523365768aef123a1f6e27390bf20ca1d1c2d59510817b02f45768aef0fb624749ac8259119945864e1946713812336a5e8e5b119a067c97e928e919b263c0fa89728fb7139c99e8133059a41947b8959c817b243405e8259120e4bdc47d40bd923a247c4868913120e0c9c77e80bd0c26340427b85070a161f6c82d88cd22c2246a05dc0bb021653c48d293a704b648eaa78d0311dfa46949d3825b2b8622ea05dc10b29e2096c05d44ef80da253a05dc4ef017646da91dd23b01222f24ae6819d2ba301c445155cd90f201bc46d54f1a9e2042a8b0d161124d570e1b580911d8e05145e440bb8c4a4f641a286131dfa096c06f833319be02ec44a54f1a7b2184c12d80bd920e248c06f887b017a337aa33d161139d46d608c84d923694fee10a8c78a66b4ae470a531d9672143297bd4bd25ed427e33a8f2295d7021c3a3440789ce519a085c10b02662bb457784e7217e0b3485c94f12a19042e84f840702162bac49595cd1e3e247c494887b08ce1014789410b880e427c290825502152bae12a85218be6532478f410ba36e46b498e933515d614542e991cf1e3e1fd40858520a63b22a40ce88de880b5164a33410ba536042c2b794591e1210147894407a13e4c7463c817d022a24acae68f1f123e4a6c2b6856f02163c2441984e30816101c493911912354c769fd909f15d6067c46f88d311d2239c43985d30a2a4c729fdc913213e2bac4e189d113a626ac55a8515239e4c7678f87f50a424a6c2b78c79080e3c228dec51527f5245e48885d3122d427eae5909f237a09542f951bda37a46b499585f3263a40c44fc8efd1e4217f4983509fab963c7ca6482552b8646f48d690311dfa4c1c2fe8f2118f203dc0748f13213e337aae7cec71b6652cc0f492b91791573649485d3123d570e45888a90ba622baa64d5c3141253244fa4ab5956a270aae1d5c312fe174c4bc55cb86a240c477e474f8a661d3aae4c5c50d591b2622c86c8ab8f316c6c982231d815716108894903724f046d955c38baa17644f955c1a76a56a2adfc69d154d56f62fd899cab774af40e0804302ad507ea1a950ca13336b413c8e9493af275c2ea85d7138d275e4eb85d9138927366d78c75042a39624a2c42702060fe484c42e9859e04ccaa794dd283e42fa171c2e305d20ada44dc4ed223121fe4a2887f00e2226a4a2c06d00d625124c8c9910bfa17ec4c64991939a18044c850958c02116c05e9094ab4351345e4535b9f564be2715d35b2b4224b205dc0b901764dfa23dc02501a611ec7155481881e3c7aa36c06d00de2322a34c45928d141260ef9048a69b053c9a652ef8a8e4bba7cad13f1f2924062a88900a8931554a364a11812e28428f9c22323e5475607f91d4a0df0afc83752718c5e49c292ad2552901373e0f3944892eb00b44ba48e1881e2382119c2331b9d54e611b91f09fb700547ed552581fe427a7dbd5171f6d53c627294f0a93314eca4c54b98a5e52e2a34c6eb28d153860f39524a9471bbca9c535f863e528a9a6c15126994bbe23c92eea3e7025c8f94607a926181a938c24924e13f7e03394e0954f13649af4581885e093c2c0460d82262a9a2e4c4811fbd081630682050b914f5629193d4a59b11042694aa7825e41845534ccd86f60df496648b99d8639041248ccc916f22e419388b6a81b137c33c940c896712447f084b2ab73281c3738a04aab71244aad55b78ca63c4aadac61325393ece2488fb30a2e446e7cb911aab67137c24895b3056d5576300955d243d3ff624893b51ff956cea4e82bcab6327cc37589f4ab5f47ec21b55ad889a0092ad5c9b90dd626eaa03c47f280d56a67fd85ee8867135c22b8432a2c30e04784451d8a3a4582ad3c6e71255569617082e7056d568e1f782baab430cbc1988906ab2304bc293917b299e5644013559f9e1636a40f08e0ca50316ac2719280a9270cbc195898681b70cbc30080db2926487aacec3ef05713e6e2c48f9a900712dc401559b826201f40af5591ab2253123d6d24307171094213838b0f5940fe34a903f0d3156668d884a0ab2b15948485255a4aa5652acbc133059a537415b559594121b9c50552438bd6490aac9c3a308ae4322884c45d221107260e4820a9d9b0d3c7665543898e550aa95c57d2a55550eaa186daaaff14ecabf4a6594ca1b62ac8c5050325563e70786331c2156360808424ab1715a47cf9502ab13138c348557f8a821872320c5930c810f1622e83c4aa7b16242c584d30d1a0aeaa94c3bd22a5540649586eb125118f62e9863ca9df141c36c54cfa2f6035c01347f78ef2172c3fb45c987f61722a64c5d713015236a32844a8a7f14fc2a2861ca8cf042c94d52eda5da1222a32c5070a120bfaa30c5830d31183e30786daa84350c436c540585961bc4542c34515094e9e37984eea67b0b34a1f5303810e16b2277c2cf09ce511c27750bd869e183c85e52dd80ce1d1a884c0bf221113be277907a8c0b15ac30252cd88a60092747ce8f1e263b84145828d1b964ef46a352a7a54e4b346d58225183d4b36110822318e14a9e64a8dcd043e3c52941c1e116f549d619b957e878b136c03883c49c43017c264850d088e5322308c6111c4147b60f08dfaa3b32f246d981ed1e3145be10e8bb29a57)) (q (ReplayFast.packedGroup 6 0xb1c6e78211257a414a6e7c2c704223c8478f936d1b9e396c10e8c78a6df0ef4a704dcf97923c7c05d8403038a38547f38f190aa2189c0f38dcf18f200aca5993db19be039c04b936ea96700ac0f3851708323fa478983b301ea454a9edcaed15de579a9b6c2c720a73c7c6d9901f844631e26e7cbc927b63c22163cf211e3e02ec20182c71e3224043e687cf1f8a3f348298dcf17924db470a901f1cb6218404c8c78a03f559411585750aee3c8c784901f278234ea9b6c03f15da2bbc0e280571cb61e1c66f80fb20224c84046813309ca40b26e7d0531e4202ec20189010fa23f4c3e78fcd02ee1f348038aed15de1e7c784936d1c2a079c6e781a924963c4ca6f824d19be104c20c822b1dfa0bcc92d536d8176100c0e28e5b18f2026401580b2a0a7414c790522798f240e60199038a0a702ec20189010f9e3efc6d987d11fa6189c2d890531c2a078487f8c78a0a736cc4ba8bc90176100c63c8033244e02cc0f580971d8e337c151949f28bd0b1e78f82c72b4231e479080bb080600ac829822b1fcd0b1e78f8f210176100c6d98c7900660b1c829ce5b013202cc3898fc50f0e49cc66f877329bd0b1e6d980bb1e423c7c1638bc918f200cc20192691c2a414c66f80970e4e02cc789871702020f8c7df809121fe52cc342814f1e460a7469d505381f6014c04f934911b24db4936808d01224494330905304c917de2fb946eabab0b3c04842c79b6615747908c792baa0b1c70a55d5805a02ec20181df245a1cfc7e995d4858f36cc016855d0176100c5768aef0ee6161c66f81db284a039c03180610e2e52fc7df8f1321fe19840f4892f1d8e159c16356018422529a9b7d24b26de02b2affc551120252fc3e880031fa602c2afecfe31e1157ee10881c08c9b0f8c32655f9829e482aafbc02b012e1c54a255515aa2a1e7a9edd45d0f3e4f6c92655f5805a498c4ba505b811a014c82d54c38ab6530aaf9c3d51fd5193632695caabe3155c2bf83590f861f14803873b03a600047b555ef854e3bf2af6c66107c64f12926c627249957160158fd30e1e571405551d7a896475c2cc4fd7813216cc69d85dd00623f5aaf5c1e106b2478487f55e984223e42af3c22b013e1e92af2c571046e4a22af1c2112579577e04b95deabc308ac57b55df81d64d92aeec2810f0d3f3e01a8fcf0705576e07b8f12abb33fbcaebc04302f9575607980b4aba703d4205922eab97160c86555c5800a51e2a88c4f52755531e6d88090a6cb0ed49b254bf816a3f54a3753c5820212329b2c40b0aaa48ba91dc551081e531a8b1c2110be542e604c809722c6396a82dc0e919bd2a7e1eb8f0890ff2f246d991d903be15948488e14858f0a8c843410b8ad243f40c240bb8216411405d410b8176042c54f887f24764f140b6905b15da2bbc12c93651d8e417c85c82c72a22146426f94bf0d32193ca6f82b307dd54460cf9510858f24e416388d0a173417c2738133217e505483287472172134c7f0959d0cc2193c086811f01f63e541d8536584b20b340cf928f2b96231282dc94920b60964ae2505b9d8e417c82d9161858a235282dd05b26ca4582ae2c97305423a6cae28d3b28be0a248068f22ab9706e46d9952fa78205f29e2d23b10fe244c47a8259278a0b0476353c591f623d41538e15037236cc95e8fe71792079c78c5163a452337a54fc0bb0216096c43f48cd8b3a425a43fc87f119914862218a468217458c05d852118f205b412a810b01fe03ec0c193751e26146454f89c3123e067c3a388de953f102c2068f0925e63c7a085c0bb22c6148412a923b02da2a7c5c1810b278a060c27a851925864d1c78492f7033e270ca33c9cf070227029e2caed15de04cc82d82cd09ce4dfea6e959ca6b3067c4684a9f864a09540b68929120e244c47a8b83125a17f479094ed153e4d6445d82c706c61ddc82e884512554d6690789270cf6427c4955163a2c602ea91dcefd24762e0c71593cd13a948ee4898b831c55458e132887f867a4a923edc2c906e902f62aa94e0817702ec05e93590fb604ec7d18f7304b203ec92d8bc918f205f472d887f1d8e0514468923b11a521fe15393c11c2a36cc10a81df12611f6e09d8fa301f61d1a277c06b09dd02f605d935926fe059c57793c528ce21fc30380bd1152225c45987db10f254bc72d933b22c6514cade8c7902fa3c7c29892ff081e46e4784552f8d423bf444282c71d8e0d8c15387771c2a417412186cc817b21fc30393c503461f6c46f88d311d61a8405e952f2b9502f605b80bd2baa238a43fd3c5212627544e189ab113a0cd435087db11aa575cae9887eabaf02dc4e580bd2bab425425e9116aba72274a97c4772ba51f6e5768aef0fb5519e89a80baa78b424c5768aef0fb64f129bfd3590c4a02ec849834f091e54bc77e861328ce57549bf91d51e254dfe9bf83271366116c4da537f9336116c9bf55d59386272c22d95b6aba702f478955cb81222314ae68bc8ab87517478c54819e12520463c55bd8b8a514a90cd21913c6118c4f753598176059c9ac913d02154d6605d89dd26b154469a392f71e1153c623188a8a8cf227444b832711294f164c78895034623429acd09304c9042e085861f1e42280650085fd2b79280650085ff1349042e4fe8a0b0c3e3c8430089a0817b03dc63c40bb821602ec05e48919122) (q (ReplayFast.packedGroup 6 0x3fb6aa286c29faf142c8d54cdf9fc623e24d3d277134d2bb686e9230953f4374044487f805601da39dcf930d211cbe92a8647aa7e1b62277ca9902f9107e9a1817c87071dcc0ed833d00c64cec22942c7966a2f0c2078bbc834f05a4093418f8d261b64351914a82e316c42c0411789de2312082d059011102ee1d9839a8077045c082803b2bca08dc2b88bc91fce3c6405d81e71fde385400592588177045c082803b046e3f9c78c95e5179202ec2018c79217200ac1638e15009e05c420d8f1301ea0ef4056936100ed05c605d8403020a00ec11b95e517923f9c78c8c7921723c24a2e855501e648ba01dc117020a02ec2018db302e2069c5e492b91c2a078478c903507660f8c1ee8f131e12063c01d85630706396c3c4871d18f206fe10a9038834f36cc2db864900ce077c8ec887f1c2a160c3b98f870c3905c66d98105022e02ec20181711792069c789818f1cb631e4019821520721c5c7df8f6b037e155c7848f1907ba40d20c7c105022e02ec5768aef045e48a4828818f19be31e404a841f01d6529c78493651e31069e08281170176100c5768aef083610747848c79031e396c10a9039238a06fa0c7c5b70c9208bc3e093c70d4e53b42f741719b66045c08286490176100c03381711c2a013c0c78f130c8e396c63c82152072069c38b8f190e1a15942c194790c9b0ecc2d64647820a045c117922919be31e4a53873a831f019c6d981050176100c20d8f0918f2158c0c78e5b042a40e48e2922c831f041405d8c79083a045c3248aed15de08bc914905119be028cab5873a82e3019c08b81050176162cac383f502e248ac0ed4171820a045c2c595870c9202ec323847118f2337caca873a820b02ec2018f1f020a3c642a88c790c9a063c5e481711e26109431a85771f2255949a182111fae396a0b8c117031e2f2495c8e150c9a00fc05d8f1f18f2100c080865302e21cbc66f8e5b012e090410e92730eaa3f4c7e180b1006a2a7c82d418f831e193405d81171e3e041478c8c79080600ac0f381ef1c2a3b1c91c81c5054e337c72d8efd043a3f0c7f6947c831f193405d81171e3e041478c8c790aa2100c0c78bc9257200fc70a857f20a63c4c21286350aee3e44ab282111cb616cc81285dd19be1f3c07d805302ee02341d98598a0a74ae470a81010ca605c466f872f1cb6373e2d9821d20491cbe115826082e3194c08084432a4a4b9c132834702e1063e78f81051e3231e42a8802b1b9e38540c78f130c6a06a607a9528831f041478c8dcf1c2a15fc05d81171e3e31e4015864d08062bb4577818f19be025c073923b015a3c2438b841308321bfc0d4872f0496396c77e822b05e647da0c7c1170ca602ec78f81051e3231e4015864d08062bb4577952525ce578472d8fc30e2e1bfc7e681a90f3e08fc7848efd082610640c786d70a19373e08b8f1f020a3c6463c864d2472071466f8e5b0136039c91d95fc8c9b041478c81171b6619348ec81e12669193605d81171e3e31e40198223080643fc39f8fd3207202cc05a8e5b012a025c3108cdf2bb6194ca92912b25cd0b1e033858b2472076c7c88cdf00963c24a2e879f005e1e24388807701ca03bcadb8260820b3c7c08b80bb0c9e160c63c81052196193408b856b0392396c2c1864f21960ecc05d840300563f0c38b8fcd11c257f2082cdcf0176045c1638e1518f2193c78f84031b66088c0ef8bc9020a396c11e85b320721c4c7e2871b19be03ec1304105858e38546e78db303be2f2405d811718f200cc78f82232b9e160c3278403148e414c66f8f8700a2025c2d680b30ad21c5c0828f08a0a7291c1fa8bcd01f6014c290809f04ca03648e984269b9f02ec08b82c71c2a31e42c1864f1e3e373c6d9856b2196072472d90530c9b2f24326907587ba1092829c0bb0806013c01590530e2e3f0a0e4c22b0b860722829c3b31f9a1c3447094791e120f547894dcf8176045c63c85830c9e3c7c2018223006643fc39f8fd3207202d40598e5b012e291c66f844324be3c4c21280f51f622f22082c03b02092c2e5858264858f045c2c1864f01762bb457781db002a018c030892f0a6215aca76861d17060fd4915862108ea08f413041179b9e3c6416381172bca2f2411b80bb08063e4463c8f0928ba42e42aa922f2ba60394789865d04c1373e16390bb022f36cc08b91fd1b66373c16380bb1a77414405191aa8e773c6405d84031792476407395f7077a517420d8f12870f013407780c4822f36cc05d8403022e3c642ab83871cb61cec70a81e118f21f2e81c91c524451cee1638f210b6a373c05d8403126207ac7638c79217240e43898fc503fa091caf741a78176100c4ba81a70e7d0e1e6d981171e32155c6e782c71e4248a466f83871c2a078492587450e76488c63c43879b663c642ab80bb08062bb457787cb20a231e4006801d012a00cc05987171f7e3dac8ec81eb1d8e0a8c15583ef28be0554a1341179b660b1c79080bb0806045c72d85b5070e537c63c90b929ae40e21c3cf210176100c3b98cdf0f0e1d540d3cfd3244d045e16386591b66373c2de9074820b3f340d38377070e002424c8105022e19cc69d4dcf858e3c8405d8403042208bc2f48c791cb642e42da90390e2e1c4c7df8fc503fa1e1ca6f824719be3bf43b98f190aae25d49118bc903d603ec8208ec6858f) (ReplayFast.packedGroup 6 0x3c546d58a1118e147662a885571b592a6e7858da903da2efa52fc01914be090454d514b92c6252437389649bc7378c65f823f1989378e12582451bc533e668e8d8104f633e268ec279052234720a5c4d3021304240a5812699a7334c70482411c9d42be6b68d57048232ca6d0cda12435396612882451cb142268448dab16ca07bc6c95089a11207a40f58bc0a1133afc0f68ba890b73c5c72a824919b10b1e16394a910b536860f281e11b25337607480f3168d045e8448c2c80b7016c08b8c3d84ae54ba52acc75187a09245fc485998ea30b41218c3c822f016c01d8da10456096432380b124de3f8c08b866126d6337478141179fc649bc0588859022e49bc85794fd14aa2214a8784e328b649dc1f550af807e49ac02b92312295295693794fd217e5594271945b14aa24d208bc0b1202242fc91394371fd6045a42cca7102fa4ef43499343293e15dc16388590b2e22144b180f30d5e31ca2cbd4910b2e4d847084581a6d63c342c08c729b4354bc02d4cdd8cca4dac66e8ad7881631ca438d5b9139d165ea4882c703ce3c542078c7080b7189401d805b0cca537c56b821104b2095c32388711b42165c9358057217e14bc29d809101120f841c890ae8b2f00ec9379237110a165c5e093e719b1165e8ec85971966039c5b245978aae488c3a087bb0b2e166c2be83b32a1e2f1291bd2371e2e36ac5e08cd903d2094475f82a71de948de91b94d703da07ac1538ba8a9af2d940f782a71b2548de91b81ed178a2d1c1288bbaa46f36bc65982511b49476663a8c1929ae2cd26d0c0b100ba404491b90bf11b214bcae6847701220e5c08bc2c72aca045c4424871a4de02c44388da11c1e38446168e131aae103c2be92971c162df41eb80412a2602426d0d1fd1b4121c6a6f809f10e206cc0be91d9020b014c01e8104a3b3297485f91d8a9af15f494b4da1a11254b46d091e18afe155c2cb91e124452976a6b8a5ca3fb54b40f08da19e2e093c66c4ad780b6537c33280a523fa096c6d08ad728d60b2c8d2941108a6121a56bc43728f6526c56b9421219e4c1cadb4ad7886e526c50a94df014a1e1492d85310a8217140b692ff2ba2093456b55d1a19e2b5eadb836b15ad573e66d8bf9044632caadbcda51dee519e1118c6aa3fb016c6d0926f016210dc50a94df0366199412e810101fe120c0be942129361dfc85f95cd2a7647f4153885b06c2519c46a8145177947f6a9d926f10e202c409c95b723fa125624a89c0ab9b124426f949d0d3156de058953b01b247f466a82511e095086844952d044650826d0cda129bd508678d824f19b53e0e36c942928611b767c194310db936866d09420a937526c70855af8a7642be33d90aea9af535c0f081e716c956864f586e713d94a5e2ab81ed252e25d2acacb8f0f0e2d1aab2d5652ba221e2ab2c06b2b99543e85f8116a9fb2e3c5e28249168d49be4c7926f1345476644291d91189535e6d58bc103be383a942c491250952467808bbd03ce382a8ecc1a312913be677c91d91c2608fc72c4ef99c9e3be41218e08a437383c6ab81eb1bf5476612682471bc50366a3383812b71016e330913f00b6096412d843729be28540d980d915ca3c3463985a50b565244058840b1e060e5c1cd8519001a1e922c0c40b1e050366a6f81b300b6096421b825b0cc244fc31294d72436543c3308259086e537c05281b3142a096c89f878524b614c42e2816d02fa4bfc8dc936b29f9016ea6f866101b2095c21b80a5142a016c227858119b63c6c7868c731b5a03ac21781b91105160612b866100b610dc89f86250b0216948ec4581a43616044cd949b2112088ca96cdaf049e32caa4dcc2d0446355a8ecc0a503661dfc93382cb002a3e7410391d902da0cf497f867b2b2e43743ef508998ea093c5fc405b814a496c04f949b00b6017c225908901bd537e11e95ae81b3036412e54b39e1a486e6d4822318dd03660d98661227e03647868c730b4a16aca4880b108163c0c1cb839b21fa146426f8fd1001e34dc9bd86851f8e486a06cc1b30cc2535ca6f952d0366198489f80d900165244a59552da27e1894a87c58129fb524405854e1985a03ac65f4581a6d610349068c7518322cd45fc8c2d0b621602a6fc66129ae06cc6d48e0d18de537ca3c80d900a62efc0ef80f31109537e89f89392922077c0588bbf241a4daa06cc09f01b216ac0b381b3227e524405885a526d6042c28c8396a9af499c0058015285652ce05885a50b560e6c9b5d36b081a1024636458183be1602a4dc8d901b2112c268908894e329c47098de3049232fa66ecf0f1ca609241218cd70ee63832538d49b14e2090c66e549b9cb2093c66254799e1e093c66b46158c2a45fca2fce8d10d12716ad889c4a8bb56c44e15427812e039c91d53db8afe165a004c10700114db600a800d011d497e7f5925f1fd14d862078c2ca66b19dc7d752778752076a48ad501122949ce29d94fca49708445cf441fa9da107a916cf9111f126669828998a44f138c8a5804709c6516c01f914aa3fb3bc477b840f18d5476619e8fab04e6526a8e2c5272a1d452e98290aea257444c7d1487190e221b4373884ea177444c0cd50b9a1ba076a82dc0150415414e06f912b248140de7e69036a073170c2c58622a04b00fc94c40b59f560ae2058d52d1385000e05880030169)))) (q (q (ReplayFast.packedGroup 6 0x161c4fc817d00b609941ba9267002a161c02d826507060cf4244820f0b0214c47c990fd07b24682126c01517061882082c105049a165c0828cdf0e5d1cee28d8fe327c91cbe126810500b61cbc39d89c582fa4ef44e2836b1beb54fc36d49c5a30a1a4c27195ca8e77041402d841f0e5f191c02d824d00760414130822b1fc6269c4f98ef90b020daca2c817d277a1a522cbc2552a5d09360828cdf0076016c4b09075020a27147f18581020205f454c8596820b00ec082872f049a146c6fa82550e7537d68a094de8e77093401d94df020a016c56b8260849b1cbc01d94df020a016c1268255014a47dc57b90270c3e2f344b083ab2586160c52e93c508990936397803b29be041402d85c304c208446fa902726764904310824d24ee4aec36d92030e75093613085830c3a49241268e98a49323bc96f8dfb09ee4c7a6fac2610b8637d44b092278b0642ae1658bbca14342848f3472f8076537c082805b21561cba8a0d1e723ed42ae56b825e8e5f00ec02d89c520ea258439781010b024834855959e8e5f1cbc01d805b020a258452e868f20ea49545c1896102fa537c2e18a5d0b06187443494eb036649043108103002a4b7c21f86fb09e6134c09991ba8e5f00ec02d89c50e5e258239dd3550e76489a83ac05b04c91ceea2c873b22812b5e28d894310eb4b7c310472f977a37ecaf6920d15ae42e2126d5ed07a21132082c6470e5e093412a805b12c2041408b87db05962ef46fd809107c641d208bc25506d649dc6fd817d11f24924a9041058076016c397824d29be25840d98117013e4a9412a836b24ee37ec0be95ed227e041208bc03b00b61cbc126896104aa22bc4d38117254a0dac93b8dfb2bda21d2126c72f0076537c02d8437293651ec7c189a72842093413080fb2b6e0dac6fd89608e5f00ec02d872e90eb03dc43a5411a822563aa3cc8e90dca23aaa32d3e7286d2ba6573862915d150de78a86291e2d5046a7186331cae090466d53e78c5a18cc78d53ab9e023f6c3b985c12413162c91c81db068a018c36d85070b7e48229b5d44305d145c684488eea24742e431b8dad1c22077476050b9a2e23af24ccc9990c6e42e22e0c5830c3e186ca7685c12246404a4ccc999177d494e1b59252a6c31624226527786d62ef447752539bf623ba919ce0d1ca6090c787522b90961bac435521b85263c428ecc469246537ee8ec954d1bf547668ec81df2952364a8eccb6503ba2ea2869d0530c5242e66d68e1103be2f0a829ce131b5e077c5e24fdb9fb63c343198f0a9fb718dc31c8f149e033c0478786291e193c0631886371e35016e780805a9bc714bc85c405b80b6146c01d94df1bc6095c21b80a5142a109c2148fdb0cc211f436182cb0d2540e615390889fb7146c0c28fdb0a0a1e926f1c05b0a36484c6f1803b29be414c81c848111b211f43298647229649bc47c923700824bc246cc05d11b140e690984270cca4cec5c190389bc7378c780ccdf00b5378e02d851b2426189401d94df1bc6096c12b9063086e029406f949b084e573c329866108fa014486992a723b2547c52e95d51779378e02d851b1e0211f46f14f018076016ca6f90532116194c2408f00a1a750848f3925a9e0300ec3238f012295422e28d8de2a0a706cc28d92b50cc2109c21284fb0a124cec0c285ab008a1b0ca3f859f0d523eca780ca5d298e2ef26f1d3ab084d36861fa922a99ab56844e04cd38776545261ec52712392ef690d8da11d7e07746d549999b52077c70648f19e0a382c1278cd4917b002c29781da91232efc59a80eb168d21d6a3c8e0c8c4722f44488874867f56545e2405b867e30f402d41a98c46266202dc33f00b6193c32981a9257248e47f188f11e163ee47868c6f19ae509c77f48f187d22b5c47889db13333c041de8bbc91e30fa456b862313b506a619f803b00b6193c329862520a608441158259035200fc4788f0b1e1a394c706899924ba3c424ccc57f0b6615443578f7b0f9a1f3c7e281770e36165466b83b3211523c601f88f113323f8c56b4999933202c256bd36b1e064dac56b48f1807e024427389348c27378c66941a98c4a3f8c1f4861303523c2c7dc8f0d1ca631bc77f855507764dac04c8fce835323c47808f0318da382c5de8551005606a2309c6132921414ea97833e91e3188c4a7461387d2165c4ed86230c263c2a311c3b5076e2f02309cfb903ce383219fc03b00b6184c12b94df0b86082c00a925904ae10dca6f85c30416193c953825b2936188c12b843729be2bdcae780510c9e4a9c8ec91f704b6194c31288852a3e092cadb836b067e504486988f08c4729746d08db12405184e01d805b29be170c309858b0c46452c0ed8b8324a5188e2c592b90b86193c329908903b60a9c15180150c424fe4a32922b0c45184e01d805b29be193c329862526c2452c30994370076537c12e9053042249dc7858da91c1a47846375277a4ee4f9a9b0d4df0c9e194cacf90ab0162184c9b0943784b252f29b0c0b120a64d8445450aba86e42ac60c81e1081a36b2a1bcf15081a31c29b0d4e1183203ac66cccd903c232ca60ccc1903c231c2913ca5d27ce489c7858da926c238329f3cbf9197e33648f08cb2a44f297491391d927ce30646ab8b6501d600aca9453e7a6c238445088c2ca6c347842bf9297166949de0788884a44f) (ReplayFast.packedGroup 6 0x4d241ee92b6880f08dc2f68407209a26bc04888ee880b016c69d8261046e114c0c8840508e249dc704cfd70db511c62c1903508e2561a69dc05b03220954ab14d3183322472478cc6f01e62efa323cf0b177e0eec77f44538c5a016c0c8864711e248a49738d3101f6114ca9c825514ba10dc90289610c722a7a229c45304be08dc52e4d31832218b402d85b711e2186c30f83ab25ce191c13282612a72508c63588ef94ba23ba635c091264225ae271804107c923c6316805b032216dc4788c6b04aa187c30d83ab21f625aa635c05b0c8e18b4a9c8c6b1ff132fe5c7821516c931ae66c873b01d23c02478c62d24a9191e02d8645032118b602d86490321173e26f86770d210dee1bd837d2b59064632388f118d6064402d9229046249547fc8947177a34c48fe836b1c1e32fc704862d0b9d23c602d81911bfe016c0c888f10bd234ea701c03d2bf2485486e801700b24a1427f87d291e3016c0c885bd045e17d42b792290cba31ac4d78e0304b602c48a5926f2b3e1cec20588f09c07016c0c8822f1c063a648284e038322016c914865d18d6297407788849a530f7402085ad262a4854a5c4c6b80b615940c885bd0cb208bc2f74935807e24d2538d1f100b5064602d8191046e15c4aec49a79382115c4e54947934e34a44d246e99166195e37388b08c6315b4a45419183221ba432b825b04aa10dc49c8a7101fe2734902863112c1195e37481910cae251a54fcdab18e2085472a48599b4a393c10a8c6a8caf0644374805b0cba095c21b92051272216407b88848323380c374819104aa10dc54f8ef914ba06443748255086e380c54f8ef920a63b0c902805b0aca195a77cc101139a4814761c63113412a7e5388ef901f60dac6fd41918dd242ac37482cb0321105601e8a9e83233b0c6fd8e030dd2016c1ba819121724c1c42c863101ee22ba0c8c41507c61f6c029809124da06448354ec39c2636bc0ee8ec29e0322cc45786e51161380e02d86e90cb2197412d8bbd2b3e0dac77c889501ee1cea374c6e91c060994a6a80ff01f648cc89f810500b6297482985650c62219c92a91890db23f5c9954e039c06452ca9f929c9c07016c32c86e914ba2ef4a4f817c8dd329c4a6a893900b6197432c8d312b3e1ba42178cd999b232fa374c05b0cba49bc4ce94ef089d114e4a489610dd2259220ac56529ca57b41f1841508a5195e2f985ef08fe14e432b4d319c263c5c0f08dae99bf15ac1c14891866a2752077c0ef11210e0e2c3926700c60e0a2e7c2510b9d33762c594412335335e297853120b6076a60cc03f00ae4094a3b808c95ef4a24297926a926b48c449a499980ce266219fcbbf168e2e3c5e0833f178a2ba6ab79270938b32a402792869353394c9008c6e86c30ecc246420986c20822077c0ef18de039c66b40ef81ea03bc5fc41d38002074a43fc04f10fd266666e8bf901da2cd24a3c8ef04c122868138255297515d62ba869290eb078c76047efa4ee0dd2229c45309151cee60c8c2c8b9f1b1c4d44581814a187c5e68af726c107060e181c10a6246ba20fc0f916690f3e27b901c858f13dc896424d89f2456a104c0f91139045e9158866820b16044b0405b822e041402d803b0412537c12683cf0b164eac0ed94eb0596002c0318061083e138c86582c70d2609548df441fa342173c26943cf80760824a6f81170362041402d94651e022ba42b5858721961ef41e7926707070184497424d8076045c02d8cde8413045c02d82091142503c01d805b022e041410493ab28ca2ba43b99267002a0184165824d04aa1fbc103424d849a0f541ef84f30a0210a4976424d89164fdc2464209822e016c1264117822e082402d8383138a045c02d841f070700ec082946509de045a163c73b0919045e01d94df0412041402d8117058e409c31091f704aa0e0c95d920324910e0e81391f704aa08443109241267600ec2c18a47070649243edc3e31d310e0e22683a51d32266458542c7822e00eca6f8209020a016c5e692271c05045e01d94df0412041408b8e0311de3e0a08bc03b020a3c04a32820900b6434caf683e30202098408b87db01210826163810500b600ec132825f0456251c10484ef058f00ec082805b04ca16041638a5d02023f6a163c03b020a537c02d82650b02495432385250b06291c2cb945d0706040421f8479202615a4163868f10ea13cc26984f705521b6a4a3d43d131d21d68f388748b0325243758962870700ec02d810529be099492a86470b06291c2cb945d0706160434285830b8606cc1bc85691d1a16b42d391911a6241f21c1c05b04ca00eca6f810524aa191c2c18a470b2e170c0d99123070616042b48e8d266a46e40be45978a364e6a1c1d5b1128d08267ed80ff282104161c182090b2e00ec02d810519bf4954292953f243a1b642c592b903b6002c00b8063250a05f43a3812684130e0c082805b0076537c126825505960dd419e8209040e14e4a20424d80764954323858b049a076a1c1c38319be016c1c182651fc627cc2c0945924ba46821c1c10500b600eca6f82650706228681393d90b1622821c1c10500b609944b082cb070645048449075a17e41d28a0d2670016018c03091ab11f2141427f94b68707016c0828265059625844f98383211249aca1a90758d321cbe2718090870700eca6f805b04c2)) (q (ReplayFast.packedGroup 6 0xcf41659184a18b139c099906502364314a0c82baa30f14649bd518589ce04cca218747057645e6a4c926aa2e30c841a2c2cb068a1bc41ba516faa62127a8adc675023255da8a9c8ad2326225a703ce07171607a46b3514181ee02649b250058cea4012896c1dd16e93b9e6e98ee703d22fa2891d47911cd43ee98893fea1eb26e437289bc8fcb1f94a8150d3898a13440af50cd833a23a2865c6f123a542a685488e8954f1a7c1878aa6a173006c78c509f861e427a857c6b317d942ae71381e71ea90eae226844f07562f32250c4d9094142a697d892aa14f327c35b8ca4a0eb021403f8fab004e09c415e417580420054006801d02e941ce1d2948ca0d7250c46f4fbd84e6505a3d6cda1057505d69df817482bb3dc47e38aab02b918662db8618895b0e242568fbd08fe19dc3d64aab802e2aaa763c36d1d8d416ea4c81da8c3714f42a1861b227d414e162806b16a1413e27190909f67137c99a94471f6540e622c955ea06b07848f050258c5e4dba80ec1e12be140561db95d28a23115c28848a18de22282238d21908e13f6e07291d89a3b0a2c68e4fd780565092355c5512499081635582049f7b138ca034aaf859a3ef21c5d2b5071513f627e8aae9f0f079c8a941618d56058250bc6eb142d3e0e10e93909eff545ca8c4eff859a5432710c4cd1c413be60f3935c95fb08dc57e4be785962f9a00dc6e300353b0e1a88a0e9d3317a4240824c9cf3067c48f433586560cd272ccc4b044635f2727d267057136be27390189b43124426f83ee9a77137c348433382ca0cca66cc51b214a1eda662c34f21d932fea3188ca9967068c4744bbd91d2067c495433386664ba25a9c5b70dc129fe26c90728a230e042888a7e95ef45cc87a8692893b145424e4a9f97b22d0c2078bee953707845c546c18d8243348984a7f8746201224ec38109ae19d48d8849c94e304cc16682b88f171e2c3c6879b0b3a29c42184a7d822a4452538c4e909411fbe28987ee927f4b4c49f80b494bf08e41914a558d420b723fdc03d2365161e28a849f2232413c27687fb0d7d114e2298586866b0cdc19a49af863e098a19ac33511fd266624895c08b4f169c9ad48efaae23b2a364c8ef0bf61b243fa496b82764b4ca6781928f2f1e5c82b938483f72dac5a9828503f523be2e991bc9103429c439485ba58a04848bc47ef8a2a27c239dc5132b31191e81690108c732ccc8b78b8c8c5b2cac59e8217165d185e20694be8c2751b44a9445388a6085c10a8c9a8b0f39e462382231af1114e6ea821d184506a604c95f483231034aff40ef910242a4441405b8b7a08bc66b85ee807700ec00dc05b0322006c02e8773035203ec935858d01de161a1a1c0df272e028422540ef8322006c0d480fb01dd06a60c8801b2022163402d83430c2e1974324861324521dcc85f94f511de19748a58cd521122a6c22982a705460aac0d4843704b217a4ab29371143e56ca229c453135e2a7a30bc3430c26064400d877324aa48e408290390dbd0d0e00d805b0322017430b825b0c92197412b90110a5e14e42c685f52216037c06e813b06863dfa30bc6130322006c3b9923927b21cea309d53900b5036606c80b0867f06a4323401b8322016c309801b00ae49ac933858d067e161e132865d217e02444b58088867f006c0c8861301df015c93382cb20e9006e0c8805b0b0e006c309865d01de0cfa30ac52f0fdd0cfe32c865d110a225430a825d042208bc11b833f10b607b431646158cb2095c21b86151bfe48da30ac2cb0c71161e00d8ccd0c26064402d826504c208bc11b86150dbe1b64820858722e118564a38f01133253f200dc1910b16076c00d805b0b6e184c0d886492b0e099430d86150c2d26be1de920491e30aac26940d981b2335239dc2cb21123fe230ac2cb0c61161e0d885870aca4cb42d646138322016c30a86130cb21cec477c6df054e18c40c7473b8c2a184c39d825914e210dc02d8659032249bc8a588ef0b7a335c3bf9051014a17d485f9237002a4db49d2926b246256ba477ca550c5a18e410a8cc51cb20a9c42c48b9934e270a3f7c5390be91cee12d86138c2a064402d861327b21b7c12f94d5045e08dc3168105054e1b6466681b1117253fc31881eb2122216a309d2550596184c92a462d8c5a36ba31cc85b117207bc0f594fd15ee2734316ccb3049235b2309c2550c2a064402d86310c26251c7fc85ef117214e451481db29fa002c031806103d207bc7f78a7d14fe24bc6d5461580b619240c8858b00b616dcac3861b03b6185431c862d08ea368231cc2a71be918b602d819104be08dc95c85b7020a413484446158b1616dc30d958704aa482423a85f28c2716f431885ee88a732fc59a4405805e51220c8c62d0322101413241918c2a0394202810508a614940c8805b29aa097c117823714ba1cec5de810101f6567c30990af14be538c66c86d703c218e404b817d13a24d9401e814f1c16239c20b856f27e6067c28681672a0118562298405020a045c02d81910b6e15942c1904d206a529c8c384e3046e561c30a8f8721a2151c07d9191055237ea385c0972be9107e47880f7083d11c64f489f308ae27f2203d0150e15101602d8d3b04c208dc22981910b6e101420388ef08e21fba477c36b1c1111c60c8805b206a160cac38453046e0dd47c3834724a6) (q (ReplayFast.packedGroup 6 0x94c18490650e8e046c08f84e706561a844178831086e56444b6897b243e203c3be896f1261094e15b897301ca4a3c12988fa856f0efc15b88ca877f0efc84988fa877f0b6c1cac97120ca0454090897d130220bc41884370d3e0c3c8c993ad0f5e1fd425b897720ba55544c183370d950b6e16d88cb233625cc08582db291e232a16dc0e528c60ade849955084a7424c65f410b834223ea070c981021603844be88cb086e56fa085c307021625c418789808217038416588cb12fa0cf41ba89810de625fc4b6906d100e167489840e1919603840cf8973059626041878971067a042c49882c5126219e418384df0a32200c21b896d06722b4c6ca8d410f5a09fc33e8e851d920ac40f08dfc8217232c070819f12e626041878971067a137c28c880302160a2c14782531b75042e28c84df119603840cf8973059626041878971067a200c0858253867225b2085cd9505323b3a070c8cb2a6a232c070831d02164aac15b825302da148c16584df0a3226649d7831d29923b041628930856f03844178831056e469418e93af289e53242f98ae726a10ade18e819d111a4ebc12d94c90be643042428f0c8217232c070831d13020dfc085897b05b625dc15b83a30bf620449d7897885b7260434e8437234a0e244bf86c912f1042e46580e1063a05b416584df0a32200c291810b234a0e244cc94c9106a36b476084ab052234da15bc25312fd042e46580e10596137c08586970956472a085c31d02da14649d7810a81c30b2c26f8519025620bc418843712e2067444680e11fa2024c8d08697023a04941bf86f30b2215a44bf82b7071225dc26d82db12f60fd49cd847522aa529c22742db874649d422e83bf10110ade4bf812513021a744178831086e25e487e94c90c76169c4bd40e1911a0cdc0b289810d3a0b2c26f85191006147c4178831086e19c433b843125520dfc16d86cb0d9a12dc25e84bb0bf20adc4bc85151f6a1fd43ff80e10ece147437e8793031a29544bd92d107e202dc961844f009a45744bb42b7872a437c84d8fad02fa04f455c8369056d0b6e26f92a90d3a14644018437100e202c3b490570f420b6c7da84eb04d213a428a85cb157225e437983890b2e25fc4bb897b08ba43da218c671066e1a7428c882f086e12ac85986cd100e202c82b87a11f6a13ac27485150b9625e49cd881b12f625dc21283a308aa10c2859c33702ca42cc3fa80e10ece063452a824912d942ce21b8fb509d614542e58979273625ec9cf90b2a0d70774707503d8bf24f7a813d1252079403e7d286fa945b11d45164fdf879a0f6c2694fdb83ca4f6a74cc9ab26a6244a749c1b32351358e5f481df1c59347668e8d51049232aa68ec24f048632b258bca97162e07b451a4cf58a760aec15c82df267d2f6e7ef8bdb201e2daa5fdc1e718212d4e5a18c2703da326251fca3f25252c069488a9695fb2bf45fa8225196d2bf6110821f17f529b66098c3b03d6310a091c4e10245269683385652605267e7c8939e901b14944cc93b50a162d4c2f748039f223a4a309c6131115048e091937c8fc33a648d544ad8a2e12b212ac133283e4c3c99e40b984aa02e231dc459207217ec3f0863a8fd719dc354475d8a62083a395c8e3017e234225fc12b28a10d161bc907700490a363ae88a329e222ba13bcd1b1a3a0a3413b8cf486432e7413f8b6284af046482940b98172095c849892a84af095c05c9093064212fc49486e5068a24b225fc0b92126200c43d880d212624a448f85d306420d14496869d22b6249c2338515120e072c2fe863f121a1f843f187eb230e417482b872b022a52249fe84bf096e52d447a480d86420d1484980b910060b2c47a82c512862034486830f1d8d20364a191ab121a40c457e830f15a9200e05c909310f624a445d880320d61bc448f892d120e466c0e5890c8173095c40680b922e20674780480d84ae02e437191712246200e273936a817302e445890cd0596466c58090c4860305b4180475d9fb627a423289f28973280c55389b88173454c0ce80b88397462c2fe8a6c8173269481391530eba203484986c520621a741658257017245dc46881cb11cd02e634e944320ca045405c899b1342267c2e98675232644e440187f48173059434e80b91ac6280c8c9830f0971358e34e830f0395203634e89b311a6261c28a944304ae26dc4dc86751ac641b23aed093134a1b1481390310d3a454c19082cb20d645dc46988d10396239c129c6f30075072e05c8165231617f4403880b101a1da43ae873505b6094c0c68269039604a415c506b864241943a3934d2355409e4d2915304ae466c47388d120da17f440587e7222241aa4d2d02722a6424c190834511d626f44d29031061e510c832869f02ca02e45038115232612e69d687f509724c32813d027233623aa8a9d1af112e45c4459889522a6095c45488af2316201c82b830f239d454e8b888b3235e0c841658895237a201c82b88970d3a205c40a830f2362454a8dec69d20da4fc44579389115546c628d833702ca201c3b482db04d246ac96f817d09fe4b84092813d1b4202d28d7d1af22e20b2c19e8257115e05b4459869d112a41b419c88070b3a415c89888ad0a32137c4a188a90a2a174c9fe8ad31ffa3b2a8d7c32110f2510c1a28257116622bc8cd889522a640ae815906ca337) (ReplayFast.packedGroup 6 0x18946cf88210cb2366c7bc87dd0e4a1ea41c3846d08de2d8c20183b3076a546c6cb482184b21824070481f902a367c2178259014a115405b844f1339205612c80e10c9219448fb8d9d182e368c11288151b260b846ca481584b6096440a881b848a35ac12582511aaa33746cf4819996235ac122881784b2038412d86090cb6368c40ac35b131d204601681df1389203e703880f03c644b2407cbb903be368a404c23923bd1e4e00990670bde15142db91888f2335e410f8c468f1f43d44dd476f8ede084c9fd476f9b66086461346fd8dfa36cc61382251bb11bf637e901f1e3d1bf6110821f193d1b3e6e3821f191d050e05c86cf06de0dc430d81428d9f050c364c0b9201918f61dd8ef88c373f9c34945f18be2186c74582891dd5186e2f8829504f63aba2f8cd4b1a4609f46974143863a050a2a5c4df255612bc28ec3cd2509050e28e80b921de050a2a3d3351f5a440a29ec4f109fe05fa0a1d337017203841b7860906ce283c1b8851d02860a4c14885471ee214f22a3c37106ce02e407085471f8e476c96a86db2061151e68b82151819050e1b7837106ce050c05c80e10c1219c414a853d0a87150c679453d8d264cfc3b791a10a66413a0a1c0b901c20dc49f1836f0c120d9c29e811502864b5436d85468a9314d46bd4547a0f6448a29ec53d0a863dc429a454399fe08745ff453d99e63dc46bd451da66e02e4070851d23ea0d9c1b78371141e182413c93e30a7a0b64a648d768a7b26eca0290f48a6b375c10e8c248a3b0dbc28e451f8446293228ec0b906ce42d2275c50d08d62aa4a1644e986ce0dc45f344db9b0e372413e8d9886773dfc19d44bb807a4f4a23dd133084910ce0098fa520c24b821f8c94301c10f0e71782431ec90efe197908510890e560dc8dd881fb079c5af402381fa007c011837b10490df675882871bb1008e0cf802286f706c40da8379869e04ec15e401f803e212a1b5c65d047903f600f884b10de0dac437801f109603f443583150dce0d8c3bb879b20ba505440e81a3033e2054412813b1f4620f497a80b701b621721b5c331065620948228842868f449c8fc8d0284ef09dc67c40fd8586008ea0a881c803f004c07e85490a8a008c008801f0a6e0d9c1b78ff681fb02e407081b3036a0dac17d837b0a8a06bc29b801b01fa0d1c1bc8abb1b02085c7f882d281fb004c0d981b505f615242a280230022007c29b883701fa0dcc7fb40fd803606cc0d88abd01f90dee18c830d108d0dae05c80e106da0dac18c886a86d706bc0da801b1b663a6c13c836b1d8d0de61a380b901c20c340d981b505f606bc16c8ad506e603f21a3c0b901c20c340d981af036a38dc6b682791c820dcc00d8aba826304c434094c502bd0d1629791ea819f004c0678139004e0a84089420d802606cc8cf40fd80363bf2012c31f01c100869ba80e08027150c2a3854b0a7a14d41e1945f00260fc42fc8021068e0d141e1886910ae2194436881909be174c1df87fd0fce18fc31e845508c616441bd80fd10a5004e10683f10bf200841a3834507860de42a185350932004c429886910ae118c1c085ed10da174c31f8f4b0fc61bd43cb86d506aa3ca2009c347068a0094009837d07290fc61a3913f01fe33321cac4e3258603ec9b9420d909e008629e854b0a8e14d42a183f11d1a0f0c1a38345017217c407080130042082c7f7882b072a0dbc1068609058a20821f8c3c3068e0d142a18535017217c40708013004255f441f820b1fde0e541f88371141e20b473e823f1c5d0f0e1e1834704b6213a1e1c3c3068e4ab423d8e9e868f0d1c1e1c3c3103d10c61da8bce877f0094291837906fa20cc33886b909d61a6c34f92ff02da0efc4204347902e0d1c0d1884e87e302e41b38394868f02e41a383f1086219841304431a27e193c30d43f1868e02e4130866123290d1e21880b908660fc437890cb068e465413043f18866059c29a80b900263fbc21883c3004a148c1be85430a8e1ab497f94030cf605f41f8843786de1a4a219c3c3254110c618e80b906f2004c1be85430a6a3fbc1ca85f50bde146c32e8422868f009429181670d9e47441a3844310510fc605c85430a6a1bcc2f7837107290f0e012852325450efe184831510910e562a18021041608f216dc35f003508f611e91fb01c10ade15b88fd13120cc44c242b7856e0cb493c42b7921e0cbc4854253830e53da085c48327e90386129810b11f64a3c4b9940501c2260a085c2531196042c446882f106210dc822909312e226045538323201e25f2129c10b111a20bc418825302ce53e4861914d228e04bc907897912ee02dc069897d12f65424219425384a623ec085888d105e20c4099874720ca0b349088067010e020c03e8115023625f44bb905909ae0adc4bc8381093e1ec43c893b712f645541fe95a5072a0c8a15bc82f1062042c4468133242225f43a3808712ee135c832807d20b2139c49882cd2816094c0bd8067086e28b41fc92b712f610a424085cb12fe164c3c7425382fa04844be811b023e0454085888d105e20c427381330e8e019c043908f126225dc27884f30a36135c269897907420e0424f87b10f220f0c1e085910b26115486090bf12fe45543288f948217042c86a825282170adc085897284a7260c16d825311f50b6e15b954884a70adc4b982db12e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44aa4b6c0132175255e009918892ab004c88d49478026490a4a2c0132179183e009860e89fb004c27e4943802653fa498c0132321246600994a2921f004c873490b8026455247ec01329f123ee00991129197004ca7b48a1802652b2446c013231d21b600990c290d3004c908486580264cb242ec013271d0e4e009839290af004c8b2485380264b82427c0131f551aee00986ba8df7004c37d4139802604e2425c01322992126009917e908f004c82c47f380261fca422c01320fd21060098f8c907f004c7cb483d80263e622a6c0130a99009e0098026906f02e40708371105f2adc9f182171cb120b60be930b24591dbe3b78e5b1896087c6be47378b3a45ba02dc2cf00b511ae4a7895508c6258202dc0130172016c39b8121023e008c235882d1f1a46ac12d85f32b7608f45cf85310a8219ec5ef446b88d620b6273959a88d7004c39b802320b205ec0bc811f0242046c05c825b028608ec41783f92a8a11ac8a8810127d51cde0098a4102ae01f412d817d0286008c84d405b863a4ebc02d80b901c2096cadd85f30e6e22847fc86fd06da461239bc0b9047a096c2f9405b80b61d1a391c537275106960d282210e462ecc0ee8b868e4707a40ef8e00834b1c8c0d281e3103636720d2c1a51ac11c8e5b781a5844a2cac60881e3182d04b610f8b32813b02e4a97405b813a36c412d80b9105a17cc072825b013a040407d812d105a069402d95e50172419c93587370e4620dc60b81e5182120de0f581e118551cde39b81eb23d91cde6ab81e51b251c8e05c80e10432087c3918d5d19563544aef85bd2766356a391c0b903ca35ac9d787c080b70db402d41a5905a096c05c89a480b7579409f80b901c20d4c02d883d106e087c6da8d5f196a092c028818b012e03040d287370e4520f605c906724d5016e6388c1f18c2084c0ee8a6d00b630c241bcebf20d636aa416c101013a422c05c80e1013a040441686cf23f6029407d808704b611c445083aa8d9f1b3ca59482d81724af228bc0b90be504b612d809d010e020c09680b9134a48d2096c0b9204603ec08080e10dfa47ec00d80a511420eac36784712b1a109c096851710591b3e3678221044a3072096c1012b1a109c28b8fb0813b004c12d80b902860dbc1b880232b76027441b8101010e020c07d84e7107a20a4ac693151f6215a428b94e5084e251427d812d09a520f61b78371246920de4078b0910633b9c41881eb03da2ee2418d0831b4520be00980230a0e142c1e782c701fe011401380a705de50c204ec25b0286146c04e482da2b21a4a04ec82b06e20dbc12d8143013a141c1e782c72a8a04040ab86c3287d0276009825b02860dbc1b8882b2736139cacd83670046027405c95bb01c21b6c4a3861f037220b421380a507f2283c22980e304a2091c656482d8202553a415c25b10530dbc11d48258daa53b2410c4d1098e435a40fc6e1087a19b240dc221044a305a147c28f243636a2147c28b051e37223c9c335276224622f7c23b0a324ed43c9926104723dfc2f748199382272c22e89d0901340b415c4793802619dc28c93b50476008c4048ab924aa1e4c94d869924864b54804480980264aac20b86770a324ed4248823b00463eb440492550a4a1e4c94d84eb0d32490c7c08137216d202633b8fad0a32206c40488191ff9206e3d480e090332b7454b829114d5205e2b69412902b495437a8a208f7f186c53c8ad9050e2b0230dc61b14ea2a4230dc27905262b222a3cadd152e09e456744b18962319c1438c4c896309e41498c56847702e43a7837104764ffc30d80b90e9e08ec9ff83710a8e28846a7831d267d08ee1b885470172050c07084910a2e08ec9898cd10bde1efc7c885bd16021d7c26f8143096204441b88ab88477050c28b83710a8e02e4070823b02f2137c3d4d3b5133217bc2de8b008f1f32646e982151ced151e18e80b90e9e1ea49ff95170dc618c42f785bb0b721e4c40a85470f1d205626f80b90286145c40180e11e0e04848918ff903720b1453d478f81721b8c31887930f1e1d3c3d493ff09be050c28b88030bde16f40708367220a251c0fa881520622ab240ace351ad60a1468647a981721b8c31885ef0b7616e40a186930dba0c743d488151fce298240ac6e3017218c42f785bb0b72050c28d817908d61a523d4c51b147a4c7236ec4c30d2911be2378e4b04f238f2237c293050e38d2236c6e30c610e1e12390ce86bf039412c825b01c211b460b835f1ad6182432c86490cba366c6cf8d99070e32c407d8b63077a255c6aa9011182e038410c8d931b36026453d8a7926ca365c191861502da0b943af435f982e11b412c80e104b60d7c6ce82251b260b84191446d9b2a09640708c1708da35ac40b8609048e19246cf446d88da32c412c80e114f629e4052835f24b61e146ce816d0a6215042e2822525fe364c1738f070cf62982236c46f1b32365412c846d070d11be6ca825b04b2198c07f86531b4632c440c8d9f0dba206c1ad86c7132511b640d881e86bf197432d92291b32368c65886e3070e20546cf881f04a236542178455016e0964052844f04b611b4332928d1b260d7c4e5446d870e20546cf881f049e355405b845524d2040a1c3c25901c235ac1c3824908da367a1c3c46f1b3e10bc1c3446f84b20384236c6490c110e1e6b5809b01ca) (ReplayFast.packedGroup 6 0x3dc499f87a98e7a14cc3f2477d89260e4e1c993570dc62e0c9a786e727290e4e9ab8393033e1df40c6802510020d2c9bc852503120c1c47288d111d20cb42ea867525ca4b045058f3315ea203469e817b0efe1ea2406c27b05223a74ab38db6900306349a7819f11ca2344474802520564e623bed3f9269e06247158307033e239447486750a263ed41cac8010efa20321c9c393065a4d621c9d357033e0e549fc88eb07260c1c406c96f11890e4e0b688e90d3a009401187770ef2417482b91c311be0e4c471921f11a10e562488519072a1494012819f09be0d2c40688030f520cb446847a9804a4d7c5074395804a14640cf84df1006063447485d502da0d4c37a87a9072a23126b4cffb0ade17ca6afce331ace0a1c6fc4a65810e040a48cc8490db121a62b9940b285a3f7a305c35109271bbc29284e70046299409982cd217e4cf448c860b10d2124c9bf48cd8a263ed2288d1570a221e7435788cc9a830b441914d17859a1d1c0998d0da2f20ae267cc2cd218933ce1b78cddaae627cc3494971824a1244429897100be25ca66bc4df0d2e12ac1f54cd3864608b248cc5250266008c27382cd12321bbc8a7860b267a417c249815d2b3933462a8857f03ce16622efcfd50bbd05860b08a74999b156c8214cbf941205fa65ad3d7085132c63c284249957196432d869298e315541dd8f86988f0c1c4e189cf13a6275424e89c0981b31646078289194930160118bff82ce14640bf813b08652f9e3c7883115be334c5a18b75173f08545cd4adf9cd2322c10a8dc295bb096412d8ad9a08a0c8a416c31514a90846108902e8e47084439147e1842220b219dc21106751ea610887a8896b084425a40e18fc203824cfc211133d12b625680e0901b084440648038422200a56bd40901c105d60ba80e0817302e407046158422185256ac21120cd1606108858095a7084466e41c184220702564c21119ad2b06108952e957b2b5c0704abb842253223a7c2110e9d081610280e0928f251c0704ab7842256a2554c21120a12a4610890b4951308448754a7584224f1a526c2111511291e1088c0493f327e40704a43842251aa516c2112ad5282e1089562941308449e042eb84220baa501c2111efd27f6108928884df084413749f384223f9a4f4c211201926e610894bc93430844a42497d842253024b0c211286124a69c480e091fb084492d40a584220292413c211104d239e108911c87ef0fdc070488d84223e9a436c21126151f0610887c090cf084494548558422290a3d2c21123ed1e1610891f08eff08448e0476d842243c23b5c2111edd1da610887848e6b0844823473184221dfa366c2111f3917962f280e0846f08dc07042398472038211ac23501c108ae11580e0845f08bc070422d845a03820e1c211038517d61088fee84bb084412e426184220982103c211040d178e2f180e084b3096407045e98bd203822f9c2110be9082e108820a8bd717ac07044b984221e92191c2110645080e10180e084e704ec871418d863e239c13980b9212624a416594051416063419e93af134217cca64896106720b14765418d937226843988273280a282c8498929066e0594504869d063e239c09584b901720384199876d0ed61da44f98735100e06349f886cd016e40f44fe4731863e09cc84991ac897309cc18f8a09017203844338319003612e4501888d1416424c18e892913720cdc8d68273063a26e4849892902ca0c7c473812b059608ec0a18a09017203842cb89fd13420ccc05f8730897309cc05c80e114120c6400d831f11ce44c43d58767141209cc05c80e121260c7449489b90666268218fca4d04e50bfe4298fd084e728244e883150972282c12f80e110da26e40b686a706960c7c17f89a111fa24a4196827302660a9447382c31d7109ce12f80e110da26e418f84b914160d2c50489d1062a26845c188fd12520cb456f816d0d4e0bfc139932f26f21494a9e897d148e33644f9885525fe1114942485595be280c33a8efb0ae619fc77890d110a923f625c8a0b115f05b489e486d94121a7c43689d1062a219c47e89290342067c45788e702660b348328869213a27a247ec4b921aa282a436c9d10972282c47e886d11cd23f612f80e1209622bc50489d1062a006c18f86e304a921b60cf8a2c89731b1437a89d10972282418a803a897312e447386c504be038492a831f10da23f44578a7513a123f625c88e704be038418f86c50dea095609982cd20ca427412a44b993a2097c070831f0d8a49545048867033e12e44948167027623f4219910291fb23f44e8425f8422097a131c21104c529e6a16951727c129d60d0892893d327a408a87af1405255e3f9895691fb068c457486d93721a844d0826521da0c94097886725ea23f443689fd13e655744f44a558a2619d4198869d2065293602d8a41817209824d2c9d1134a28b686a89289457008c42349c58d3a0c54a0e49a586a61bd24ccc45b212a12f45184993a40625c24c4c4c509a25672237c46f1ad235ec13e8d6a930b0854258498391421a4a0f1c1e3248d260600d8f1e92ff1a7435089ba8027004c51542538026094a4bec0131d2512b600984ac8c1b004c306497b802647ba4bcc01320e925de0098fb2927f004c49f496b802625aa2d3c0130b4d02d600980b492e7004c8e249718026)) (q (ReplayFast.packedGroup 6 0x2bc015803516c236142b48d28913f160c3ed8625057e052483782391b1621dc23785b31b1e02e4530861b00461c5c38e8fcd0e0640046c28569102a05e40bd907d1f1e15323edc2bf029241bc11c8d8b10ee11bc04c85b30fb6221c6c6864f031905465308403081e05423edcd8f0ab229843a987571f9a1c0c2ee90010fb5221e3c38861195e1dcc6a94877845a41ba3edc40302a310346c2910109b50526837829304f226140a48151045a38f20a8c2bf083a41bc11c94db017209e41498151174a1f6c07d8ffe8fb71894665864702023aa4508862b03ba3acc95c8df68c8f02e4132415181e6026411c94db03d232a439f8fd31d11052615f841d006641bc4c2823929b609e41498a610c3608b4237809910ee332c3ed8149174a07a49318ca88293014c07d803d04f20a4c990926d029205441d986471bee0774af588870b562aba3edc2790526008c07280f701e63aa45d2803d00a60224423814902a2191c93687db07662abcaf58df690ef08e4a6d80e910ee09640c64877817228b416281eb05822abc44f88770cbe4cf2516c0990066157471a498584f20a4c15f841d04460e7c757446d88da0a4c13c8aca88db2a4c13e8a76883b12c474f439f9d0608e43df8a61162605e40bd8985073e09f453b8c1515b6141c6558a2d22c62b5420b8d890806429420e8d8509b600d4a9595851b190e7e4c28e83047229845898c2506461efc0bc817b15262b6c2838d2b05c211bc04c8ffb1a0e2884655846d073d341e5498adb0a0e3a0c11c8a61184a05ec0bc87bf2746196c3af841d145a098c6e084db1a0e3742695ca9326be0c124c2ce8314c208e4589817b06461efc1498279130a2b2c9af8e3c96273a0c655823a95b73a0c11c87bf14c23c1c4d08cab102929ee56d828714f52bfe07b80ae955b2ab46954ab38a4a3e3c36c4a518c4250aa3f8cb1315662bfc3f88a5092a739b4620840f1cc525466de8df31e6125361d9808e917f0c1c4a6895112a656fc45f4ea18582458274fcc1504fa309274ec3b5006a155417e4e9ba4621a5a17ec40b05f93a4e205952a9d1b21143704e8b8e72488a744c033015509ce29382729d0b0a1c5984e59a41648547e44df39c3240d46404d0781ca4d92557c27905263ab2252c0170016129427381269213341c1428df28f274b54680460b8dde183a19ac60b155d0ade15b8793066a0c9c17189089a3f5604a4e4cfb9a3e33ea725c793056d38de0b78af89c6b498c7b54e079afa346414e8e809bfb0a9408882a1032937e66fe8e07050e38fc62c8ba7144a37e2703ce81194a38cc5128bf29bfb3ad41438f689b5728f46d54dbb8982545c3484dab959a2a541438b249b372d8c5a8829d176d35b66938d6d1b270b8c46a8119139d361e23189c09b0328f43df490f823e211ca62890e9a8b1a7c360c3070cea144c3604b278a464e1a567cacf152e0a1c593441d883a43e2696c50502fd33f66968cfd1b920a546cc4d2d9b0235141498d2c9b030a4414e8ede9af307b48a54d279a4e35b645d892b124e2a9c4864d2785c623544d589cf13a613641c94347868e36446938eb69a7f138c2424d1f9a3e36ec1448d829a3f0a741428ea099f7347c67d82871a7d34866908dc91b0e0a2467e4d219a423aa41428d449acb3a246cc82871dbd351e6e58d47050a3aaa693c29d1a4d3486143829d1a4134f6233818c9a1b23d4171894899f321e44588aa7112d33c60c68a4d08b229aa22ec81905c60634535845d1235245617189150dd624aa535c92305c6272a526c91f05c6270a4b7c87b05c622724a7cd6519e20a246a948818cc61a4a406cb4b16c120063958d750446310a395c217043a307a2f7ce451dc6087463043959c7e0a1c74042e3833e17bc0c48353123a20040c685ef11d21bac1718329060e1cac472839523251cae28c872b06a60b8c1688323100206342f788e90dd60ca41838239118a4e6c4b7888111bd1cae400818d0bde23a4375835305c60b44191832900460c1c47188c511a21cac4b794690eee237c3cd84ad2212236a257c853095d20060cf85ef05c60b441a983230312096496047a98caa1bd22f7c5ef0e8e0b3409984e705c60b440c4835306a214943d482b900ae499cace81db0d2e14bca1647a985c60b442f7818906a60d44249852510011df6302811b20c9181651e84e71f8e1ea413a45ef85c60b4467c4393860e4c9a18fd0e1053d0b8e3be839302660b3457a82e326f2162ca4b42e387261df401282cd02665694273835305c61bd418f85ef0c0a070a2f7c2cd101a182218fc77d072634341668307058225944b1831f14aa428c4af431faaea0e4a171c3932aea0e4c3be8d0d059a00940998af5217e293469e82e3063e4cf4273830712ca258c2ea8a5512be04842f78d4c85c74cf485f8567285a0b340998af5286a0b8c011830720be25944b1894f0d3a1ebc4af8121170a14643f5812314d625548874d3d85824f42686c133059a2bd427383530dc62e0c99e90bf0ace0094526942d22960b040dc8a7b07dd2bd6a0082b8901b196c32c90be8eff1dfc417477d87260c1c4dd877d137a1b9c16690652146045452a89b68efb0e4c16690a307261df416684e70a4a04cc3a39065101a3dc4686480d87260b3427381330e7a068444b959b24ce0ae4400ca3d059a139c099874720ca) (ReplayFast.packedGroup 6 0x1ef2108cb0514ce0a2456240f18fbe35bc10f84b0803b03c42de80b905161f0418e801d059208442f9856d06d90b260d280b901e21f0400e831d06e9007607880b91552007400687c102da0c740be81830a320b24093428b81e216f42b880b881e302e40d280f102860dbc32c82110516555c9ff428b81e2050c32c836f034a1a4a078c0b910da02e48b182d5017254440be825b0c92197490286f10756060c27b80f1062203e407b8b2f1826527c1458aae862302e445883112662225a078d2050de6113c07888ab085e25a410f8cac875705b41d542d581720b5428b86490de61bc41098219260e090c1248c1112d2185480842d581720b543efc859043212c216ad4f30172458c05c86490de6091c37882d5130d1e462a285f28963216461f82131835107620e84b1182d1c8e6bf8a7702a11bce4e687910432084c61146f1834a00ea1d5c30d01710db61b687de86e74a7c2c743718d1e4d9a186c319061a26ea1b6d3091d0506961b88afd034a08f41b8836d15fa1bcc37881a506e6096c05c91630e460eaca88817d141646ac0b4818d20622fdc5008475089e41dc022890a875702e4379825b17f10dce12d80b9047a55848b141a586da02e40d29045148d0696379825b0172305437886f304b62bf41b6837306e202e45a48abb14622f841d58933142a06921d5c0a501f604041d58a2d0b021b3c0c58a93085e094448241a5903606945648382982b1f045fcd3af22c52fde72f8c7f042a36e2078c0f101ee25a2379c0b90de609825f0cdb718fa087c77b481b90364a9c0f581ef165642241128b6e978f0ef41db8c8497433b0410e8c5a96ff10ac34b4b6198c2189c6324b498a3646ac8f3816b040d2c4e7f08088961b3b040f28e1095fb0dc404e46cd8996132424b86cc95b73c545e181ef1d812b6664782191cd92b2e0be91ab007a2102443c51b110d2ace5598c43044a39ca559c21b0432325240dc81b2b8d2abe6b58c3b043e3902549cc9b1e36087c6ea4a3195ca294c10f8a8a92d32fdc5fa821317f10bce05282f312c115c62b885f29037206c631821f1b392586052896112d2081a0d2c1a51bf528b657e95ce9407139ca23486d90da05f24c4c1ed1529027e04f8aa8930b138c5f046a58d4a2aca3e5c2150f952516266898889274fe4249447b8a3611ea1dfc6e7077d072e37281ca91cf00bc6384837906e08f244fc45716190cee19d823886f70dec4a245e3940608e2102c5e30409223647382388107020c03e88879082060a0dac1b50cd61532306c84b203204bc7b982a10c1922060a78e028ff3008c3fc4877a9d6336207ac0f52b8920961978a30902b15c42b5866487ff0ffc2a6430389ee0c0a3f2c69d062a506a008c00d0022003c81347db83c22dfa3e6c65b04791b3603280268c530964048461b8bd2109229ad5e9196113a65e384e9215e2fca274c6b10d6e2fba25ccf8515563e5221ec3b705f90e7e2da809b2741098e438811911a905de236815104fa05240bb420982f204ec0c9933b2b7a3c1a0bbc2bf08de0e7c29a415182a213a4837415182a205dc104843d057e2984837861b02f6098c26f91bb073e12e48fa426382ee054415f8a61007a186c7f0869504c6097a21ec2bf14c201f401e825f287e098e32f8e9a841341bc15f8a6102f605e40a8861b04c632ac8fa832305de22320bbc149057e10f426d81770c5241bc0a8820915b22472104c149057e10f426d81770c522d841048d9102a21cf432f82628c532d8483782bf06e203e40a2943f10f105de21e8177020510f615f8a6120de05ec0bc861b02a205dc0a48b61087a18a432e91f526be25844464629a0de0afc0a28629073e55b48fa462986ce016ca198ba1117510f65b0906f057e32bc20e80e7087a098c1b39433174221ea21ec2bf03c71984440417782a205dc04f906f057e298430d80a50d9a3c1a0bbc2bf073e47d20a8c2bf083a052483782391b160afc43b846f02a236240f18d8d0c4e06342be906f0472362c3138d8f0132156415f8a6104b218a426d866314421abc7bd87cd0f9e3f140bb8861169216546a981ef087918a62be862701321564206946f0f9a1f3c7e2817710c2549c2ca8d53087b2d841d994d083c705246c781511b1241bc11c8877057e11bc6c5855903c6189432886531442136c357843d1ef5078e0f1818c887b1f3c0bb95271fb62d8495c8d5283c705240a88d89057e21dc237809920de08e46c58a610c6a18cc26d8d9103c6100c20791d51b0a32bc21e87530eaa1c343928629091a4f1424290fd01ca2d842168825009a2e84061462987660f5c5b081ef289510f602291d5195e16cc38d92571aa6360c95c86d5104a55641cd8cd7202d078e8378149047221dc15f846f02a236246c5863509b6078c3198d910b66363c05c8a610c363f0c38b871d1f9a1c0c8008d85102a1b447838697087a104c69f41e39b1600ac01a8b611b0a040495c83d71aa6122c0f2857f0886373c6574151a0de08e443b82bf08de05246c58d8f14c2186c0a887db0c4a26140f18d8d113e28b20f1c625013216cc31488871b221d4c3ab86ff1f9a1c0c8008d850ad20f5434490911aa6090c0f18b61242a1f92516ca2d1b0a00d47e14a2d8ad20f5480949858fb6189415f814920de08e46c5815110ee11bc04c8a6109b618ac6c680f7113e))) (q (q (ReplayFast.packedGroup 6 0x44bc693446da7ca12321efc5670ad611b20b0c9f3034a057c01181610f52159432a874f15aa1494345832322c619f43df816d0a3625520b0c67d07be0584236c15f0d1629821efc15f23ea19f410b827d0d1618220b0c17b034a057c32f868b0cfa1efc23683230dea1a9c0b0415f834a057a10bc549042e08541118e7a855f0a4c4b7415f9212149433e86890d161bbc4e68025047228f40af85830daa1b447c582af021a4cfc0bc817b1e0e14cc2a086050b5a24cc1ef84d1123a55fc40f84bb25dd18163a381330c090abe48485250d1227340af86d51f161bbc345867d2a963f740128583045a08d451e8239123a0394ad1810f056209d4299957f0b5a165c1d9847925de33f404282af099b28041628d0c855f34d46cd88bd099a367460b82af081a04644f844cd853a3bac4088e04855f35546b58d9d182e08fc20688ce82bf1a2c484815f1d9a1dcc409415f9212273401282af0dde1a2c3448525099a1df40af44cd939a009451e86891212149415784d3216e08e4377867d1496043499f817902f63e04299854129ca0f7e52485ad10660f7c8dd84cc94971b8caa580251ad929262b4903a8883017c1ef84410761291e4d589d3154e273a157c10f055e3e043704a0b8a3632d2500c8d505c622ea4e6c909135b1bbc12f496f852a150a4b4c84102fd24ce5c487fa9213197c37a480d901a2d2c5d2829d169d2416710819291bb14ec85b933f0f7d22f66cd8d0519ee204469744cd884a447c26683a5239901ce0158072917304cc15c48a5881a254a446c0350ab6103c7ec480b9016300a236c46d14f62b0a246c48d051a3592442ced5050e3a1a43fc51b085121b602181c71a761a440a9812690af146442b92c727023a4442d48599212357231dc69d0ba618ea40dc29304fa1c8a405c80b18ae09ec633480b852a0a246264803989e30a47628b308fbf1bd492a83468c07178c44645ef8c0617ba1a9d0810fbe088c1a948019cf620045048d12900357a473282950512391c71d95e3172e27cc73982a32ad237ac3c0857f03ce401c92842179892085c64e47df983a323c10b8c408fb739dc5f48f611c5a28946e947d98a0229e222bc84f05790bb645c82e31236247c22b8a6a82c30b8417382ed02c11f5e12e81b906bd1cae19286e080c3018c03084d281e303c442c46f38e561bca3e4d4470a991f16a2288868f7b047c832460b8a4a15b43058ab68f73141c27b8fed058d184e30987b9114a01ac46e47b98c2651b403888788f43198c32d86ce86af0d5c00d47839932309c0f08c36817b0ef405e474b86260eaa10ccb3304322e323a2c7451bd2077c5ca474583da07845bb472b8e56385c0ef8bce8e5707b43ed470f83da07845c346f38de636d237cc1a111e91bce6ac81e716cd1bc60e1823c8ddb30b463a817118e51b1e5f086c7044a088460d46c7a8ce3692175c2eb1f6d195e6ba872b1b9918e66e480f7184918ce6e380f7184118566e98d6703ce2dd2301cc0d043a3d9c75882891a9917be71f8d1905123a021cfcc53181503f621c839f1002087407e8d50896b146425a457182b622ca2b0c15b1115145e6ee8e7f042a328a258c1e503de2d7221ccd611b9a079c5b7439f983e30440f3862c86a735cc10e8c1c83a316cc10b82c92bc608f40e88c112572114c313857d073e0d4c1b3883718361b1c12386030fb21ee4376439fabc6085c16481d118224ae4229823d04ba085c08080fb183a2fd493887d71f9635041cf41d1847a085c21c84b10afe07942a888370c660742258c2170aa212c20e8c1d10e961eec7ed44b184be097431280fb0df22fd221cc241047e2fd460d80fb06ce0972164c6090bde10e41648639294212c461d821b18b512c610e82251c810b2621c82c90c1212c428b821d1bc2070c2979011284e330a28bcc2b0983070c45e95fa896310e416484b103a90b2630484c1043a089472182c91c8113063048c5d18760b2410d8ba089631d2c3dd87450f060eec3cf85d719a110e63048e4718c6086476094a10c7210e4ab98eea8873086476082c91da628240e195fb1a5e14bc00595690f02401c0ea81db1c0102a61dd87c50f921e0c387879f015221fa1dfc5550aa615447a443ab863226b213bc2771a350dd633a88cc86d306941ba4337a1aa2472199c4df12e10ba62828fe110810b3e09992f925b5056e183815b11620b3c17488ad0cea23343fa8767066e225c191909310f60ccc44a42e985d20cde18e904512dd0ba6174887902b6146416788970646424c43d833709be0b2c4018885058a06e46ca83691b450ba6a218121220a25ba167c0b912de056c0b38025059e419467c910311590b3e05c896f02b604ec7d180b7112a149c0128897113a0cac458869d00460c1c08a817b138a22b426f92850242049408e8971074221e44bd80a1058622ac1df921f0c02445c0c6880b08aa1e849c5843907e622a20adc657113a1b14780815b234a228a0adc15b059e056c05c801b0632424c85442cf876621e405c86e3110a024403881b9058a0b3c1b78b62859f33cc05c415b8dc61b142738f0105d20b3c2738121170a4f3c020919702b50db6248850109e610a44f883110982198cac143118ac229245298409149500e61bb8039080a1bdc3c042d5a78608d42798505197d0a2e264828a859357a411a428b8b1e) (ReplayFast.packedGroup 6 0x18b41599025182100662a8857d043a0064ace82b31aa207943938fdb195a1f0c07d900724a22d7a223ca8b184235dcace8099027a04dc9b28dbf095615cc3fc41ad80f60c8c1708a090d1a0b7c10b86051516057c32b855323ea199c51f8447076606b40c6866306a639641de8b6e888f0c8c1708d770b6a15f41688007035b189439a4007835a16543e1872d000e14b2098c0790992017c28680a1088d0356098807b0dc604ec82286ef0c66035439d8c050c0d1cee191825907f5035631986e300f604c406a90450dde04ec15f80e50c0e12ba31cd0dd237655ea303c1670a4e14644829284895f181c18384af0346291a20ec13b0a4e008caa58125083a4a12319c1310dde41140b384f7268218cc9a1817e8c67035403d868d02763f041d085270a060fbc09886ef208a4d0434d86e302be1a04669832304720afc011913509623dcc19282a104b2198ca4f83cf0c66049420e8639086715c421980f701f23a14595463997b615844a4895b127220944b2463387f646e41f484db860e311c0d184ae896313dc88a43fb82b622d443c88ad02b62a9c44c4149994e32bc1448cba81ab1b8c0af807b02621cec0a4904501aa0fec09d8167060e065419284af91d2235447588e50cea4ddc46643fb8646137c60286970cee0fec33b85270276137c3198fa287f75034293813b250a146426f849102ce008c9ea854d07f61434ae4841d001e136a06ac13b208a149c257928502be137c34b8677096230140118fa30c66035442991048c671244a2b84db84ea5672258c01700c64b3a257d0450e7604c43718a4703462b742b841499f160d2419182350291107628c813b12524be47c483ad095d0b0e5b681eb096105267c58349064604c433186510276149c0af8fa302920ae416184df220a3dc434b42c382761cec2938f8b06920c8c09886510cc63e8c0a482b9204208b412c823900f6057c16190e50d2e024403d815f083a136c14984e10c66304462f8c23183e304c595855920490b0e7d18131064609647e38f7128ae542ca7d82c289b7057c262867f18d610cc88680f3192110ce07b80f916811076219889c829308e40af82ad1b42017482d867f083a206c0a48dd71bb6136c6e8863903210b0e03d83070dc63a8445f877d0586291a3bec8c71186230424e88c88ef71d7c6b4473b8dde04c2219c2c310f10db628c8433222904c686a86f480f701ec39d40818bb2247a03dc2e302be1b8c03d849902620db44d290650932139c17181150236202c3bd87ff0f66401448d877d0e860b347e380808efb2bac4d7477ba732464c012890c86db419437782e300f6126409886e3022a0db4495892d121a0cac4e2436d804a200c12e413189ce008c0af860d20ca04c43bd877c8263008c273860d228e45b43a3407b86da1bd466282e300461ea41b6807b0dea1494273802309224b14090851910b604c47f9896890170b8c495436d8dde057c40588132aa6451c09781670a4e139c3a182cd208a1d1c832942f10d20c8c0bd82391c420db4269481390160b34851807a9017139c17180230c1a1ea642b89268e771ea439d89d30dc6202c4098681060e26ac34f813320ca427408a87af1381204e0af87429017008c39d8857139d200e011885709ce04cc1668af52b36416a3d4c0230e76139c30689d30dc6244c40189ad00491cee3d4873b1226274c371880393aa1a7418382cd20ca428c08a89cf275a0dd425b87f520ba4f34365473b93a6057c37195530e7641143be47a98dde099239dd553139e19d409789c109ae1cec7bb89ab23260e4c3ff81150f66542c84b89c28e77554c4e789c109ae19d41838c4713aa146c53e873a8efb139c3a182cd20ca3dc4040c08120b629c23bdc25d00491d3e59c820e8e870b3439e472398a230241448c968be3202c685821d0be10abe15782168da3085c30291f50512150a303c607131e22444d546899a1e0874603444781c6111c8c1465590063142302c1b723ea0a1c10b45a3856e3b0a114c2290ef60d8a2a4c5490b463abc1428d4a8b470a741438d228a93375c67f82891b15138607980f716d51236027874303a911be7a48d4305123a92236cbed16ae0a245d143ff837234321efd05f012109f612c891c82c3146446584e11fe64f3a0afc1a502be197c132415f88da19f40b0823502be1a2c20e822d08de02640d2868914c21efc93f865f07be08e4072838304fa00cc05587170e263efc7e281491be22c3c43083ff2562396480981df17690ffe0b082390cfa09f40af868b046a069493f8149161e039420e822d08de02641d983ff2986221213ec0e50cfa058411a815f0d161074116846f013208e4391848d07660ffc2a4827d1bae530c6e045499b3a530c6cb43ff80460f7c0b081a50d1619f493f865f0dea057c11a87bf20fa29840bc817b07fe01142a48f9e891b058434581a50cfa49fc0af82350cbe0f7c2368a6102f605e408a822d0d121bd411c80250dc616b446e83f90a92049424645498046213a1fcd1bb106643f41fc80a701fe109a236c161046a057c33e868b14c205ec0bc81a50cbe1bd483e86890f7e49fc1ef8023121e0ffc84888b882a345f49f2815108d90ffe2d1886507fd0546146815104f2136a1efc15f034a05842b3856907be197c34588330a922c2445c45498dea045401286e3091b)) (q (ReplayFast.packedGroup 6 0x42c12c86f50a4a02f4346807b0d0203540af86e30032024c15182ab293a05dc6964093804a343412c818d0a4a0afc11a822d047206a408080fb012605a40d683071226293449594d3121906b601182e3138623544c789ab148e04ac0b284b31fe61ccc2d38a6a82d3008c12693ed224a05fc0b4845683531bcc049ce9905c6243419389068033001c06a807b004a042c12c818d0dea149405e868d0d0208d4116823902be1b8c4ec86d3054e0a84154809320f200640bf85050a1205ac26981a901fe03ec02f84271a42038c31590d116e211aa0d4c025035220346938d93028222ea0d4c5090a0a008c0808fe1089e3484420808508b9024e08a8179026206a428084d30126040c72c83cd23d2349a049c43b1a4e024c20983c9090906a60bc80231e0e029c431828b0d9a01142bc41778a4a0af4ad9949d21ba140c92c86e082d31494152810d267e28f47c0866d09a6143422286e0817b02f406a807b0999052691c92b90205042e03d80d5123902f600380d500f609f405e89d9000e08d4116823902be0994072810b01fe04040a48d9d1c8e3b8c63181a9176505260c68b610292189c6cf8bb5035239220a4cee51c8a333c5d88137a4f63f5a085c0bd13b2001c11c815f0216063409b8ee50c563b6209bc6350c4e3b72085cee91dc63b6c07ec62f031902f605e86f501fa532c371815f00f6035400380bd0dea03f40858265004a05fc58181690a1254747e3866d0d2e477492c842a8217099411a8101004a05fc96a81690dc2042c5568fc71a69042e5818fc72a96366c69381411b2622dc46a40fd817a099437a8525000e08b406a807b0046057c371811501fa03fc085802502f21b846938507024a1eb4053884e81fb02f413280e50dea001c11a822d01aa01ec0af86e301fa042e01281151a4e137c08e9507160503f6292823922d61b8428185070d460f3c99f80fd11de391c7748ecb048e261a07ec0fd16c2063207ed33f00464c8cad1931b128a1a5c09e905b08963e4c092885307ca023c04a82ed1b322ebcafa8ed8817b001c06a807b04f9001e0af800704be196c328866304ba02f40858137029205ec191816d01aa01ec0af867f1f7a05dc1a98a3f035a134407e83050a0e1ee42258f9307ca0bb20d6c2bb0f5a437482d40fd80461344158837301fa0f941c58f9281fb485407e4149826e057c003825f0cb602f408586630ca20c8c06a867f029206b427884f309ea146c7de95a30cf6134409e857307ca112c82d82b505ce0bb41a941ada99a0c8a0bbc1ad2b49052628c94cc826f001c12f865b0cc602f40af810b064649fc09b82ef05ce029453087bf1e0d04de06a807b02be0d4c1648217141e05dc15782930dde439434b8657092a137c95983bd076a1fec5b4410baae657ec0e1800b0a5e076c5bf40bd84ba039412f86630ca2196c312807b02be0c1c37186810dde04dcaf481c12bc6282429a84b52bf6070c085800b005214bc2a781db017a05240fd827b043a09c4641427b9cd6379c5c98f8684e330bc4738c8c829305240f2840904e22cfca958b3a84e308745cc8e93172907965c8821d166d05260a4868903ca09c44f8840d0bb22f1c4f34271823219d447441e59cce0874644414988120edc4f889df11ae56fc4f040bdabd205240f28c9b190e31146198c95017a2cf20f2d5e9100207945f58be51d262f5a0f2c099202a3d1c70e90251e8505260fd8e231ea2239c79e413782be01ec06a825f0cb6194433186810dde1a3412e8007064604dc17380a522be09c427884f302f6527400c8cfb1a420af42688a8905da53d407d81e5037205244a7818b0496241a138c32305ce05b40bf81ad057a290c081886326be291456382710a3e2a1a138c1e5037228e45478a5b081a09440c5890283cb24e447b89490bb20b8c1978920835b132c267935e826f0c8c0b6802306a628fc0d683050da213dc2818507079e527415e84d1026e163c225883f05da12ec1c78126835b28fc1a9825d06460a8c0d680fb01fb03f468641ad854a09c40b68023020606b40e890df02fe13d48a1844f12f20bb20e8c17b0ff657e428e8092835b008c0058fe100fe3e542488501294a0bb207ec1b901f9006698c86810a91001e003865b04bd001e12f8019000e578caf489d906460b8416f80d500f6057c31286632ae62824afd85f1054e00a4212891d01ca040c550842d035a07440f2821d114a29320f2c1e504f60a2461c8c550486195213dcca11912324462480bd1681079634488e7165107460e88c0118520a2461a41d1843a22946f68de72a5637920d6c3bf073e11b423783bb11ce0bf4711401981aa01ec12f891d01ca001caf182d52bd20c8c17082df05a2057c31286630fe20fa4ab98a092bf6070c2f8800b005214bc2a7868d0552134c1d8842d00321c8c10e8e391a220a2473a401988de32547a8843d17c9001e19182e105be035403d815f0032247400386810c0a195a003c01913b20c8c170845305be001c34081ad0a91001e2a889d906460b8422985b10afa006412f86630c4a0b7c8fa8a3f05ca0b440b680d500f61a0434682a9042e1b44333817b0262040c00388630766396200cc32305c2097c33183530c4a276422982df23ea28fc06a807b02be0b240bb827904f6195c2a1891d01ca19fc22385510032304c51b81d12b3a) (q (ReplayFast.packedGroup 6 0xaa4081815903a2165ca2e808f0b420c42047c103122a49542928235045a3f8472c808f008207c46c3818c83e3254c42c81fb031a090467341d1868a55fca16867b1fc214648014159804601fc042884102b20d14abf942d0cf614649f44159a9f61404961414982b2099404f80070d32040c0a493331f8e005c007923082b302b492a81170dae0994292822d0046001c34286832012159c81f942d020653947f08085125e210442783fd22861eda098c5490c6e3482056c323013f009418e825f004a0c740b680071706016c312809f02ba02b432c8631195636ec34c84c3098e137c19d8af52b4a19ec201851b0a7619a43bd926b17ce452c05087d6815b009418e9045000e2e0c1ff8025063a09741af813101433a848a5409f857e009418e825d208a001c68681b902b2028454b81310cb2192432e809f1ba637746e580ad067634ec0d48dde815b001c6be85b5152a2a5c072816d004a0b442018c2701324d9456f875f05ca36f412382010eaa1d5c7e98775015a49c40158cbd01f62dd2098c007152a2a5c18e81fb004a37642ec8a4d0a360b9a050c159004a0c7402d825d208a34340dc81fb057e05b40038b8301420bbc17080a5013e457c52685d9151a2a2c6db8f0725fe0d6c1318cfe813f07cc012831d04ba05b400383070b96196432e8aa9013e089c00a800d02061d6491887610d2219c418f823281430c740038b8324de0564012825d208a34340dc80a10cb2192432e81d1026229cc547824704862a041538a6e83a3138c26f868719aa06a46bd8dd11bb637241de824916e603ec65d4131800e36ec2e5802503720afc18e825d208a05b41838691293a19c419d90df0a36045414f87630e9a1d6c113813100ce03ec0f88d1d048232e2098c10316e2091c37982e5055204c2050c31d000e2e0c9378159004a09748228d0d037207ec0b6802303a21abc2ec8a4d21be146c9cf915f09020f3c2e48217147e1b0c02285010d0a1a1c42786651fbe02820e8cd77151a2a2c0e8868f0c9e52746ea82431ac107465458a8d1a1a0744343949d1ac210e412080fb196d07460038d3b0352375a0acc31d004a411468681fb02da001c5c18fe3141255cc25a89f303825284a9c817f1416074486c8d1502b229347b185d901b23d220b0c57f1b9d057666e823480b7016c00394dd02660b3485f82fd09ce008c3a38161170a0f74020815d25e22bd21becc2701e62dd21b9cb8b01e657d21a9cc2716ea37646e98dc301e648ea19ac0070c2a2de4197828503c23522197cb79050a34240f68b4c85db096492a405b859a016a12ac0071c6e2bcc5408d791445028612f865305d9016e05084e7000e566c02d90bf0266499c57a405b8142008c273860d00b6001c19a825481430bf42738007065e0d4c12e802506e6047c0bd817902360484a17837d0a4e451c097914509d6028449f437d86a609740128335064d0dce1a9825d004a0c9c273901906690d4e193831d274d0cbe2738327229e008c450432794820992141c035013251cc207828285fb001c99e42ed8262040a173d35f105d0b56003837c85770c8c11a42b5800e1e1450485ee8517001c30a8f63050e2de208bc01324a90326ad3892c8027004c24986e30026045c89480c90646061612c8336822f1b8c6fa40c985161b8c05c8185022e03220c2c36f0dc62a12009c0130319050e36d84f7156224c469d411781721b6c28584f70285004e14586e30db6142c27b80130172045c06481439412061208bc0b90db61a8c36f85bf0286045c28382c725aa209c2b9867a822f1b6c35186df0046050c28384f706de1a4c35d85690851004e37182b505aa004c34884e705d9004e14586e322520ad415d86db079e141c43f82e7022e1a8c285850309ee1b7c29286870ae6212433d94d527d212ac1c490c70252004c18242ed85161b8c15a82bb0db60f3c22a82d50dbe17e469d95890d22131c26a82ed1ee6165c48a8a0114d6274c4e789c10746046433a878b078a0412176c48b088634c215dc2b505aa1b8c36d869b05fa0bb469d8691149e0aea17ec2d50dc642fa176c6e30db60bb47c992d485db0b9c34382b505aa1b8c89481170db61a8c285850309ee1b7c29282ed15621fcc424858929aa4fa409482fd292a0c1648a8a6b1356244c41189c085fb516c1f2810109110bb615a86e30db61a6c16442e7856a0b54371811705161b6c35185070d361b7c27e92350d261a6433d857310fe550c15d42d58dc61b6c283828b0dbe045c35186bb0ad221fc27b8ab110ca160c34d8eff05931b8ca4a82bb922a28044e989cf156a1b0215ac6e32252006c157c2b5055e274a15ac3092b550a2e37186db0a1613dc145823903050abe18789aa85171b8c894828b0db626843a5801a85171b8c36f96010db6142c28184f70046182c21b86e31c12007213dc5e70c1d032637186df22521e9411e40c7818e3ee479283bb1e55031e0638bcb077a3c9a063c3b7086100160638005019109c67d68182800f0694003421d8cee552a0fdc80b13a50746338954b035306a417181ad924e19d449541a993a619d44e7415f82be504a0bbc523259905a610786212391057e0889102821720cc69340d58a7a347a03dcfe103a1006627884f32939001e06a807b0dc6001c0498018817b1a34a4e4093804a14646b64019800e) (ReplayFast.packedGroup 6 0xb2602d872f04650a560038c0f052a31a2163c09704a90ade1ee9012853f016c46a4289800e353c1508346850f008c19942738a4e14941a84255806638d2051c0a30e9d08b6116809f06460dbc1b38a90844f235447586e711d1066e0118007266a137c3e44191800e2ae41a38687032200940b380b903360de402f410b800e31646138285181d033e05c802509c609540f882270d0a045402d80cf0215095611385ab09c602e4003869504aa0992067c2270b52138c02d80b90046001c02283cb04e61a54a168255095646ec0674273844e0f2c54c80250172001c3428dab04e60dc41508e3684e7001c1138a99004a1a1405c84e303e20f5402285ab022a016c0118acf238e2474693885d04db169c6784255844e2a642d485ab022a138c02d80250172001c7b88685285a151c131959d0276349c0fd8d0d031a12ac11c80b9000e095496b8a9f0ba607a46ec425590420952131c2390172001c1ee83e307a2109469c84d304ab04ec5264233800e1a42113c007044e138c34c811500b6009405c81f11a4d089e0bd817909c602e401180070922044c2e7838f0d4a56242a684ab074e34541f2810102ed08260038ab92826353a0f8d0d500bd05de02d80b9187a05fc0b7c03d00b60224048841500aa4ce2089c113004a137c00380950d32017c1a84113804a146426f80070b9e025424886990d222a9402f8e37056e52744a88625000e137c34880950d32009402f822d0a32173c552823900463cd47988af90c6a189c7978f372a4a044c7518111054a089a089c0231ee20494ad9861f07fa213a04ac007012a34ea067c9731239025692a80070b9e009428c84df00b612448a58aa50d32033ca4e8095055204ec15b86f304b2556a067d14b004a146426f805b24aa149c0b7835115e62a0412a81e11fe62a7412c9298812b137c00386990a32173c92a8aa5229608e4011926f004a016c24884d307de033c108866504b208b4aad8b71012a10e468e8e2102ee037c25884ab058e02c408982431ae2103c60941139822103c6ad40cf82ce3eb41a895b2812b1d149378243048e033c37983510542025419784ab058e02c4089870f03da103c5c041139c36103c71440cf965a07b461840958276059c482405f819e016c191825900be0fec15f84ae80bf0c8c02480cf045a08d412c82390c4a1a1409d81670a4e008c02d80070922146494286772ab63684108866502260824119913502ee388402f80dd09620ec404a84ab076607c41a942338a7215ec13986ad252e188c7108d1d1bb9089e94282118b121fca067c0490d0a37f41919573019d066e09d8527054e40b4808819a8323001c5668a95050a29a2067d2550276149c0038f73054e033c0c884d3285a2c545518acd152a153c2bf8285209229a44318a32832313240c840cf82763dcc1538fa324aa08e4011800702f61464670945304ca03ec07280d3019603fc06783350c3e351c014811304120ef40f8848d1acd064609d8fa324aa08e40b385270046001c13280fb045a039406980cb06da03fc7cd8ce1285e044c286840108f610948ac83b3041207c46138ddd1bb206446e542098fb632620f8c1ed12ea1ce43a090070f7607542cd8e2f0c4e38c2089cb4317e22e2c5ba8be917de189c81a40498276059c10483230092065415082350fbd0126191820903e2001c34885a50b563e2c150804909e614040898397042203645348b2505122b32089c66127150126089813b02ce064c293813b09a6001c34885ab0b4a07c4011805b00be542c856839704b208d44bd809100910826191813b1ee60a9c1508fa3000e1a4454c852703ee49546d584d3216e1104098826483ef08e40bd81f1000e1a4402d85ab03ee125c2808dab024e011421480d9158a2a0c1438b0483ef016c0f890dd000e1a442d5920b02763e8c08a85910a4e082426990ad0742112449489dd03ee37e41be83fa83ef21c40588cd5086643220f8c0070d2204ec2938023092220ccaa581d1250a082485b8f9f064610741d88015066503c63e080f0834f05f40d38182839f26a456c8225043631020ddc18d122a174c0f8415d8046001c26f8677024a19e408e890b07fa214c4b883ad06a228ec48c40a786ce097c0128131000e1a4c1b3869509c606f47d7815d037608e4858805b24aa435405381cda1ba4cfc72741bd8a6614ec2d641bb800e42c434986dd1a9e288416f8e97055a4cfc67a86950a663972098c367000e016c153809f05420aa40ac8239045a08d4098811503762b3c6af91c703a2349c86a92f51f46187c07d8df916ea37646138d7d1bba1034015824329b106ee7d0805b020a4954a6a852521aa24540e8818d042e07ec0d48dc91eae39bc7128ea9135621340dd81bd0b9a07dc0e781cd04da1c0210bc63703e328044e989ab1a8a273a0e8c0070922137c69d958b106504c60038347026206320acc3670159052626f8aec814f24540c68131054233f46c388190b2e5172047c0ad24aa045c1a794d50a4a041411a822d00b6008c003808f0db2550434d85070a160f3c053844f28ba33c40a4894309c6219415082a7055253a45ed90e316360ea40f8885305910526047800724aa045c1a7954104ca149404f805b000e1e4c081920b094a3962047c0ad24aa045c1a794d504ca149402d80070dae052415086872776))))) (q (q (q (ReplayFast.packedGroup 6 0x35f455c8d4f021620c40398007046a2ae404f8d4f1f8e043c088800502fe055c0ca809280e7001c55c8239055a01ca085c56702bd033e04580071dde02b411a80ce81fb157404c8255101e499c41840cf800e08e47768da30aba2ae41168e4d18d202640028bb902be03cc2b3883104a9022e04f8323011608b400380cf1c9a0a4c11a8d7c819f022c0028007019e2ee4149823516e9033e11c808b000a001c0678235101e01cc8ba8c6880e7026401580f301561c5c7df80731c5e43fc6b3407381e600ac05587170e1a1bfc027925100e614a40a282551b45033e11a808b0ce2027c0038d3314424cfc1568f8b266a06a2045c08b018302b411a408b80b60afc338809f000a0c8c045891d1f160c9406081f1054e0cdc14482a109be138c34786390516191c2b0892909b5030604f84c703e1022e04f83230472016c00386711b5608b40118259011638dc7c581a9012620cc69d8ab12a960744022838302f2033c15283f908ad022e04f832304b2016c1398289014e0aa40e8817901fe064c6b6407b813200ac140947280bf0014116800701e62e7a025cb4316a6077c3b98c36800b5284002804b000e31a452c805f045a309c149829104f232946078c59021a3f1c03d882f004901ee2f1856d02c2180a02fc04b000a08b401180070172296463494a1184e20dc149829104f200746528c0f144e04340888fc7102e25dc11d404b80960014003805f007e5134af1943b0b8e14cc6068233004a48fc918405f86de00140258007181e29641168c2702160a74652866b0222017c175882e80bf0014025810b000e303c613829d194a00dc00382a11902309c1168c4b0d0a0a8c64c8c370f0615fc883823f249d012e002804b00be001c03d92d9184e513449a801710d901ee0a78863007a0a948d984df00f5017e1b788630d0e0014025949d0d0a171c00387831a1a4114a4a805e8097001c52c40058096030405c800501f9012e06094a10116012c002852702de37f40c84177819e1b0a045d4a1000e022c0608005157205e40bd81768337008c48e93211325022e06080050116050e05c80fd80b62472045c04b0222001409d9045032628f47e3800f28ae016ca7d808a8097012c00282c88183001ca50822d105e030407e801d0bc2179c1b780050286066c02d841482c3066ca0941438336082207ec00504b9030600394a1045a20bc00280af90520972025c005294208b4003804b105e1964133823b04b9012e00280b90096193c132404b800a012c02980af00820f7404640af845a08e4a5080af0cc218940258773000a001c0608e7d1afa39fc6f78e690b6251540ee8e4d293e1a1470340c1800e08e469c8425018203f407b889281fb08e40038143078602642d980fc82873d341218e1e81fb156c01a900a81833d647ad8f411c4e090c3f640af81720014132404b845a528405c8005000e09943128661009649a406080af1cfe39c43938dee818308b40038cc9197a33a46778cc10132157420685f710c102bea5080b9000a0994330862501d20264003815b015e372c7ad80332bb902be2d9840d015e37742ae939d23e502be1248787085e55bc295404b847208b40038e7d1eca33b47ac82490f0e10bc075875702b61dd42954005800e03940578283000a030411c810101f63d6467680fd1eca10bc968804b00a2499c71740fd818208e400380af2942096407d8b1d163e040400285830b8203f4341868504c640fa07ec0071bb2008c7b380a705aa0a741498d4d1dda00f40a781432365030600294a1045a001c0b0882e800b0a0c04c94a1045a001c00282b316020854417878f020220ac6e58603018203f428b40c1800e03ec65e810101ca4ae46b3857f048201440538dbd0316030439086ff03ad0ace14180af2942001c11c81011bb23d7c07d8f590aae33b40628f65257238bc0f094e71d1503165748786800b0964141809901ca52841168007042a20bc3c780fb020220ac3248cbd1b96145c1249271085e1f7439280c5000a01441718d67131a18449354283815e528411680071cfa2afc6be8239037220ac14182b30c062b7468642b3845a001c6be83951d02381c08682931c9a34ec3394283845a001c0578e7d04720586415865904bd02bea50822d000e172c41780fb0202096405781611afa3324738855d142210348f9871d0e0651bc73f92b91bde078473b8569056d058605780412942001c08080fb0506100c206920d1b963d545888ce902c2389c935852f0b1a0e6c80b8c7709ba0aac34c416183c20582141c5b3015e528411685cb000e20bc12c810101f6039414187130e3a3f1438182df006615742ee82b319d2298c30b863519de33ac9068583079e093443b42b38b66010412c80070f0e51f438d82e11e6e38c45908b23055a49ac02b82a7056648c440442e18202001c95c8e191c4e029c31a8573056e38b216fccbd0f0e1c6c6ee92b91acd0a0ea50822d0b96001c41780e5000502bea50822d0b96040407d8007105e0394ac68d3905be00d41419439015e026466442838ab608b42e58007105e096441b80e50e2e1c747e6870311c20a0c73883b528de39dc73f85c1091e2932141c7171f9a1d4438e8703050633345538a4d228e237a16fc007294208b42e5882f1cd2370c67285b3006650e43898fc50f0e1c6c7a692b91c3d) (ReplayFast.packedGroup 6 0x8c881821102ba023c242408b8a3219e424885250046001c1c8933921c621044ab407b800a004c007805b208201e411c836521aa0094025868700f6022c050407b804a08e4007836500b600142cb807a814333840038485011e49cc30e408f800a004c00386d90f721e4a045c00508fe01ee03d945c80f3003c002801306ca016c82090d5122a0aa408282a7004a012c34286870472149404780fb00f22f6c04582170319022e0128023011612b41c8826c811708b4003844908ba05743c9405f97a6103c5ee404b801e00140098365004a08e402d852520820aa486a94d5026207440c6891500f629342cb847f053e007602f8912801f0014003801d0172003c02580251b02016c34990b104b2045c34a80a709be138c07f81bd1f460734530879325aa3eb403d8a4d0b0621da025c01d0172099400e800f0116012c01180071305012e05c8005000e49548a585711252016c34981e3044e16ac035809100964432045c00f003a08e405c8005000e033c045914b0ae2016c34980a1044e16942d5806b0122366c87e80ae8117022c00e81428117033c003808b0b4a0dea067c00f003a08e400380250d2642c436e869503a2138ca2c8af7051a06f467e933f02f60542045c007001e1a4a039c2c316da01cc9418b6280e707b48cc400f800e01cc82f808b001e3e4c00e807304b2016c11c80b90046001c04880af11421a640118073003a02e411c805b04b2022c0078f93012202bc45080251ee21294999800703b6496407640af800a089c2b880b10142452c035801797662eb42078b32801f022c039801d04b2009402d80b9000a001c0578fc7002e003c82f8089221e4aac06782270ae2452c12b8870819f007402d80b9066d02be00e825900b602e4003905f01220cdc067408b80e60074045950b015d03b6297818e819f007405c8005044e15c4050914b00d6414c5b18285173902be00e80af00e5022e04580af8172016c13e408b82f208e428d921304b2016c0118007018246ec31c84c711f61a64330847a80e7007405c8073011602bc13240c1847212ac5178286815f05ec3ec81790172001492a85250472001c3dc939b0db221dcabf83450b12518433d84c72509022e0128f71000a02e408b832524aa016c116945d04ca5354897818d122a01ec0ae89ab053e244c25f89ca80e7007405c8265003a02e40029255022e009402d80730a361464a2e834f00f700140dd81fa80e7007405c800529aa009411c817f222a142408881fb031a245498c8ab5053e244caa2939b00bf04ac182401d815a0d9c002801321260c741b3801d00be096c02d822d247a46dc0dc807320624bf46b7407383720b148188d9480bf00141168ff900b6448c16286088097068ca38401d803a097c00e80070c92012c4d086d88097007402587d700b63a84025d14b000900761b3882b015e196432e8649000e0074011827b000a08b418e804b0372017c5368c1b070e308a02fc05f000e016c1ef405f837208b400384e102b6225402d905f10f2226430982c503ea2e32025c00700b61a642638f73247900161168023000e001402580b900e601ec41b801d10560dbc1b3823b0cb2197413d88310ac2017c270407b809602e44f4804b0172027c11695fb03864f2415a407380960dbc0398007194a01ec02580b914120a5203dc0730096001c6528c2706de0a4c634407380e6012c05c822d000e20dc6258c2704de0d9c0dc85171902091c49c40738d92012e1168007011601cc06a807b194a1dfc060800500e6001c03d8b43011632940bb8c8b005e027c7b88c5901aa327c07680f9231a2ff411a8c2704f2012c63492b10d0a1cfc3a08c9920aa1eec1dd879f0d56100c8ea8ca2818308d403d8073000e022c65281771916027c7b88c5901aa327c52b8a59000a2d0c613827918d21a1c3428c9907762044a4e8c3680f70354039808b045a001c06780c1105e03f408581771d02377c04c855d01e601ec12a81e903be3bbc71982a3054e3adc16c8f38821703f4015800700e608b406a80c1105e033c08a808b021e3a047a78099021603cc1dc94c2821f03f403980c1000e08b406a882f013e3dc40878e691b863a9c04c827901e63b5cafa86851e89043e07e8007045a0354060882f019e103c08788e10f121c740798002821f001c039822d01aa0304417809f1ee203f401580cf022a0eec1dc810b1afa38fc73b82790d0a3932085c40f013216cc7e1888d0e2e1c4c7e68fc50ea20e4ca3940fd800e01cc11680d5018220bc067808b013e00145cd8a3514662fcc5ba80991ee205dc2ae8ba7153e09e43e58bb90d0a1a1c5f4949d03c20dca067c005000e03545f7822d1cfa026406740d5813e297a067c0730116027c11680071ece3dc40798eb12ae620bc6ec82792bea3bb43428f5e80e702b411a80728127539c3898fd680e702b411c8073011600141168007019e024c7408bf3194a0d1c7b3809901e6157412a81df054638ca049c05b015a01cc342809f000a1a1c0f880d5012634346b6817f066a08747d640cf815a01cc0458005045a001c6ef8d7d184e2dd4681837d013200c405587170dfe1a146e9868703aa03546b34073813e0c8c11c809f000a08b400382351a9e2ae47e3801700e634645ad8d031a9a303c07980fc80e7033c11a8005000e0a445ba8c27045a)) (q (ReplayFast.packedGroup 6 0x497c20c939a81eb025c20340ed8056025c1dd84072895030e002807501da013c66d80c51786013401c8c73012e00bc072857729da3c0c1dd944b0e121c7c061898103161b5477b40ed885a036403ac0051e3603145e18c73009e336c07280751c22024c12785770ad63c0c31e8f1480eb001478d80c5178600e4639804f19b600bc0e280751cae3c54124893b27ce3c7c0d2825f026d0366002804b1a6e010c01783452035024e00280c5178600e4639804f19b6036411580931cad0366002804b0ed634da062c0c5007224e2062c00501ca013c66d8c73012e00e40808f0d018a38440288f1b005e09041258e571dee08ac3d285810682097a028c051049e1d22062c00502023c34639804f19b603940e280752572395c78a8f1b295e031421795e91d3a3c0a060c0ed1e05012e0029530807300140be800500722f0ca2680050182036472b803917860404786804f19b600bc78a80c51e364ae45869343029e15dc1a2804b211a2202060c00500722f0c0808f0d18e6013c0608cda81b3001401c8bc302023c34639804f19b608ac060c8672bd23c54aef8f028073001401c8f15014f00142774075800a15ac0178ae515ce0e0a01cc00518e600ac033804f19b6025c2c881e715b638440e28e5700ea00e41518e951fc63c0c1bb85550776029c1c287811f8a1bdc13581f8814f00147f18f0306ee013c66d81c51cae2b9c572949d05463a540d58c730056013404b80e50932029c69b81531bc64d0a053c10721e500e600295e913d228247818f1d1a6e126c01c810705463a5203ac0050482091470882a71ded018e345898080af159c0da404f800a2604002804f1b5a31cc07f8f0d01f62f0c0178057034a3c5412f83bd03da25d407a873e80af00140278dad000a1a2c33e8ec105263c72027c04f04561da429881c2809f00146398e57013208f407f8f0d01f62f0c0178ae515ce013c1d983b7077a3c0c78a80470aee337cae585f50182384478d82f50d1621d2027c00518e6395c04c823d01f62f0c01580ff1e1a00bc0728ae515ce015c0538f0307d2102c66f856b1c22018c027871500e9029e0028fe30479018e0028141268634da02bc005047a039402b8f0321163faa02bc00518e6395c04c823d1e1a102c917817d0abe4ef478e402f800a00bc02b825903b614bc0318a430de1018e002802f00ae496478d80a701fa499c78a8f031e1a18940728cdb085e3a746394057800a036400280571786029c7818f0d076e00bc02e8cdb00c61894072825b04b20304371865f0ca23c541f48f1b0faa10bc74e894b132a26fc0f681ef04a208a2076cfeb18ee4522053c00501fa029c07640fd800a0362053c005005e029c66d82592bd2290c11e40a7800a015c5e18f0d077a31cc015802f0c4a039402682592bd236b411e81ed0aae2b4c03b8f1b0e2215f4a914057800a00bc0d880a70c4a039402b825901f64ae4933810103b631cc66d8f1b1e2a3c34297842f13fa08f43988e9d1e061bec80b402f800a029c708802f178603f4781920d1e2a096407d81012bd2336c7868dad047a078405280c10ca23c6c227842f049e24da07ec0051c2200bc5e180d51e2a03ec0808c7319b6577c786402f800a00bc0f380ed819e3c52017c005005e03b406a8f15077a3c3406cc663130100be002802f005a0362076c005009e189407280770e221eec06a8f1511ce0d6406ccf031fc636b206ac005019f197c4c040c1800a2602057c00507660eec1cd8f02814f00140538259047a02948af40ad800a5582053c99f04b10286324865b0db1027e00283150cea3c4204ac0052719023e00283571c95022e18c831313a501ee002801b05b6016a03cc0050df9016e18c89d2809300145188221044a28da012c0051d0500760028180802713e4282816d12c1004600282da801f0014aeb400782fa0016002836f000d001604f82bb0009001e002823513e6001c2ba9475000b003c1b7801d001e0dbc002801304ba4954312857100b6089c0128011001e0afc183914b00d624747c5950b220a0a9c15080b110e2203426c81190ce21a143b28b29169a40d45aa402580f2035402d800f06de004c0029255045a0094007836f0026012404f85a28093003c1b78add04b9009603d800f06de05ec0098005004a495412c9213123a04ec31c84df0182012203dc00f06de004c002807b24aa096448e800f06de01ec002801324aa00947c582a70542022c342868f03ed022e007836f00f6001400992551f160a9c09d82590ae2089c8a5806b0022044c31c8985000a004c007836f01620044a9d80d917aa2da40f08b80809700f40a440118096003c342868700b619c4009800506de01ec11c808b24aa146c12c86290fb211f40088ad709f62c4a045c00f06de016c0338013057e001404a822724aa02c443891b504b2046426c87b5240602443838147123a066c0948167001601040c9928101b901ee007836f0159012e025807986de003a025c01d0026016c0028091059216ac92a401d8026001405682ec8027003c002801306ca016c00e8185000a0564009401d801e0074002801306ca097a00ec00f00961a1c11c800500260d9402d85250046001c012904105524354a6a891500f201ec33c8677250a022c047850b0db221244e88005122a0074500408f8a3200140098525045a) (q (ReplayFast.packedGroup 6 0x148314083800a020a116c005060508a600290a0843b00143e64217800a1f82070c00501c1085600295c28423001496f420d800a0fda104c0052111080600286ce83f7001439b41f7800a094a0fac005051d07c6002951083df00145ef41e9800a427a0f1c005265d0786002923282eb00140ba401b800a006a0efc00515790776002841e83af001495341d5800a3a3a0e9c00523cd074600289f8839b00149e141c5800a23e20e1c0051a4906f600294ae837700149ee41b9800a09da0d5c005268d06a60028a14834b0014902419b800a47920ccc0050df506560029086832700143e94191800a20f20c7c0051c1d060e0028ef48303001477d417f800a31b20bec0051d7505ee0028ef082f300147844177800a39420b7c0051c1505860028f0482bf0014787415d800a2f120adc0051e2d05660028f2082af00146d94155800a369a0a9c005047905460028b64829b00145714149800a2b820a1c0051de505060028aee826f001450e4131800a2b4208bc005143d044e0028182822300145dd410f800a3c2a085c0051781041e0028e0c820b001463740fd800a2cd207bc0051b5103d60028bbe81df00145be40ed800a3af2075c0051ca503a60028e5481b3001472d40d5800a2e3a067c005168d03160028ba8818700141b440c1800a31e205cc0051e2502be0028f18813b001470a408d800a2f2203bc0051e4500ee00281a501720c3401d4075800a47fc42a86c680d300141804063800a46aa029c0050075014600287c4809b1944a41403f8afe3efc37f81d3220d00e600286ef007500de0028d571c26383461685b12a6500c600294aa805f014c90180dc800300144c081a5000a260400280011e3600bc3288264801300cc883400180ea001403b8f0d18e603dc0028039006e00bc5728ae700122f0c00080af1c2100060028037000200bc11580311cad0026002803f1c22001401b822b0012395a01fc005007231cc03b8001006e17e4017822b0ee6404472b887d0b1a091c1a18ef7027600fc1a78601111500fe00280771e1a3dd478a8001006e17e40178ae711063a7488580c08073001463980771e1a000401b85f9005e336c21780eb00722f0c02692d100d100e60d7803f00c500c6121887c8013001400082f5013231ca000c005006e00bc0048cdb0062014412e8c730456025c72b87870eaa3f4c0008f0d01d202ac00180350806488478140018f0e1d547e98097085e03ac055800125a100c60028037006200e4034c22b1cad00e600280370012336c0188bc3026e31ca018c02f00620972004c037014e0022018c005013900260028031178600dc639802b005e3c5456d81e71c22071480882a70546395c2978ef71d2a0bec16981ab0b6a02649a18247111e080441c8d3700d200243a94031800a00dc0178ae515ce02bc0028c73006e00e4017805104ba08ac72b80991e1a00fc029808d1c2221843aa8fd300622c3478a83dd1e0600d42058afe80630014a4f8d37006203dc0554039800a31cc0028037005e2b94573805104ba08ac72b8099007202be60c90108073001401b802f00a209741158e5700a600fc04683d71e060f8c78a83b31c222c3443085c7293e1d4c78e90371a6d00de03b8005007236b42fc802f1e1a02bc5e180530186033c028949f018a097469b8f15295e00dc2ab857d220e1d043dd859907660ed404680411e05033e0028dad005e2b9457380c51e2a078470890111452163415382a311e2055411e809111b241cca2940c5800a014401780cf04c9030e00280af178600e4760800500a636b484c82911a6e00f4086820d047902be0028dad00ea02bc0028f0d0bf23c54a57855723c502be0028075007236b43b98e1103be001401780cf161501d60178074812700144434039800a36b411e803900ef0014017805116b2260203ac25d00a30014049404f87661b0a01cc0050366336c63985f9005e3c34075842f00722f0c0278f15295e3a74781804100a23b040f580638972220a028c005008200bc5728ae7029a12e444181e11c222bc41ed92f0809f001401c8bc319b631cc78680eb012e49a4708805103ba018a01cc00519b63c342178c7301d6025c2fc80391e2a01d42b4804f076603548488e1103be014203ac00519b631cc78680eb005e3c0c212920708163e14453404f800a3c345728ae70ad2013c0ef8e1101aa0e0a027c00519b610bc2fc802f15ca2b9c0288e1101de0e0a01cc5570afa18bc0f683bd23ad00be00280771786013c66d80751e2a31cc01c8dad012e0394afa8005005e097c049c1a5130101de00281011e1a01dc01c823d009e336c6398097005e03940498e1100a23c6c05780c3179902be00280e5009e336c639809700ee040478680931c22014478d802f015e187c061c981000a01dc0278cdb0daa3bdc1258938815f00142c495110899024e00281011e1a01dc03a804f19b600bc95c926b1e3652bc2c6842f08a2257203bc00500ea3c5401c8dad009e336c01781eb03da07847608bc31c22040495c926b1e1a52bc78d858d054e0aac21784511dee06640c5892480c7018c7604075800a00e44c0867d0d1620d201cc005005e2b9457380390ad6337c0498e108073001403a80d918e603145e1802b009e336c026804b1a6e010c01c80e51e2a030c2fa80ed1e0603d403b83b3015e) (ReplayFast.packedGroup 6 0x56405486aa805b00b4015808d000a198c12f408d8cbe097a016c01b011900ae070801b02e257a4047802d02a601e432f81410322088401541918e622b2480b417182e205de022800682e3050401681711fd20e6411a815282e300b400081f12a8e2aea0a0c519005a001c08995e909fe004c95f40f98546014a016c25f0cba196c0478659111200b407c9149032100b632e86590cb600b400d8263028202e404683bd0106137414883ec82bb0fac04140f588fa020a074c0e9077605da015c663005603d2016c02d0106006c131808d077a02e2067c01b04c602340f3809c805b0ecc0028625019e039412c95e90036098c0ab808d005a027207cd3cb001a2aa207ac1dd01ad033e06b801b011a03e405c403787660a340478fea805b155c0168f868057096400295e901ca1894328865b02a6095c0eb81a9002600ac3b48007022614c402293f28057000401b8551019e08f41de825300563e1a067c0ef02ba03d40b880ce86030c0446f430585964a5447a425d89fe0972163cbbd04f105866518cef058e3772040c08102c10c0e16581a311890c0673c82ba831f1be41654081831e067c040892a831f23a42ec88de82c30aec2ec827882b705740b083bb02b505be077816f0776063a002c3e9000a020a17ec4830105057e0af835d1db90bee0118840856f008413d40d7856e0bec06b827d20ca0484458831510f604544568a551166008419342fb856e22c437586e905eb00840c64287811e24a2119c1670a32044a06bd045116243540b382b7112e2254459830b262e004409d80231f160c947d1806311520a1c3fa905d243e22ac06b8199115a08cc27994fb093a020a143c16700c622a415b802320e219c433a88ad09be0a3a0f2c3a50105073ea7d808283631754143405d88aa118c0c040158362002c00a805d12d9022e00281cf15660ed41de81e517ad00ee01d808a85df00eca3842ed8076452a175c03b134d0b9e01d891685cb00ec55a42e3807649ba058c03b01610b8601d89d685bf00ec4c842db807621c2113c03b044d0b6601d8d0085ab00ec93e42d380761fa2165c03b12910b2601d89c8858700ec48842bb8076270a15bc03b11390ad601d89ca856700ec4e742af8076271a155c03b11a90a9601d89aa854700ec37a429f80760d4214ec03b13150a5601d898e849b00ec4894217807623fa0ddc03b13a906960dd8f5c8143146c050850900c5028604785e9084d023e047806309fe093422a95e900260692047c0a100c6178432d8217007613fc282850b09f229d411d816702da023c1a880f08143018c28580a10076018c285824d090225f432986d88443075c12d829504421c3a14ac25b03ae10e41128bfb16550a4e0d8884f07dd0a4626883ee851f14647e8821112e10a3600d8214834b09bc0d2428b810e020a143c317000109a644f95050c4e564a12ec4f1022507a61f4808283730fd40c0d1690105059600d817881b700ec31286f500a502562e98000810700ec4e08095010626c40dc90451235025601d89c100420254451828f0076008404a88a31382020c4d8834d21da0a2a04ac997010626c404a88af1235025601d89c1031a27ac18a808313622144196809513b6174c0cf800111b64c440fb93ff13ca19d41a58180810727ac01d89c10106246c12e803b13820c2c00d8083123605941948851033e236c27381f713ca144c33a86bd04d2345a041c08321aa27b2041c9eb00762704143885101b6228c041891b17fe279419589c5154e045446d82cd1b5d020e01d89c1277200ec4e0828701b6228c1958851059a020c27c81e913d5036e01d89c1051e00ec4e08287051a554c4f280db0fea464c4f540db807627048a380b710a21e6c82e90650f7a265c08d897b01b6278a147c1a112350a3601d89c10517068c46d42878612006a0dcc1b9277109760d088a2837327b40dc89eb059a05b419881e98226001c851850f022a1f944f241b980763352041c0830e8d06ae2648944830b070c34081b880f700ec03d402180761bbc010802311421a445c1818513d21d2c4dc8191803608ea0c2c03b0dde008401188a10d320b340c2405b82da0642010c03b09ce061401d80210626004427184e709be1bbc0f4891d1706016c2408535137208ea02dc011035605e497b819f121a24ac493869f00b507a6377949481c300ec12e405b803607a4957917325ee05e201cc3152725008627184e709be1bbc1438cc70d4e50a4ada85f9007200ec48e80e10042270c08a805b139e54144e5405b8076270201cc03b00b600e2143c03b050e0eac01c420d8a360832143c259050d0a268dd8006850f00ec273833684bf00ec12f42858a6e1e42141c023002a00348dd896884f700ec00d827b055d0a0627b850b022509f601d891c84f700ec3718b8324a909e601d89d284ef14640e940c3a052128201dc03b05960cf4061425184a2092a139c001015e189c0ac4267993e33b40738bee84cb09941334005800a0cfa138c005290109be002836a81e30014078426d800a09c20d3c005034d09ae0028ac0830f00140c34267800a50da132c00527cd098e00290b884b7001452e4257800a1e820e7c005039d094e00286ec849700145494249800a2b2a122c0051b61090600284e8847b0014516423b800a1dba11cc0050d8d08d60028b488467)))) (q (q (ReplayFast.packedGroup 6 0x1f6152803900fa26f44bf8039054a004411a89b5015a05540708663130e524c4cc820d136505560568235136a26f44bf82a50072004485f810b08be0e8c4128986815b26f44bf89bb054a00e40aa81a1136602b44864235807208d410383f50a3611cc1438422846b1ef415289bb137a524c16789b7044f419408a81d6830b05cc0bec1e50309055628a82cd002206341518d3d0ba642fca1f85910ce2190c9c186b880fb068c469403980260a940aa894110860a9427382cd22ce1ef4851807d040226dc02882c1136606441c0803902f9088e06981e50105088689b8a2a8433079422640e581ca0d82044c0e50111085e072848881bb039406e420b81ca1082103c0e5064d040e072826081bf039406f40e181ca038206bc10301ad04e609c80d6826f04dc06b4085810a035a102c2fd01ad01fe03f80d684030a2c06b41f78902035a0f6c47501ad03fe07f80d68203040406b40d181a2035a03ec07d01ad033606680d681f703ec06b40138026035a0f3c4ff05d1010e02182aa83c70c8406241dd843200aa0ebc6e71389071e373882c8183429c06041c1970629420dbc6e50c75028e17b80a2835f0ecc1cb41a987660e720c8c3b30731020e1f68082830b0f94041417f87ce020a0b9c477010505c61ea808282cb0f5c04141598712020a0a8c38d010504e623f8082826f11e4041413587b2020a042c0850105045e1e48082821716ac04140fd8b52020a07cc3d3010503c61f0808280ff01fc04140ef8752020a06ac3a70105034e2718082817b07dc06b403f805608bc015823701fa035404c810b0056054405e80ef04b6090c430803f0ea502f608581510aae03f406a85b50132014c01580d303fa1d4c7df9223041204dc08b80bc81a7042c0a88557013200ac12383270222039412a82a70411032e1a581e2810302045f140c98c2a358c0f68a9a816321249bc40a580c2076a04ec45b0869024664093ef19c5022e6e282991ea5021e49388e5033e0aca040cf5507763d0203dcf5f00f32fbc1dd8f4a80df040407040498e5640c2009d0d50025010e474830b11a5004e0099135008601bc0b382a30092044c00882cb01f601e44078773106101e683482a1032901be0568167008644d4089851900de43ec0a9406f8196059c089851919c241141074043800e4ef40568049226a034c0038fa5035e010c09c806f054e071c0db82a300221a44165893509c603fc23890ab16d501be0038167054644d406581af022614644259329008623ec2798527277a1a4c66f82b88093004c822803901f100ee8b18078805f09e40d0892a803713940414011856e004400d8279063201ec06b827b009216ac04182ed00de006c13c86b10b2200ec01785a50b3e020404382db078e24a405840878fd6153418c82048103006c13c830f0549012637190bf04f201ec00d830f054a411413e402f809200bc371827b20be01ec0488aab217e04cc99e8a030b4a49ac83282b9024219ac8d18274805f012413c807b00360b34017830f054a05cc13e404980f6035c13c801b01020b34113830f054a067482280488103020403d8747015a09f2040c2b505c606ec03d80d70dc609ec82f808307460bbc300801b04f21ad435980b1090e020440282db06fe0bb48868b852ac90206171827903760ad4300851080f7059413d40758026035a024c0c9049900ee435801f0dce21ba012c5850b061142009c25900ea196c32f86630026009410e95e30115009601281c104b1009603a86510cc60964052865b0cbe004c01280fb089e075c100939f00760124000809d01020ed453280828093096403a865b0cbe198c009802501f608f4100939f0ca200ec0248087058e020418b824b085e0ad2024c0750cb6004c9cf825906260c6417582ae804b075c100802b07d2020c1de83b502b1004e03a865b04b257a404781530352029401287690a621714009800725fe46e2012c25900ea196caf481a902a6023c3318651007608f40788025047204d4020807b0092094209ac0750cc6040a078c0750cc6096432d95e902a606a4047803b005600040208049814a004c14092ff010229941cc402580ea196c12c95e902a606a4047866300920bcc07885310ae6082c925800d05e2070c01284a70732040c1548fde81e357a40d4815300920bcc9f9800d008a081c1788184818f0a9c156802480f70d540c5821680eb00ec12c802100f60a7c81880750c92196432e80f1102a031a03dc259026a01ec135815282b32cdc1128bd680f704d412c81c100f601e209ac165026a16f412c865d155205642f9856d1bfe06cc0ca876d05f205c40fb959682e316f42f981710a320a220b8cfa9276a0a0a0acc51b011e448209ad53904b2059411d40c7abd227f406381e881871364061408b87d2022c041403b84b2001c504803b226a09640a9904511f900ee00380ad02b2212c12c803b01f604d40b38007007a064a01dc03b0055059603d825882b314dc2a2828504b217b20aad3571219050668a8082819f153442286770cdd02a60f88422811b137c41d8852806f0994139402d85a24cfa015c25f005a00dc0158663011902760bf822302a900ae01680370056001432f808d803601e201bc02b0cba1964002402d8f0a097c01589f3000a194c3318001098200b400d80cf006e059413180c1013a) (ReplayFast.packedGroup 6 0x5c40b28fe3202e002c00680290ca6198c06e819701ce441c3a087bb06b203e42ab85990afa3d9207cc5510b321aac2bd81db1c61039e65e8b7501ce309a05ac12125e5024e023809302e6028e10380188127006420d865d042d009e00c8207012600440238171022e059407c8fe30cc6009a049c0190022011c0b881651fc60324331820680e722ec0d082aa80cb04240e684d2804f20c458b88f1162a26245194019808e04e40b8811701f2001c7c980270d2e0064089850509fe23c2013c04702e2009c09c80071f2603e434840279fc6011c0b28171000e011409c811701f2009c0398a1300ca15bc97993f3012608440119367109e4674ad94065808e05947f18171004e284c03980ff000e0114102811701f2054c151806509e614640a540279fc6011c0b2817101fe04e40038f93008a004c102811701f2009c0a982a305aa1a5c03284f32a6e0c12032c1b30422074c366919d02d1009e023816501fe001c0228139022e15bc97993f3023a08440118027027a0192049c49123725602030c29f206205da023cfe3000e01140c3815300c208440e9820f0a62011a030c4190a320642023cfe3008e001c022818702a607cc0d9828100ea040400980bb27e606a403181df0126084424880bd0946058c27f820f014614e432680490042018405a82bf031604b412d418b80220b2c18483630eee1d9c16e869f12c5061e2b7825282ef36f46408ce31e621c2c5e84047808e081c32e8177030e3f8c0c58152830f05dc103865d008e3f8c0a981870a3206ba0bbc04704ee05dc0c84047840e106c20c86610ca6198c023811302db142c0b6816705b1011e7f1892908061894008811302a6142c0b6816702d6011c024820f0416091479a8ed11b7a320479885af2af106be2988211041d061e05d8187035d065e64c8ceb01ce2fa20c5c191035e00343ae417b804204b618782c681bf08f40cc40c582e60632059c22d0041026e1a68020812301d40c640579186067c479404781be024200bc34b0041000e00b8047166608dc5d9822b171a16cc0018bb7018a1adc04c8282808f000c5db82730189005e0628017025a2d8a00bc1dd018a37fc00b8bb2800703140bd8bb30006005e1128b328007001c0238b8d0456000c2b984ab00ad000e001873f20aa011c5c6822b166605ec5d98bad0ea2126400b8057a826078a00bc047171a2ccc1158b630066000c39f8fd302f6005c0598097168a1d043818bb30a5e159c5d8809b12022ed432985208007011c5c6822b16c62ccc019817b1766157400180c5052e43fc5a881e3040e189402b8bb50b62062c5d680170bba1f3c3e88fcd1fa61d440598499012e504c5a2852f0ace4044039418b8ae612aca094057808e2e3450d8a1900ae194c039809b24b2013c252823c808f05ec0f9815302f6011c5d680170315011e0239304831705ec5d980c504362ccc04c80351f063f0c3a8871309323f14ab3827b03fd05ee0bd82371bfe07720bdc0c516c605ec5c6812d045d05ee0f1817b17621964103800282f719ac5b180c504262ccc2b68a1b143216440bd800900e6205c7d684df0a323fec158902d036905ee0628b6304262ccc04c81f30e721cfc7e28fd3037e100c138821d242e2ed47b6886117560ab45bd409b975e2ec45d683b503d1000e0e48b5100ea06340bd809b171a0314115822f16c62ecc00187190ee20a645db81e301463dc416882f11756087c5d780ff032e2d140c583550636018c2e982c2843f026c5c6817b045e2ecc1158075031a18ac31a8bb500ae2ec2001cb3301362e340bd822b16c600cc1178bb30156000c04b8b45081a03fc5d741c982f6026c5c680c504560a5c5b1417b9666026c5c680c5043e08945b18bb300ea08c204dc1f303ba026a02dc05b0041026e04d8bb104fa026c5d88275176601d40bd81f302a603145db86b70b0616cc2b58b330c9a02644468bad02e2072204dc275176616cc03a818d03e6031431a8baf01fe2d1459981530136001c9de8bb70d6e0a0e4468fe3175909d60bd80c50b6e08dc5998b63013200cc05587171f7e0a645db856d04fa2ec488380730b1609d213ec67d04e105ee5da817b175e01d40c6862b0c5e2ecc5d8823704f905ee5da81f300ea03fc0c68b4502f62ccc04d87551fa602ac0018033006a100c5b18bad046e57cc5d98627176109f613e80c516c6084c0f98a1b143201d459981530132159405583830e26469c5bd427d96c600cc59940578b06170c5b180c50532078c02b8bb684eb2d8c062829904e909ee16b8b9c84eb2edc0da81e2839309ec5db8baf04ea2ecc2ac80c50d6e09f45b1856b03922ccc0ee8b8d081a16cc2ef800284fb2edc14c80c484f7193c1034275818a580411b827385322d8a138c011177105ee5a28b8d0f0e2ed2088c111077605ea0abc15702f209c48c0410b821605cc111425784ae07a2135c18d1a7a11844f7408d80461244046426592f61132130d0450041024602482d9012109662c4885e84af11a40404253883602ea128c4650575092e2c1864c848f08043a3423d81de3f8404141938146064a11dd379004108e67f0894c832704340a7819282ff079409b817e846b042c0c6420d8346004a0c2cfe325524ef48f4415587ea0862056c513227501f60c6810b030900e61dd815c804300e403e8021040d)) (q (ReplayFast.packedGroup 6 0x644cd404180320a72013c019000604b40d8401d82b6000e02c807d00060acc020805904f200445538260800701f40b38003008204fc28c80270039000e02c8279005601ac039806d09be124402c80410022061416582c500061a043428a35293a0322035c059008201ac048406d80b20104048806b00e601b434080590082000c16282ca80db006402c827900820acc89887ab0f360bd40dd82bb0022024414a809d056a042c128806d07022f8c0058bd880fb0164020813d012101ce02c8279008201cc1598011154e02440ce8261049901ae03582ca80e720ccaa584a300b2007c0208091033a0a3c126405982e2010201cc4c914662c1c01c8b14804f0244293803d0112009c02c928521b9013e0038043825e45ec110404180e6059ca438019015202dc47288e900e60bd4475869d0276237c40e852700220244192804f11a2010c4cc88e301ba0794069810b00fa03142698041092e140413240dd8022127205bc23300e502a603982f5004602a413c81bb0d3a001c00c82bb21da0c948a380110122047c08d897b056a266414a40a980e6554c054895f059a01cc05480b709ce43b41929019022a075c4b140b785ea2592054c07305ea43b4192955300220b0405b80a9141a281c1b1877920ae464c02740b780e6008c87683252aa6451c0088091024202dc4d1906501ba1ef408d86a112f626644ff40b7aaa643b41928121058202448a380b702ce004418a83630eee1de43cd905d20ae1b2c1ba84bd26d20b3483287bd13f6046c4b54121803227d411389f080e701cc0908091024619c496281a10359048e00c807302420bd4091892b123e24b428a8fbb0ffe1ecc00c82f5125a24ac34e891f024200440488e2b120e2664491803102e6425c493412380e605bc090c01902660b340ba851902423f94091853d0a9505d6126801905660bd40dd82790d3a00440ba8807052a4fc40bb82b502e61ef40c841778032201c3c682f5037609e434e82bb0022024419c93f10d960ad425b84bd00fa09441c092dd078105d600c82790cea0bd40dd869d05760044048859d212e05cc15a8295067226620b9c4e7018a05ca039c073012105ce09981e50a4608d403e8223059a1a5c942886882e3068c048416f83420242070c0191fe900ae18c802a80fb034c03e403f93ea0066070803f02b600620b5c6d500a103860708018827b067412640a18a4a014201fc03f014204f2077c0ef02b905a6312861882cb189432640e58c4a03920b1c62524c9042e085818c82c3189410b40b18c4a09aa010c0b10041032e065802082b71894103404385a2010a01dc62500750286050818c82b318941c141558c4a2f320a8c6250689052ea148020827b186c0c6413984520082034c069004104b63129162823b05d401041178c4a0b92088c62505c1040e31282de81f3074c01040f58c4a53b2074c62503a1039e354802081c7189482640dda91e0082067c62521d20082063c625269502be312932a81471894975408f8c4a105a03dc625262101be0cd802080c7189430f40618d4e008202ac6250c39014631282a2809f0d240104049a64a02ba01fc019040e00fc00585e9038900fe00c81030022023c07a86610cc61974037802b00f6089464c8b430776322a00cc055009e146c0e98013003200440fb80ff02020124011803f0546018201fc049009e0404031816b0016071428d81d3268a17942f585cb000e04540108013003207b40fb813900a2561c4a38e8d0e8e05ec0ad82c7007e1a7c07480a305420ab4104816f05964a5412188ec8147004483e80cf0ce252c40434051809e002c0e280490202018c0b5851b03a6172c0038115004213fc2828013003207dc0c6801103da04e422a853b04da028c0638051033205ec16380870d3e1eba051c021002217e42c5863f0fc6415c06e8325009a028c0648afa81bb162c2c4802100222c0c22b9537058e049434f80870a2605ec35f40c7875e07642c740a9941a0c540dd40a3851a1b5408881828033015400c8049809e002c11b81c48033004c0278055001607dc008813902020fc40318281038a141427f8565045e0e0c125864d009214ec00c868b0cfa07ba00cc16d003101d66ee81610ac63d3202ac04f03ee097a027c04f00ea097c28d800703e20154211404f80ea146c027806303e2108c0a880d30146035c0aa807f0a7e0922051c50500ea53ac41d82fa809f146c05183f521b6108c2b7804e8147028c03a8345009f018c02780068147146c054409584060082049c3ad01a2113202ac00b0f4e15bc009851b0422018c28284ff009e06e402a80d701c6034c41d405582b2146c0228201034d013e27f8505008a013c0d492c50946008c420883b0472035a023c02310a500a60f38112804f015409780888033320479b8bd11c3236f45128e60802b04f4269400d86160252005c0270032002c1819553031d002e0058027031e0062005c093004e011c0b881651fc6028c0058573001a004400a86250cc6098c9928f5f17d2176c3298f60802b198c6e9400d808e028c00585730a62024c0138019002205947f1800d04de198ca29801505e23e2a00ac011032900360b3852f0c4a194c33180e704ce00340ed80c7002900360068c3719462ff4127901c801b57ac9128e308017011c0b980f50c4a024c01380190022) (q (ReplayFast.packedGroup 6 0x3601680370d161d0c016800f004e00ac005868b0d1a014400390dd039a004c0508101293a003411d801701f200ec09c85c326ce015421f8258801b009c18a86e3006a01bc11b800d03ad00d602b8aa7118900ae007801d00260c5401680a1006e1a2c3468051005600d4024809f010d012605b81d6806b001c86e91bb039a07143718023057e014c084812710820a4c032810d03ca0af406783250daa1a7c1b187f7036100ae0038245023e00140d7815b032205440d8402182de1e5a007c02d01421b8c01b868b0d1a003c01582b30cea037404e8515022e012415f803500be03940b080970042079403382ab039a134c08c81290185017e33a80dd013a045c79f838102fa0a540d682b48057003c06e809d006e00b4345868d022e01240508023092220ccaa581250016020406f4021848a025a007c0dd001e00b4346868b0142008c01b802100560aca01ac1b5006a06e40034035800201dc18c800a80571244419819900fe08f4015800a804305bc007802d0d1a1a2c05086e3006e126433a802108aa031415a81e5044605f40478085036a2c64032936703850086009824d0cea14540b782bf00421ca43ce87430556456c53f8119025613640a384ed0f62019c3cc841106fe0a540bf81a9056900862ce91310e860aaa007c0dd000e00dc01680510d161a34371803509e614640b7805b00be058c00780af025a13cc016868d0d16014405080c7046e029416580cb061e01ba007c02300020c3c03c800f0af2039c010407982122c9c11d405f805a1b8c01a851900b602dc0b780130d1600dc03c8f571e7a323c7a886750776017c122808680f304b411b803700f201f416540798116043a02dc045032100d6009803700f2016c0b780b7056620cc01a8081024a552a040c0e1017615dc03b405b806e016a03cc67501ba135c0b78381015a1a7c07c40359066552c092800b030e00d203bc0011eae0a646e34053808a00f40f44041825a05c401a402d802201040168049825a00d618c8000805b010401b8035009201ec1178007032a00b4136404980023d9c14c8dd8806b010402980371fc608dc1158f6700923d2c0608e7d228200d404c81a500ee01e412080f301561c5c7e68675080901e6078869080ef01e4122820b0201010602980370b9605c40b9816f009202a40d2800b008208ac0608077010202647e7801d07760404120408181b21adc74040779e9e1adc0bc4069a1b20572029c0a700a601060b78037050206541508f8b0db6010403b867500b7046c96281d6808305bc35b83151e7206fc02083390275014e01b80531ece01dc05780e30aca16f42dc805a80a7020405780e30aca16f42dc805b00a500b6016803a80b7008c187805b054201a2040c00105320a6c6ec8a991a9901d603f80ee80df040412d403b80de0a840594039826e060201bc00700221a143408687030a097401b8497092219cc01c40378d021a140088687277a00ec01b856d030a01d4009812f293a014c0648747058e0c5416540758112044a01bc6870d024ef40c280110d0a00dc0c6801d293a054c09780c900ea2bec04a808103820552040c02324e61624092884f09a501560bf815d01aa015203ac21502ad00de34086850222059c01b8687277a0614008801d293a04bc0648afb0296007404082cb01fe0c5403a893d0306259a097c013029e040469c81d6811300f47f0814f0111044667084a90d0214e42a08687014a0442089c09703b50446011812504da044c108816d08ad0206029808103d20b2c05b8315025d025e0728140810302040f44033820200cc7ac81110172324c07d800719d200f404b81690456372c13f81d503263aaa0b4cf59192639c40a985b31fc64ef47a081a5111900ce08080b9192604b4117823701f639c46e58ce9013200cc05587131f8a0a643c38f5d1eb615b40c6415184460542047c56f011e06340c0414182c2002c0f28140800705ac00140a18142000a05ac1690005003600680028033006405a416582ca000a05dc0190175039600c80e50005058e001801902c50586001801902c1064600c819081630064058800283b7095c00141d980324b2a02ec05d0005075e00c83008077006401d800281b7036c0014037806e000a0e9c269000505660ac800282ab055400141b7836e000a0a8c151000504b600c812d0005074632080028397072c00141c9a072000a0e2c0190fdd06fe00c82e70005045e00c81170005044600180190221040e081800281eb03d400140e981d2000a0deca17000506e600c92f2836b00648a440e38032038c00141b1837a000a0d7c0192795033e0678002818f000c00c80c6815f000c00c80ae835b4d8c00141a9a5c6000a051c0030032028a047c08f000501ee00c807b0005069e382800283474444001419b90e6000a0cbc0192419063600180192489062e00c91b8830b00647c9406380c6000a0c1c5fd000505ee2fd800282ef175c00141758c4e000a0b9c5d1000505c62ea800282df174c001416780321f1c001415b8032405a09dc019059104be00c89588247006446f4121803227da08dc01913e1042e00c891e81bb006415d40c588b2000a05bc463000502a631a8002813b119c0014091803227ba02ac055000501f62c9800280e71bac001406d8bfe000a028c051000501ae321800280b3) (ReplayFast.packedGroup 6 0x5c00080030012004a001c013003a554c0728003003e00cc00d4001802a00040028029004600740068163000e04540f8800b0042006c00785f902ea01040128847074203343d1400f803a001c08a80290036009c3d887e7002200840e88018801b001c08a801d00060014014801f003601b4015400b801a004401a801f0006002c008801d004200b400d800f0fc601ac03e8018805b2e14002401d803a091c0098005800a0b1a007c1fb001d00aea82800e804f127c0074025a192003a010c0b7001d007e00289fe803700145024019800a258a00bc00513450036002892a8007000c006804f002b0014017400d8006002600a80051965000e00280131256006400d8003004215942db864b01461912001c005001a06244358003019a03440038847058d000e0028015001e006400d8021003e02dc00189a3065a00242b480168043007c00a800f016e067c00c8591001a0624291800703e20454049844b089e13141d080fb019a43249648087103a00aa00fc01f001a00642918021019a001c06980fd011a00c2010c01f001a035a00dc00f001a004400d80b7003200940f8802100710096007800d0022006c05b801f0032035c0038d391fc603340688569026a06140c5815303660bfa010c5650319006e00780b9003634e409682371b96075414c80371eb9006e00c8569032e003406b8007019a0344023818a80330064002818903ca007c041801b058d007e00680fb03e2086200cc015001a067c0078005016e23a443580bd140a0e04003896300b601f479d4001801e005409681770626000200bc02502c900360d080148013003c7928f2d081e31ea002c015001e01cc013816f003e000401f80050aca038c0c685bb0012003400b80b901da19f411b81f4802f003c062805d13390026007801502de007c000800501c616ec2de8565031a00fc00c8009013a02dc062805d1246067c471800d040204cc7be4009829205340ac81e0800b0054007803f02de007c00080af00e6009c0048017017208bc010800524d603ac0f08107000608fc0a14021801e005400f803f002e043c0b78001004e08dc07b8557045e03ac082809900e602e4028801906fe15bc01080a30ef20c941b181eb031e095200bc00f002a00fc0b7801f00020064013809d016e03140698017011e248c0cf88e3001a00f200bc00f002a02dc06980c5013a00fc00f8019000a05f4100802c8013003c01f816f003e000400480b7018a034c00b899c801300540078073001a00fc0b7801f0002009c076810f045e08dc075810501ee02640f580090aae1ce412a8fc503f207f40cd85b500761ff201fc01d002a003c0b7801f000200fc0c68455008616440de823b01b500f610090d30079010e0218015001e05bc00f8001007e059c013800d0a8a002c069869700ea06646704043802a003c003811502de007c000803f02ce16ec2a2818d08aa01cc00c81630b0e01040cc808719c2003439e404181a24c0201fc015001e11540b7801f000201cc00c856d0aca003439e869701a6137c043804b0b0d00b6471819f1245007e18a80148033005418a90d501b5005e047817c802b00741658295002a0aac13c800f000e045400f80bd0566139c009824d0022005c0b7869f061e00d400087af056a006401f4015801e005c01681bb0a4a007c00882c504f205bc006830f00822a9c0008131056601ec28c819904da06ac00a4041802e139c26f82ab154e0aca01ac00f017e069a00bc0070086005c0218041006a093413c800d052a01842928023023a03e428c804900b601140c280d303b21a5a024c00f022a05bc0088519056619d402484d501a644e405b889a8093003c28c82b309e604540b78011121e0aac169913122b61eac276879b03520ad401f80b7223101060208278808700b40dd403f83e204dc0bf80fb043100d604d8f8a8067003c02581d2805b003c3628035016e0074008805100661d1c0164035807e00d4123802c806b1b140088051006900fe3628051005a04cc85f933d01fa50b40e7402d805a0aaa01ec08300160572016c00f005a004c13c826103960a5201dc7e7034500d6007809d0d8a058408180631eb500b60088035005a04fc163800f02de1b14028803b08aa058415a8033001e1a7428a816f01a60fcc0db81c90b221e543fa84110d720dfc33880688077003c3628051056a03140bd8f591eb602bc05a4035801e00b436280b7006a01440b1827917c605140068ee0806b003c05b86c5049a01440ce8032805b0934362802d03ca04f40698137003e07c4003844b0126086407a819901f600c60c5817e805b04fc0ce82c70082003c09f82c702de02dc3628051006600b45f78071059500b600780b70d8a014401980af0d8a08dc165829501d201c40c18bf0801f003c01f4029804602f2007c00f027e075c06e820d001f048c00780dd00e6003400383150342042c8768043016202440b0805900da02e4026815e801f00c408d80dd00e6009c009810b000e04540068315038e0484007869f0f5e091a007c525000e139c011828101f213cc48780170239003601b802d001a552c4198045001e009c005868d0a320284011801d005200ae24881991076035a006c02d0d1a00b400780270056003434580a1039a03940b0809703ca134c003803d0211)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34946 : (runProg 6 (evenMask 217) (s34946,get4 s34946 0) p34946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h48 h70 h78 h84 h87 h88 h90 h91 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1068,(R (R Z5846 u48 48) u112 112),Z1068,Z1068⟩,⟨Z1939,(R Z6903 u70 70),Z1939,Z1939⟩,⟨Z2807,Z7527,Z2807,Z2807⟩⟩,⟨⟨Z176,(R Z4790 u84 84),Z176,Z176⟩,⟨(R u26 Z1313 26),Z6320,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2091,(R Z7015 u70 70),Z2091,Z2091⟩,⟨(R u124 Z3091 124),Z7632,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u88 Z398 88),(R Z5226 u87 87),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1516,Z6638,Z1516,Z1516⟩,⟨(R u109 Z2322 109),Z7200,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z7777,Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z5501 u48 48) u112 112) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1742,Z6799,Z1742,Z1742⟩,⟨(R u49 Z2588 49),Z7435,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4108,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z5998,Z1113,Z1113⟩,⟨Z1990,(R Z6942 u70 70),Z1990,Z1990⟩,⟨(R Z2838 u87 87),Z7552,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 Z1387 91),Z6384,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2178,(R Z7034 u70 70),Z2178,Z2178⟩,⟨(R u45 Z3121 45),Z7710,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u78 Z498 78),Z5291,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u78 Z1559 78),Z6706,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7242,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3385,Z7795,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R Z5577 u48 48) u87 87) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1784,Z6834,Z1784,Z1784⟩,⟨Z2660,Z7451,Z2660,Z2660⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4516,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R Z6066 u70 70),Z1160,Z1160⟩,⟨Z2029,(R Z6965 u70 70),Z2029,Z2029⟩,⟨(R Z2865 u24 24),Z7588,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z321,(R Z4944 u84 84),Z321,Z321⟩,⟨(R u26 Z1424 26),Z6494,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2226 107),Z7094,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3183,Z7737,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5368 u48 48) u84 84) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1602,(R Z6729 u70 70),Z1602,Z1602⟩,⟨(R u113 Z2515 113),Z7271,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z7822,Z3496,Z3496⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z5756 u48 48) u112 112),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1859,Z6851,Z1859,Z1859⟩,⟨(R u113 Z2719 113),Z7472,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4674 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1250 u84 84) u87 87) 88),Z6160,(R u88 (R (R Z1250 u84 84) u87 87) 88),(R u88 (R (R Z1250 u84 84) u87 87) 88)⟩,⟨Z2059,(R Z6996 u70 70),Z2059,Z2059⟩,⟨(R u88 Z2885 88),Z7611,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z351 u87 87),Z5032,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1494,Z6578,Z1494,Z1494⟩,⟨(R u107 Z2272 107),Z7149,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3263 u123 123),Z7758,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5408 u48 48) u84 84) u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u16 Z1644 16),Z6782,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2531 49),Z7407,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3566,Z7847,Z3566,Z3566⟩⟩,⟨⟨Z993,Z5795,Z993,Z993⟩,⟨Z1881,Z6872,Z1881,Z1881⟩,⟨Z2763,Z7491,Z2763,Z2763⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1090 u87 87),(R (R (R Z5864 u48 48) u112 112) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1955,(R Z6912 u70 70),Z1955,Z1955⟩,⟨Z2812,Z7531,Z2812,Z2812⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4797 u84 84) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u26 Z1317 26),Z6332,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2099 u112 112),(R Z7020 u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3095 124),Z7691,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5234 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1520 26),Z6654,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2326 109),Z7210,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z7781,Z3351,Z3351⟩⟩,⟨⟨Z724,(R Z5541 u87 87),Z724,Z724⟩,⟨Z1768,Z6803,Z1768,Z1768⟩,⟨(R u113 Z2613 113),Z7439,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩⟩,⟨⟨⟨Z35,(R (R (R Z4296 u48 48) u84 84) u112 112),Z35,Z35⟩,⟨(R Z1121 u24 24),Z6008,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1994 u70 70),(R Z6948 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2842,Z7557,Z2842,Z2842⟩⟩,⟨⟨Z263,(R (R Z4878 u48 48) u112 112),Z263,Z263⟩,⟨(R u91 Z1392 91),Z6414,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2200,Z7050,Z2200,Z2200⟩,⟨(R u109 Z3150 109),Z7721,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z512,(R (R Z5303 u48 48) u112 112),Z512,Z512⟩,⟨Z1575,(R Z6714 u70 70),Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z7248,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,Z7799,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5583 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),Z6839,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2668 124),Z7455,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3694⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4548 u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1164,(R Z6074 u70 70),Z1164,Z1164⟩,⟨Z2041,(R Z6969 u70 70),Z2041,Z2041⟩,⟨(R u88 Z2870 88),Z7594,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z325,(R Z4951 u84 84),Z325,Z325⟩,⟨(R u91 Z1445 91),Z6526,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2232 107),Z7106,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3232,Z7743,Z3232,Z3232⟩⟩,⟨⟨Z593,(R (R (R Z5377 u48 48) u84 84) u112 112),Z593,Z593⟩,⟨(R u91 Z1610 91),Z6742,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2519 113),Z7286,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,Z7828,Z3505,Z3505⟩⟩,⟨⟨(R Z934 u90 90),Z5767,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1864,Z6855,Z1864,Z1864⟩,⟨Z2731,Z7477,Z2731,Z2731⟩,Z3799⟩⟩,⟨⟨⟨Z147,(R (R Z4696 u48 48) u112 112),Z147,Z147⟩,⟨Z1254,Z6230,Z1254,Z1254⟩,⟨Z2068,(R Z7000 u70 70),Z2068,Z2068⟩,⟨(R u113 Z2924 113),Z7617,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R Z5049 u48 48) u112 112) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1498,Z6592,Z1498,Z1498⟩,⟨(R u45 Z2299 45),Z7162,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3273,Z7763,Z3273,Z3273⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5421 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1655,Z6786,Z1655,Z1655⟩,⟨(R u113 Z2551 113),Z7412,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,Z7852,Z3591,Z3591⟩⟩,⟨⟨Z1003,(R (R Z5807 u48 48) u112 112),Z1003,Z1003⟩,⟨Z1886,Z6877,Z1886,Z1886⟩,⟨Z2776,Z7496,Z2776,Z2776⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5970,Z1095,Z1095⟩,⟨Z1964,(R Z6932 u70 70),Z1964,Z1964⟩,⟨Z2819,Z7535,Z2819,Z2819⟩⟩,⟨⟨(R Z192 u84 84),(R Z4817 u87 87),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u26 Z1321 26),Z6342,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7025 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7696,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z5269,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1528,Z6672,Z1528,Z1528⟩,⟨(R u45 Z2334 45),Z7222,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,Z7785,Z3359,Z3359⟩⟩,⟨⟨Z767,(R Z5547 u87 87),Z767,Z767⟩,⟨Z1772,Z6811,Z1772,Z1772⟩,⟨Z2628,Z7443,Z2628,Z2628⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4352 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,Z6018,Z1128,Z1128⟩,⟨Z2017,(R Z6954 u70 70),Z2017,Z2017⟩,⟨Z2848,Z7565,Z2848,Z2848⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4896 u48 48) u112 112) u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u91 Z1400 91),Z6430,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2204,Z7072,Z2204,Z2204⟩,⟨Z3171,Z7729,Z3171,Z3171⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5322 u48 48) u84 84) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1582,(R Z6720 u70 70),Z1582,Z1582⟩,⟨(R u113 Z2507 113),Z7255,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,Z7811,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5720 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6843,Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z7459,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4602 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1168,(R Z6084 u70 70),Z1168,Z1168⟩,⟨Z2047,(R Z6987 u70 70),Z2047,Z2047⟩,⟨(R u88 Z2875 88),Z7598,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z333,(R (R (R Z4974 u48 48) u87 87) u112 112),Z333,Z333⟩,⟨Z1466,Z6534,Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z7134,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3239,Z7747,Z3239,Z3239⟩⟩,⟨⟨Z606,(R (R Z5388 u84 84) u126 126),Z606,Z606⟩,⟨(R Z1622 u87 87),Z6754,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2523 49),Z7398,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3519,Z7833,Z3519,Z3519⟩⟩,⟨⟨(R Z958 u27 27),(R (R Z5779 u48 48) u112 112),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1873,Z6862,Z1873,Z1873⟩,⟨Z2745,Z7481,Z2745,Z2745⟩,Z3816⟩⟩,⟨⟨⟨Z161,(R (R Z4708 u48 48) u112 112),Z161,Z161⟩,⟨(R u91 Z1292 91),Z6298,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2076,(R Z7004 u70 70),Z2076,Z2076⟩,⟨Z2946,Z7622,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z362 16),(R Z5201 u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1503,Z6602,Z1503,Z1503⟩,⟨(R u109 Z2313 109),Z7188,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3297 124),Z7769,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5459 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u88 Z1666 88),Z6790,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2555 113),Z7416,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3602⟩,⟨⟨(R Z1010 u24 24),(R (R Z5823 u48 48) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1890,Z6882,Z1890,Z1890⟩,⟨Z2783,Z7512,Z2783,Z2783⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,Z5990,Z1103,Z1103⟩,⟨Z1980,(R Z6937 u70 70),Z1980,Z1980⟩,⟨Z2834,Z7545,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z200 1),Z4858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1325 26),Z6350,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2155,(R Z7030 u70 70),Z2155,Z2155⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7703,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u26 Z475 26),Z5276,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1537 26),Z6694,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7226,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3376,Z7790,Z3376,Z3376⟩⟩,⟨⟨(R Z775 u80 80),(R Z5558 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1779,Z6815,Z1779,Z1779⟩,⟨Z2651,Z7447,Z2651,Z2651⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4379 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1136 88),(R Z6044 u70 70),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2022,(R Z6960 u70 70),Z2022,Z2022⟩,⟨Z2857,Z7583,Z2857,Z2857⟩⟩,⟨⟨Z308,Z4926,Z308,Z308⟩,⟨(R (R u91 Z1410 91) u123 123),Z6438,(R (R u91 Z1410 91) u123 123),(R (R u91 Z1410 91) u123 123)⟩,⟨(R u43 Z2214 43),Z7079,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3179,Z7733,Z3179,Z3179⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1592,(R Z6725 u70 70),Z1592,Z1592⟩,⟨(R u113 Z2511 113),Z7263,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,Z7817,Z3488,Z3488⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z5743 u48 48) u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1852,Z6847,Z1852,Z1852⟩,⟨(R u113 Z2712 113),Z7465,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4636,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1243 88),(R Z6100 u70 70),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2052,(R Z6991 u70 70),Z2052,Z2052⟩,⟨(R u88 Z2879 88),Z7602,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z347 u87 87),Z5023,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1477,Z6562,Z1477,Z1477⟩,⟨(R u43 Z2246 43),Z7140,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3258 u123 123),Z7754,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5395 u84 84) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u16 Z1631 16),Z6762,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2527 49),Z7403,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3530,Z7839,Z3530,Z3530⟩⟩,⟨⟨(R u91 Z982 91),(R Z5788 u126 126),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1877,Z6868,Z1877,Z1877⟩,⟨Z2754,Z7485,Z2754,Z2754⟩,Z3822⟩⟩,⟨⟨⟨Z166,(R (R Z4746 u48 48) u112 112),Z166,Z166⟩,⟨(R u26 Z1309 26),Z6310,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2082,(R Z7008 u70 70),Z2082,Z2082⟩,⟨(R u124 Z2986 124),Z7627,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z371 16),(R Z5207 u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1510,Z6628,Z1510,Z1510⟩,⟨(R u109 Z2317 109),Z7193,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,Z7773,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5483 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6795,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,Z7420,Z2574,Z2574⟩,Z3615⟩,⟨⟨Z1063,(R Z5837 u126 126),Z1063,Z1063⟩,⟨(R u109 Z1925 109),(R Z6892 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,Z7521,Z2787,Z2787⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R (R Z5853 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1943,(R Z6906 u70 70),Z1943,Z1943⟩,⟨Z2809,Z7528,Z2809,Z2809⟩⟩,⟨⟨Z178,(R Z4792 u84 84),Z178,Z178⟩,⟨(R u26 Z1314 26),Z6322,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2094,(R Z7016 u70 70),Z2094,Z2094⟩,⟨(R u124 Z3092 124),Z7688,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z5227 u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1517,Z6642,Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z7201,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z7778,Z3328,Z3328⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z5502 u48 48) u112 112),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1754,Z6800,Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z7436,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4196,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z6000,Z1114,Z1114⟩,⟨(R Z1991 u70 70),(R Z6943 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2839 u87 87),Z7553,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4871 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 Z1388 91),Z6398,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2196,(R Z7035 u70 70),Z2196,Z2196⟩,⟨(R u109 Z3143 109),Z7711,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z500,(R (R Z5293 u48 48) u112 112),Z500,Z500⟩,⟨(R (R Z1567 u90 90) u126 126),Z6708,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7244,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3386,Z7796,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z794 16),(R (R (R (R Z5579 u48 48) u87 87) u112 112) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u43 Z1789 43),Z6835,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2662 124),Z7452,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4534 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R Z6068 u70 70),Z1161,Z1161⟩,⟨Z2032,(R Z6966 u70 70),Z2032,Z2032⟩,⟨(R Z2866 u24 24),Z7590,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z322,(R Z4946 u84 84),Z322,Z322⟩,⟨(R u26 Z1425 26),Z6496,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2227 107),Z7097,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3184,Z7738,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z577 16),(R Z5372 u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1604 91),(R Z6730 u70 70),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2516 113),Z7274,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7823,Z3498,Z3498⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5763 u48 48) u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1861,Z6852,Z1861,Z1861⟩,⟨(R u113 Z2720 113),Z7473,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4675 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1251 u87 87) 88),Z6166,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2061,(R Z6997 u70 70),Z2061,Z2061⟩,⟨(R u88 Z2886 88),Z7612,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z5037 u48 48) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1495,Z6580,Z1495,Z1495⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7151,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3264,Z7759,Z3264,Z3264⟩⟩,⟨⟨Z618,(R (R (R (R Z5410 u48 48) u84 84) u112 112) u126 126),Z618,Z618⟩,⟨(R Z1647 u24 24),Z6783,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2532 49),Z7408,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3568,Z7848,Z3568,Z3568⟩⟩,⟨⟨Z997,(R (R Z5797 u48 48) u112 112),Z997,Z997⟩,⟨Z1882,Z6873,Z1882,Z1882⟩,⟨Z2764,Z7492,Z2764,Z2764⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u87 87),(R (R Z5865 u48 48) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1956,(R Z6913 u70 70),Z1956,Z1956⟩,⟨Z2815,Z7532,Z2815,Z2815⟩⟩,⟨⟨Z189,(R Z4798 u84 84),Z189,Z189⟩,⟨(R u26 Z1318 26),Z6334,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2100 u112 112),(R Z7021 u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 Z3096 124),Z7693,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z437 65),Z5258,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1523,Z6658,Z1523,Z1523⟩,⟨(R u109 Z2327 109),Z7216,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3352,Z7782,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z732 16),(R Z5543 u87 87),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1769,Z6805,Z1769,Z1769⟩,⟨(R u113 Z2614 113),Z7440,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4300 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1122 88),Z6010,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1995 u70 70),(R Z6949 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2843,Z7558,Z2843,Z2843⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4884 u48 48) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u91 Z1394 91),Z6418,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2201,Z7068,Z2201,Z2201⟩,⟨(R u109 Z3151 109),Z7722,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5305 u48 48) u112 112) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1576,(R Z6716 u70 70),Z1576,Z1576⟩,⟨(R u49 Z2495 49),Z7249,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,Z7803,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5712 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),Z6840,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2671 124),Z7456,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3707⟩⟩,⟨⟨⟨Z88,(R (R Z4570 u48 48) u112 112),Z88,Z88⟩,⟨Z1165,(R Z6078 u70 70),Z1165,Z1165⟩,⟨Z2043,(R Z6970 u70 70),Z2043,Z2043⟩,⟨Z2871,Z7595,Z2871,Z2871⟩⟩,⟨⟨Z328,(R (R Z4961 u48 48) u112 112),Z328,Z328⟩,⟨(R u124 (R u91 Z1446 91) 124),Z6528,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u107 Z2234 107),Z7126,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3234,Z7744,Z3234,Z3234⟩⟩,⟨⟨Z594,(R Z5383 u84 84),Z594,Z594⟩,⟨(R u91 Z1611 91),Z6749,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2520 113),Z7288,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3506,Z7829,Z3506,Z3506⟩⟩,⟨⟨Z936,(R (R Z5769 u48 48) u112 112),Z936,Z936⟩,⟨Z1866,Z6856,Z1866,Z1866⟩,⟨Z2734,Z7478,Z2734,Z2734⟩,Z3800⟩⟩,⟨⟨⟨Z158,(R (R (R Z4702 u48 48) u112 112) u126 126),Z158,Z158⟩,⟨(R u26 Z1260 26),Z6232,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2072,(R Z7001 u70 70),Z2072,Z2072⟩,⟨(R u113 Z2928 113),Z7618,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z357,(R (R Z5050 u48 48) u112 112),Z357,Z357⟩,⟨Z1499,Z6597,Z1499,Z1499⟩,⟨(R u45 Z2300 45),Z7166,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3279,Z7764,Z3279,Z3279⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5423 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u88 Z1656 88),Z6787,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2552 113),Z7413,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩,⟨⟨Z1004,(R (R (R Z5809 u48 48) u112 112) u126 126),Z1004,Z1004⟩,⟨Z1887,Z6878,Z1887,Z1887⟩,⟨Z2779,Z7497,Z2779,Z2779⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,Z5972,Z1100,Z1100⟩,⟨Z1970,(R Z6933 u70 70),Z1970,Z1970⟩,⟨Z2821,Z7536,Z2821,Z2821⟩⟩,⟨⟨(R Z193 u84 84),(R Z4818 u87 87),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u26 Z1322 26),Z6344,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7026 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7697,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z455,(R (R Z5272 u48 48) u112 112),Z455,Z455⟩,⟨(R u26 Z1530 26),Z6676,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2335 45),Z7223,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3372,Z7786,Z3372,Z3372⟩⟩,⟨⟨(R Z772 u80 80),(R Z5550 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1774,Z6812,Z1774,Z1774⟩,⟨Z2647,Z7444,Z2647,Z2647⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4356,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1130,Z6026,Z1130,Z1130⟩,⟨Z2018,(R Z6955 u70 70),Z2018,Z2018⟩,⟨Z2851,Z7566,Z2851,Z2851⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4897 u48 48) u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u91 Z1403 91),Z6432,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2205,Z7073,Z2205,Z2205⟩,⟨Z3173,Z7730,Z3173,Z3173⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z5329 u84 84) u87 87),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1586,(R Z6721 u70 70),Z1586,Z1586⟩,⟨(R u113 Z2508 113),Z7256,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7813,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5727 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z6844,Z1837,Z1837⟩,⟨(R u49 Z2688 49),Z7460,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4604 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1173 u24 24),(R Z6086 u70 70),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2048,(R Z6988 u70 70),Z2048,Z2048⟩,⟨(R u88 Z2876 88),Z7599,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z335,(R (R Z5007 u48 48) u112 112),Z335,Z335⟩,⟨Z1467,Z6540,Z1467,Z1467⟩,⟨(R (R u107 Z2241 107) u123 123),Z7137,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3241,Z7750,Z3241,Z3241⟩⟩,⟨⟨Z607,(R Z5389 u84 84),Z607,Z607⟩,⟨Z1625,Z6758,Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z7400,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,Z7835,Z3521,Z3521⟩⟩,⟨⟨Z959,(R (R (R Z5781 u48 48) u112 112) u126 126),Z959,Z959⟩,⟨Z1874,Z6863,Z1874,Z1874⟩,⟨Z2748,Z7482,Z2748,Z2748⟩,Z3817⟩⟩,⟨⟨⟨Z162,(R Z4716 u126 126),Z162,Z162⟩,⟨(R u91 Z1293 91),Z6300,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2078,(R Z7005 u70 70),Z2078,Z2078⟩,⟨(R u26 Z2953 26),Z7623,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u16 Z364 16),(R Z5202 u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1506,Z6612,Z1506,Z1506⟩,⟨(R u109 Z2314 109),Z7189,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3308 124),Z7770,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5468 u48 48) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u88 Z1669 88),Z6791,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2556 113),Z7417,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3606⟩,⟨⟨Z1042,(R (R Z5828 u48 48) u112 112),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z6883,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2784 u126 126),Z7516,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,Z5992,Z1104,Z1104⟩,⟨Z1981,(R Z6938 u70 70),Z1981,Z1981⟩,⟨(R Z2835 u87 87),Z7547,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4859,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1326 26),Z6366,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2175,(R Z7031 u70 70),Z2175,Z2175⟩,⟨Z3105,Z7704,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z5280 u48 48) u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1543 u14 14),Z6696,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7238,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3378,Z7791,Z3378,Z3378⟩⟩,⟨⟨Z776,(R (R (R Z5561 u48 48) u87 87) u112 112),Z776,Z776⟩,⟨Z1780,Z6817,Z1780,Z1780⟩,⟨(R Z2653 u60 60),Z7448,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4392 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,(R Z6046 u70 70),Z1139,Z1139⟩,⟨Z2023,(R Z6961 u70 70),Z2023,Z2023⟩,⟨Z2861,Z7584,Z2861,Z2861⟩⟩,⟨⟨Z309,(R (R Z4932 u48 48) u112 112),Z309,Z309⟩,⟨(R (R u91 Z1411 91) u123 123),Z6442,(R (R u91 Z1411 91) u123 123),(R (R u91 Z1411 91) u123 123)⟩,⟨(R u43 Z2217 43),Z7080,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3180,Z7734,Z3180,Z3180⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5336 u84 84) u87 87),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1593 u27 27),(R Z6726 u70 70),(R Z1593 u27 27),(R Z1593 u27 27)⟩,⟨(R u113 Z2512 113),Z7264,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,Z7818,Z3489,Z3489⟩⟩,⟨⟨(R u26 Z897 26),(R (R (R Z5745 u48 48) u112 112) u126 126),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1853,Z6848,Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z7466,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4644 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1247 88),Z6112,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2053,(R Z6992 u70 70),Z2053,Z2053⟩,⟨(R u88 Z2881 88),Z7604,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z348,(R (R Z5024 u48 48) u112 112),Z348,Z348⟩,⟨Z1489,Z6564,Z1489,Z1489⟩,⟨(R u43 Z2251 43),Z7141,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3260 u123 123),Z7755,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5398 u48 48) u84 84) u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u16 Z1635 16),Z6763,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2528 49),Z7404,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,Z7841,Z3531,Z3531⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5791 u48 48) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1878,Z6869,Z1878,Z1878⟩,⟨Z2756,Z7486,Z2756,Z2756⟩,Z3823⟩⟩,⟨⟨⟨Z167,(R (R Z4779 u48 48) u112 112),Z167,Z167⟩,⟨(R u26 Z1310 26),Z6312,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2085,(R Z7010 u70 70),Z2085,Z2085⟩,⟨(R (R Z2997 u90 90) u126 126),Z7628,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5217 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1513,Z6630,Z1513,Z1513⟩,⟨(R u109 Z2319 109),Z7194,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z7774,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z5489 u48 48) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6796,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z7421,Z2575,Z2575⟩,Z3617⟩,⟨⟨Z1064,(R (R Z5838 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u109 Z1930 109),(R Z6897 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2795,Z7522,Z2795,Z2795⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1077,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1077,Z1077⟩,⟨Z1944,(R Z6907 u70 70),Z1944,Z1944⟩,⟨Z2810,Z7529,Z2810,Z2810⟩⟩,⟨⟨Z180,(R (R (R Z4794 u48 48) u84 84) u112 112),Z180,Z180⟩,⟨(R u26 Z1315 26),Z6326,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2096 u112 112),(R Z7017 u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u124 Z3093 124),Z7689,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z406,(R Z5228 u87 87),Z406,Z406⟩,⟨Z1518,Z6646,Z1518,Z1518⟩,⟨(R u109 Z2324 109),Z7205,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,Z7779,Z3337,Z3337⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z5532 u87 87),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1755,Z6801,Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z7437,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4234 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z6002,Z1115,Z1115⟩,⟨(R Z1992 u70 70),(R Z6944 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2840,Z7555,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z239 65),Z4875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 Z1389 91),Z6406,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2197,(R Z7036 u70 70),Z2197,Z2197⟩,⟨(R u109 Z3145 109),Z7714,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z503 78),Z5294,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1572,Z6710,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7246,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3388,Z7797,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (R Z5580 u48 48) u87 87) u112 112),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u107 Z1815 107),Z6837,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2665 124),Z7453,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4536 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1162,(R Z6070 u70 70),Z1162,Z1162⟩,⟨Z2034,(R Z6967 u70 70),Z2034,Z2034⟩,⟨Z2867,Z7592,Z2867,Z2867⟩⟩,⟨⟨Z323,(R (R (R Z4947 u48 48) u84 84) u112 112),Z323,Z323⟩,⟨(R u26 Z1427 26),Z6506,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2228 107),Z7098,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z7739,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z582 16),(R Z5373 u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1605 91),Z6738,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2517 113),Z7281,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7826,Z3500,Z3500⟩⟩,⟨⟨(R Z932 u84 84),Z5764,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1862,Z6853,Z1862,Z1862⟩,⟨(R u113 Z2725 113),Z7474,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R (R Z4676 u48 48) u112 112),Z139,Z139⟩,⟨(R u88 (R (R Z1252 u84 84) u87 87) 88),Z6182,(R u88 (R (R Z1252 u84 84) u87 87) 88),(R u88 (R (R Z1252 u84 84) u87 87) 88)⟩,⟨Z2062,(R Z6998 u70 70),Z2062,Z2062⟩,⟨Z2887,Z7614,Z2887,Z2887⟩⟩,⟨⟨Z353,(R (R Z5042 u48 48) u112 112),Z353,Z353⟩,⟨Z1496,Z6586,Z1496,Z1496⟩,⟨(R u107 Z2277 107),Z7157,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3266,Z7760,Z3266,Z3266⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5411 u48 48) u84 84) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1652,Z6784,Z1652,Z1652⟩,⟨(R u113 Z2549 113),Z7409,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3570,Z7850,Z3570,Z3570⟩⟩,⟨⟨Z998,(R (R Z5802 u48 48) u112 112),Z998,Z998⟩,⟨Z1884,Z6874,Z1884,Z1884⟩,⟨Z2770,Z7494,Z2770,Z2770⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1093,Z1093⟩,⟨Z1959,(R Z6915 u70 70),Z1959,Z1959⟩,⟨Z2816,Z7533,Z2816,Z2816⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4808 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u26 Z1319 26),Z6336,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2101 u112 112),(R Z7022 u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 Z3097 124),Z7694,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5263 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1524 26),Z6662,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2328 109),Z7217,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,Z7783,Z3353,Z3353⟩⟩,⟨⟨Z750,(R Z5544 u87 87),Z750,Z750⟩,⟨Z1770,Z6808,Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z7441,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1123 88),Z6012,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1996,(R Z6950 u70 70),Z1996,Z1996⟩,⟨Z2845,Z7560,Z2845,Z2845⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4889 u48 48) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u91 Z1397 91),Z6422,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2202,Z7069,Z2202,Z2202⟩,⟨(R Z3153 u126 126),Z7725,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z5306 u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1580,(R Z6717 u70 70),Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z7251,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,Z7804,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5715 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),Z6841,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2677 u84 84),Z7457,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4571 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1166,(R Z6080 u70 70),Z1166,Z1166⟩,⟨Z2044,(R Z6982 u70 70),Z2044,Z2044⟩,⟨Z2872,Z7596,Z2872,Z2872⟩⟩,⟨⟨Z330,(R Z4970 u87 87),Z330,Z330⟩,⟨(R u124 (R u91 Z1449 91) 124),Z6530,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u107 Z2235 107),Z7128,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3235,Z7745,Z3235,Z3235⟩⟩,⟨⟨Z599,(R Z5384 u84 84),Z599,Z599⟩,⟨Z1614,Z6750,Z1614,Z1614⟩,⟨(R u113 Z2521 113),Z7289,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3512,Z7831,Z3512,Z3512⟩⟩,⟨⟨Z942,Z5770,Z942,Z942⟩,⟨Z1867,Z6857,Z1867,Z1867⟩,⟨Z2736,Z7479,Z2736,Z2736⟩,Z3810⟩⟩,⟨⟨⟨Z159,(R (R (R Z4704 u48 48) u112 112) u126 126),Z159,Z159⟩,⟨(R u26 Z1261 26),Z6294,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z2073 u48 48),(R Z7002 u70 70),(R Z2073 u48 48),(R Z2073 u48 48)⟩,⟨(R u113 Z2937 113),Z7619,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z5194 u84 84) u87 87),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1500,Z6598,Z1500,Z1500⟩,⟨(R u45 Z2309 45),Z7169,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3289 u48 48) u60 60),Z7765,(R (R Z3289 u48 48) u60 60),(R (R Z3289 u48 48) u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z5426 u48 48) u87 87) u112 112),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u88 Z1660 88),Z6788,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2553 113),Z7414,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3596⟩,⟨⟨Z1005,(R (R Z5810 u48 48) u112 112),Z1005,Z1005⟩,⟨Z1888,Z6879,Z1888,Z1888⟩,⟨(R Z2781 u126 126),Z7498,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4030 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z5976,Z1101,Z1101⟩,⟨Z1972,(R Z6935 u70 70),Z1972,Z1972⟩,⟨Z2827,Z7538,Z2827,Z2827⟩⟩,⟨⟨Z194,(R (R (R Z4821 u48 48) u87 87) u112 112),Z194,Z194⟩,⟨(R u26 Z1323 26),Z6346,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7027 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R Z3101 u123 123) 124),Z7701,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨Z459,Z5273,Z459,Z459⟩,⟨(R u26 Z1532 26),Z6686,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2337 45),Z7224,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,Z7787,Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),(R Z5552 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1775,Z6813,Z1775,Z1775⟩,⟨(R Z2649 u60 60),Z7445,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4364 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1132 88),Z6028,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2020,(R Z6957 u70 70),Z2020,Z2020⟩,⟨Z2852,Z7578,Z2852,Z2852⟩⟩,⟨⟨(R Z273 u14 14),(R Z4903 u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R u91 Z1408 91) u123 123),Z6434,(R (R u91 Z1408 91) u123 123),(R (R u91 Z1408 91) u123 123)⟩,⟨Z2206,Z7077,Z2206,Z2206⟩,⟨Z3174,Z7731,Z3174,Z3174⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5331 u84 84) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1587,(R Z6722 u70 70),Z1587,Z1587⟩,⟨(R u113 Z2509 113),Z7257,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7814,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5733 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,Z6845,Z1849,Z1849⟩,⟨(R u49 Z2694 49),Z7463,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4630 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1241 88),(R Z6088 u70 70),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2049,(R Z6989 u70 70),Z2049,Z2049⟩,⟨Z2877,Z7600,Z2877,Z2877⟩⟩,⟨⟨Z341,(R (R Z5016 u48 48) u112 112),Z341,Z341⟩,⟨Z1468,Z6546,Z1468,Z1468⟩,⟨Z2242,Z7138,Z2242,Z2242⟩,⟨Z3246,Z7752,Z3246,Z3246⟩⟩,⟨⟨Z611,(R (R (R Z5392 u48 48) u84 84) u112 112),Z611,Z611⟩,⟨(R u16 Z1628 16),Z6759,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2525 49),Z7401,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3524,Z7836,Z3524,Z3524⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z5782 u48 48) u112 112),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1875,Z6864,Z1875,Z1875⟩,⟨Z2749,Z7483,Z2749,Z2749⟩,Z3818⟩⟩,⟨⟨⟨Z163,(R Z4737 u87 87),Z163,Z163⟩,⟨(R Z1305 u90 90),Z6306,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2079,(R Z7006 u70 70),Z2079,Z2079⟩,⟨(R u26 Z2965 26),Z7625,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z366,(R (R (R Z5203 u48 48) u84 84) u112 112),Z366,Z366⟩,⟨Z1507,Z6614,Z1507,Z1507⟩,⟨(R u109 Z2315 109),Z7191,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3314 u112 112) u126 126),Z7771,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z5473,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1674 u80 80),Z6792,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2557 113),Z7418,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨Z1044,(R (R (R Z5830 u48 48) u112 112) u126 126),Z1044,Z1044⟩,⟨(R u109 Z1918 109),(R Z6886 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2785 u126 126),Z7517,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4102 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5994,Z1105,Z1105⟩,⟨Z1983,(R Z6940 u70 70),Z1983,Z1983⟩,⟨(R Z2836 u87 87),Z7548,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4863 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1327 26),Z6372,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2176,(R Z7032 u70 70),Z2176,Z2176⟩,⟨(R u45 Z3108 45),Z7708,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u78 Z492 78),Z5284,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u78 Z1548 78),Z6698,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7239,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3380,Z7792,Z3380,Z3380⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R Z5567 u48 48) u87 87) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1781,Z6829,Z1781,Z1781⟩,⟨(R Z2654 u60 60),Z7449,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4402 u48 48) u87 87) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1146 u70 70),(R Z6050 u70 70),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2025,(R Z6962 u70 70),Z2025,Z2025⟩,⟨(R Z2862 u24 24),Z7586,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z310,(R (R Z4938 u84 84) u87 87),Z310,Z310⟩,⟨(R (R u91 Z1412 91) u123 123),Z6446,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u43 Z2222 43),Z7081,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3181,Z7735,Z3181,Z3181⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R (R Z5338 u84 84) u87 87) u126 126),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1599 91),(R Z6727 u70 70),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u113 Z2513 113),Z7268,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,Z7819,Z3491,Z3491⟩⟩,⟨⟨(R u26 Z898 26),(R (R Z5746 u48 48) u112 112),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1856,Z6849,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z7467,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4654 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1248 u84 84) u87 87) 88),Z6118,(R u88 (R (R Z1248 u84 84) u87 87) 88),(R u88 (R (R Z1248 u84 84) u87 87) 88)⟩,⟨Z2055,(R Z6994 u70 70),Z2055,Z2055⟩,⟨(R u88 Z2882 88),Z7608,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z349 u87 87),Z5028,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1490,Z6568,Z1490,Z1490⟩,⟨(R u107 Z2270 107),Z7142,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3261,Z7756,Z3261,Z3261⟩⟩,⟨⟨Z615,(R Z5399 u84 84),Z615,Z615⟩,⟨(R u16 Z1637 16),Z6779,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2529 49),Z7405,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,Z7842,Z3540,Z3540⟩⟩,⟨⟨Z991,Z5792,Z991,Z991⟩,⟨Z1879,Z6870,Z1879,Z1879⟩,⟨Z2757,Z7487,Z2757,Z2757⟩,Z3824⟩⟩,⟨⟨⟨Z172,(R (R Z4785 u84 84) u87 87),Z172,Z172⟩,⟨(R u26 Z1311 26),Z6314,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2087,(R Z7012 u70 70),Z2087,Z2087⟩,⟨(R u124 Z3089 124),Z7629,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z386,(R Z5224 u87 87),Z386,Z386⟩,⟨Z1514,Z6634,Z1514,Z1514⟩,⟨(R u109 Z2320 109),Z7196,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,Z7775,Z3321,Z3321⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z5494 u48 48) u112 112),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6797,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z7422,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩,⟨⟨Z1065,(R (R Z5843 u48 48) u112 112),Z1065,Z1065⟩,⟨(R u109 Z1931 109),(R Z6900 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2796,Z7523,Z2796,Z2796⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1089 u87 87),(R (R Z5856 u48 48) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1950,(R Z6910 u70 70),Z1950,Z1950⟩,⟨Z2811,Z7530,Z2811,Z2811⟩⟩,⟨⟨Z185,(R Z4795 u84 84),Z185,Z185⟩,⟨(R u26 Z1316 26),Z6328,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2097 u112 112),(R Z7018 u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 Z3094 124),Z7690,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5230 u48 48) u87 87) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,Z6650,Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z7209,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7780,Z3339,Z3339⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (R Z5537 u48 48) u87 87) u112 112),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1756,Z6802,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z7438,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4236 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),Z6006,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1993 u70 70),(R Z6945 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2841,Z7556,Z2841,Z2841⟩⟩,⟨⟨(R Z244 u70 70),Z4876,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u91 Z1391 91),Z6410,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2199,Z7038,Z2199,Z2199⟩,⟨(R u109 Z3147 109),Z7717,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z5298 u48 48) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1574,Z6712,Z1574,Z1574⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7247,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5582 u87 87) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),Z6838,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2666,Z7454,Z2666,Z2666⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4546 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1163,(R Z6072 u70 70),Z1163,Z1163⟩,⟨Z2035,(R Z6968 u70 70),Z2035,Z2035⟩,⟨Z2869,Z7593,Z2869,Z2869⟩⟩,⟨⟨Z324,(R (R Z4950 u84 84) u126 126),Z324,Z324⟩,⟨Z1430,Z6520,Z1430,Z1430⟩,⟨(R u107 Z2230 107),Z7104,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3220,Z7740,Z3220,Z3220⟩⟩,⟨⟨Z589,(R Z5374 u84 84),Z589,Z589⟩,⟨Z1608,Z6739,Z1608,Z1608⟩,⟨(R u113 Z2518 113),Z7282,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,Z7827,Z3501,Z3501⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z5766 u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1863,Z6854,Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z7475,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3795⟩⟩,⟨⟨⟨Z141,(R (R Z4694 u48 48) u112 112),Z141,Z141⟩,⟨(R u88 (R Z1253 u84 84) 88),Z6206,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z2065,(R Z6999 u70 70),Z2065,Z2065⟩,⟨(R u49 Z2902 49),Z7616,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,(R (R Z5047 u48 48) u112 112),Z354,Z354⟩,⟨Z1497,Z6588,Z1497,Z1497⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7159,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3268,Z7762,Z3268,Z3268⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5417 u84 84) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u88 Z1653 88),Z6785,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2550 113),Z7410,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,Z7851,Z3589,Z3589⟩⟩,⟨⟨Z999,(R Z5805 u126 126),Z999,Z999⟩,⟨Z1885,Z6875,Z1885,Z1885⟩,⟨Z2772,Z7495,Z2772,Z2772⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1094 u87 87),(R Z5954 u70 70),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,(R Z6916 u70 70),Z1962,Z1962⟩,⟨Z2818,Z7534,Z2818,Z2818⟩⟩,⟨⟨(R Z191 u84 84),(R Z4815 u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u26 Z1320 26),Z6340,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7023 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3098 124),Z7695,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z446 65),Z5267,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1526 26),Z6670,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨Z2329,Z7220,Z2329,Z2329⟩,⟨Z3357,Z7784,Z3357,Z3357⟩⟩,⟨⟨Z764,(R (R (R Z5546 u48 48) u87 87) u112 112),Z764,Z764⟩,⟨Z1771,Z6809,Z1771,Z1771⟩,⟨(R Z2626 u123 123),Z7442,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4350 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1125 88),Z6014,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2006,(R Z6953 u70 70),Z2006,Z2006⟩,⟨Z2846,Z7563,Z2846,Z2846⟩⟩,⟨⟨Z270,(R (R Z4894 u48 48) u112 112),Z270,Z270⟩,⟨(R u91 Z1398 91),Z6426,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨Z2203,Z7071,Z2203,Z2203⟩,⟨Z3169,Z7728,Z3169,Z3169⟩⟩,⟨⟨(R u107 Z545 107),(R Z5317 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1581,(R Z6718 u70 70),Z1581,Z1581⟩,⟨(R u113 Z2506 113),Z7253,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,Z7807,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5716,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1830 107),Z6842,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2681,Z7458,Z2681,Z2681⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4572 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R Z6082 u70 70),Z1167,Z1167⟩,⟨Z2046,(R Z6985 u70 70),Z2046,Z2046⟩,⟨(R u88 Z2873 88),Z7597,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z331,(R Z4971 u87 87),Z331,Z331⟩,⟨(R u124 Z1458 124),Z6532,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2237 107),Z7132,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3236,Z7746,Z3236,Z3236⟩⟩,⟨⟨Z605,(R (R (R Z5385 u48 48) u84 84) u112 112),Z605,Z605⟩,⟨(R u91 Z1617 91),Z6753,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2522,Z7292,Z2522,Z2522⟩,⟨Z3517,Z7832,Z3517,Z3517⟩⟩,⟨⟨Z943,(R (R Z5774 u48 48) u112 112),Z943,Z943⟩,⟨Z1869,Z6858,Z1869,Z1869⟩,⟨Z2743,Z7480,Z2743,Z2743⟩,Z3813⟩⟩,⟨⟨⟨Z160,(R (R Z4706 u48 48) u112 112),Z160,Z160⟩,⟨(R Z1280 u27 27),Z6296,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R Z2074 u48 48),(R Z7003 u70 70),(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨(R Z2942 u123 123),Z7621,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z360,(R Z5197 u84 84),Z360,Z360⟩,⟨Z1501,Z6600,Z1501,Z1501⟩,⟨(R u45 Z2312 45),Z7171,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3295 124),Z7768,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5429 u87 87) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u88 Z1662 88),Z6789,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2554 113),Z7415,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3598⟩,⟨⟨Z1009,(R (R Z5818 u48 48) u112 112),Z1009,Z1009⟩,⟨Z1889,Z6880,Z1889,Z1889⟩,⟨(R Z2782 u126 126),Z7500,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4032 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,Z5978,Z1102,Z1102⟩,⟨Z1975,(R Z6936 u70 70),Z1975,Z1975⟩,⟨Z2830,Z7541,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4854 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1324 26),Z6348,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7029 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7702,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u26 Z469 26),(R Z5275 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1534,Z6688,Z1534,Z1534⟩,⟨(R u109 Z2360 109),Z7225,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,Z7788,Z3375,Z3375⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5554 u48 48) u87 87) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1778,Z6814,Z1778,Z1778⟩,⟨(R Z2650 u60 60),Z7446,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4378 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1134 88),(R Z6042 u70 70),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2021,(R Z6958 u70 70),Z2021,Z2021⟩,⟨Z2854,Z7579,Z2854,Z2854⟩⟩,⟨⟨Z300,(R Z4923 u87 87),Z300,Z300⟩,⟨(R (R u91 Z1409 91) u123 123),Z6436,(R (R u91 Z1409 91) u123 123),(R (R u91 Z1409 91) u123 123)⟩,⟨(R u43 Z2213 43),Z7078,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3176,Z7732,Z3176,Z3176⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5333 u84 84) u87 87),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1588,(R Z6724 u70 70),Z1588,Z1588⟩,⟨(R u113 Z2510 113),Z7261,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3472,Z7816,Z3472,Z3472⟩⟩,⟨⟨Z883,(R (R Z5738 u48 48) u112 112),Z883,Z883⟩,⟨Z1850,Z6846,Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z7464,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4632 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1242 88),(R Z6098 u70 70),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2050,(R Z6990 u70 70),Z2050,Z2050⟩,⟨Z2878,Z7601,Z2878,Z2878⟩⟩,⟨⟨Z344,Z5021,Z344,Z344⟩,⟨Z1471,Z6560,Z1471,Z1471⟩,⟨(R u43 Z2244 43),Z7139,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3252,Z7753,Z3252,Z3252⟩⟩,⟨⟨(R Z612 u80 80),(R Z5393 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1629,Z6760,Z1629,Z1629⟩,⟨(R u49 Z2526 49),Z7402,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3525,Z7838,Z3525,Z3525⟩⟩,⟨⟨(R Z962 u27 27),(R Z5784 u126 126),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1876,Z6865,Z1876,Z1876⟩,⟨Z2750,Z7484,Z2750,Z2750⟩,Z3820⟩⟩,⟨⟨⟨Z164,Z4741,Z164,Z164⟩,⟨(R u26 Z1308 26),Z6308,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2081,(R Z7007 u70 70),Z2081,Z2081⟩,⟨(R u124 Z2975 124),Z7626,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z5206 u84 84) u126 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1509,Z6616,Z1509,Z1509⟩,⟨(R u109 Z2316 109),Z7192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,Z7772,Z3317,Z3317⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5476 u48 48) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6793,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z7419,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨Z1056,(R (R Z5831 u48 48) u112 112),Z1056,Z1056⟩,⟨(R u109 Z1924 109),(R Z6888 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2786 u126 126),Z7520,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4104 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z5996,Z1112,Z1112⟩,⟨Z1986,(R Z6941 u70 70),Z1986,Z1986⟩,⟨(R Z2837 u87 87),Z7551,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),Z4864,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1333 26),Z6378,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2177,(R Z7033 u70 70),Z2177,Z2177⟩,⟨(R u45 Z3115 45),Z7709,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z5287 u48 48) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u78 Z1553 78),Z6700,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7240,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3382,Z7793,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5572 u48 48) u87 87) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1782,Z6833,Z1782,Z1782⟩,⟨(R u124 Z2659 124),Z7450,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1159,(R Z6052 u70 70),Z1159,Z1159⟩,⟨Z2028,(R Z6963 u70 70),Z2028,Z2028⟩,⟨(R Z2864 u24 24),Z7587,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z320,(R Z4943 u84 84),Z320,Z320⟩,⟨Z1413,Z6448,Z1413,Z1413⟩,⟨(R u43 Z2224 43),Z7086,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3182,Z7736,Z3182,Z3182⟩⟩,⟨⟨Z565,(R (R Z5339 u84 84) u87 87),Z565,Z565⟩,⟨Z1601,(R Z6728 u70 70),Z1601,Z1601⟩,⟨(R u113 Z2514 113),Z7270,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7821,Z3495,Z3495⟩⟩,⟨⟨Z906,Z5754,Z906,Z906⟩,⟨Z1858,Z6850,Z1858,Z1858⟩,⟨(R u113 Z2718 113),Z7470,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4656 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1249 u84 84) u87 87) 88),Z6134,(R u88 (R (R Z1249 u84 84) u87 87) 88),(R u88 (R (R Z1249 u84 84) u87 87) 88)⟩,⟨Z2056,(R Z6995 u70 70),Z2056,Z2056⟩,⟨(R u88 Z2884 88),Z7609,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z5031 u48 48) u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1493,Z6570,Z1493,Z1493⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7144,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3262 u123 123),Z7757,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5403 u48 48) u84 84) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u16 Z1641 16),Z6780,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2530 49),Z7406,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3553,Z7845,Z3553,Z3553⟩⟩,⟨⟨Z992,(R Z5794 u126 126),Z992,Z992⟩,⟨Z1880,Z6871,Z1880,Z1880⟩,⟨Z2759,Z7488,Z2759,Z2759⟩,Z3825⟩⟩,⟨⟨⟨Z174,(R Z4789 u84 84),Z174,Z174⟩,⟨(R u26 Z1312 26),Z6316,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2088,(R Z7013 u70 70),Z2088,Z2088⟩,⟨(R u124 Z3090 124),Z7631,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u88 Z389 88),(R Z5225 u87 87),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1515,Z6636,Z1515,Z1515⟩,⟨(R u109 Z2321 109),Z7198,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3322,Z7776,Z3322,Z3322⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5499 u48 48) u112 112),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1731,Z6798,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z7434,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨Z1067,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1067,Z1067⟩,⟨(R u109 Z1936 109),(R Z6902 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2797,Z7526,Z2797,Z2797⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34946 ok34946)
