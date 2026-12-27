import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s40203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872496542763149099064) (lf 1062946279820984368) (lf 57349)) (node (lf 10551960965571011592206) (lf 711652306357305368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624304816) (lf 113259898847256) (lf 106115624304816) (lf 106115624304816)) (node (lf 2089183) (lf 1135017069474971720) (lf 2089183) (lf 2089183))) (node (node (lf 79791760533807327459983364) (lf 3227913) (lf 936852088397889584) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 1409059) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1008911876090232860) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 950363984509779982) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3227955) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486564) (lf 954873085252239432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573321) (lf 8265042151815214858270) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177963) (lf 1099000917779185732) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182728842672787832836) (lf 3228009) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986125593821334) (lf 105562780467216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 1117002670294368328) (lf 6510288981) (lf 6510288981)) (node (lf 1085498367650955440) (lf 7674485122781442850828) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1335443) (lf 16980599019) (lf 15570567272) (lf 1335443)) (node (lf 88521357598865) (lf 1135014318682636312) (lf 88521357598865) (lf 88521357598865)) (node (lf 14295834821) (lf 7600923333064909127704) (lf 14295834821) (lf 14295834821)) (node (lf 942181) (lf 8855337980866691924032) (lf 942181) (lf 942181))) (node (node (lf 110511187435657) (lf 3522833) (lf 12617924658) (lf 110511187435657)) (node (lf 31339370061833) (lf 1491107) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906513093) (lf 1135023662652096540) (lf 15906513093) (lf 15906513093)) (node (lf 108807751488355205487591464) (lf 1310803) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 44531361898509) (lf 3522881) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390276241) (lf 1135039060579942512) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855446076609906933904) (lf 113260972589096) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 69826572574823) (lf 6493884492663606050824) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080563219) (lf 3482023) (lf 2080563219) (lf 2080563219)) (node (lf 12819259563) (lf 7600923328666862616592) (lf 12819259563) (lf 12819259563)) (node (lf 15101272217) (lf 14228570196) (lf 15101272217) (lf 15101272217)) (node (lf 66528306045013) (lf 8781316789903305113614) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13221568645) (lf 1139548161054703836) (lf 1044925280483213348) (lf 13221568645)) (node (lf 319523) (lf 138549404860444) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 927828389891653660) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 9150539933640156676168) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3490077) (lf 1071984267280367720) (lf 9597722763)) (node (lf 8560081976655523119240) (lf 16912449571) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028331806735) (lf 9297915704756752678942) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789159081) (lf 122606687027238) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316511015049) (lf 3359055) (lf 97316511015049) (lf 97316511015049)) (node (lf 168228701880338) (lf 94567663894544) (lf 168228701880338) (lf 168228701880338)) (node (lf 134704470204565) (lf 9150449844055423057960) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788341966) (lf 10738532360) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10330573011789929414664) (lf 3375485) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548461) (lf 711652306021744664) (lf 1548461) (lf 1548461)) (node (lf 1810635) (lf 131954818023496) (lf 1810635) (lf 1810635)) (node (lf 16712114389) (lf 12617629710) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10134610055) (lf 1148555360443547838) (lf 1044926379994841126) (lf 10134610055)) (node (lf 15369347237) (lf 864780749256523806) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147913) (lf 13422362652) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 950340894362599432) (lf 15638241445) (lf 15638241445))) (node (node (lf 1206980094371930122) (lf 3227943) (lf 130855843250256) (lf 1206980094371930122)) (node (lf 130304007577771) (lf 139650191573027) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092016033906830) (lf 116558836432926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726091) (lf 116011630624824) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674566190327676371080) (lf 3318163) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443138213) (lf 92368640737296) (lf 16443138213) (lf 16443138213)) (node (lf 103367511432038938879508502) (lf 16107536496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312605488242360368) (lf 1044909887320424456) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080612379) (lf 878285499884830736) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117047) (lf 9297870665461944008728) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321693) (lf 138553498501216) (lf 6510321693) (lf 6510321693)) (node (lf 16712130743) (lf 9003056024455457079316) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905708437720) (lf 11946688562) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 10200834072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 136349643374616) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1008922876978135124) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209028) (lf 3195149) (lf 104465416306736) (lf 79791760605869320014209028)) (node (lf 31339370061863) (lf 12215222307) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695947) (lf 954873077803057180) (lf 1695947) (lf 1695947)) (node (lf 16577781927) (lf 950349691261059092) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3211577) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 1008922877850550356) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 9150539910550412492830) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091621) (lf 1071984268823871592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268876947) (lf 3195245) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023593) (lf 123154966773776) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288969) (lf 1144027566593523790) (lf 6510288969) (lf 6510288969)) (node (lf 7852679219) (lf 90169349013516) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409359877) (lf 2089211) (lf 16375873652) (lf 1409359877)) (node (lf 123705863954577) (lf 1335324) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 7822320290746845429784) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 9371900858127027437632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3277077) (lf 13959299128) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 13087801408) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906513037) (lf 1117024657037197340) (lf 15906513037) (lf 15906513037)) (node (lf 132506789404841) (lf 1004399484933111844) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 26939175837705) (lf 3227973) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030833297) (lf 6198790635077291409424) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745107) (lf 136350717116456) (lf 1745107) (lf 1745107)) (node (lf 13503521126143666995278) (lf 846754804398145544) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268893319) (lf 3277173) (lf 10268893319) (lf 10268893319)) (node (lf 16845889707) (lf 9298023783451228373008) (lf 16845889707) (lf 16845889707)) (node (lf 9150593986187708924056) (lf 16912924796) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13724936103172250566740) (lf 10738581518) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 11074183301) (lf 9335178535360133824700) (lf 1044938478649671716) (lf 11074183301)) (node (lf 1368227) (lf 756691601501478942) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 1134993975837704220) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 9298239987019668127816) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3440927) (lf 15973449838) (lf 10403045515)) (node (lf 163830118498314) (lf 17046986878) (lf 163830118498314) (lf 163830118498314)) (node (lf 100949364644900102929465358) (lf 900814494077878302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855486620552901755048) (lf 14161362986) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114910844559503) (lf 3490127) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499315) (lf 1008885487810871312) (lf 1499315) (lf 1499315)) (node (lf 9002984002601856041108) (lf 8855364989270316662824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946257) (lf 8560027915313891016712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560971784) (lf 3473789) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980123837) (lf 100065758904344) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 123159127523406) (lf 2056415) (lf 2056415)) (node (lf 16443547861) (lf 130851414065166) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 12617826342) (lf 13356032135)) (node (lf 1324114368224616482) (lf 954870333990141982) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107668906181) (lf 16107044892) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 116007603994632) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988683) (lf 3162411) (lf 134155988795496) (lf 11610988683)) (node (lf 130304812884139) (lf 900825489529700416) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523123217) (lf 138549069316126) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943787) (lf 134154579509304) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252833928) (lf 3473761) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16443220117) (lf 8855193839290336739344) (lf 16443220117) (lf 16443220117)) (node (lf 2023641) (lf 109963377999944) (lf 2023641) (lf 2023641)) (node (lf 132507192107185) (lf 936852085713534984) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080595979) (lf 9664225296) (lf 2080595979) (lf 2080595979)) (node (lf 17114325151) (lf 7084306412609045069848) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 139654083887216) (lf 15101305045) (lf 15101305045)) (node (lf 17114783927) (lf 792723705108496420) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1597573) (lf 2056315) (lf 114361827065936) (lf 1597573)) (node (lf 88521357582479) (lf 107214598766616) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 900819991233363992) (lf 1614019) (lf 1614019)) (node (lf 123709622460577) (lf 1117015865104990304) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 92919001325703) (lf 3162383) (lf 114361021104176) (lf 92919001325703)) (node (lf 57728185999399) (lf 116561320181844) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 954876376337989660) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755017) (lf 950367283447365652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600770206283894702214) (lf 3211583) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446929) (lf 1135023667417153620) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027399313) (lf 9298239963929923944478) (lf 14027399313) (lf 14027399313)) (node (lf 16175177901) (lf 1099008065611399276) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108257235077) (lf 3162479) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405189058732695592) (lf 139647641436176) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 5973286937) (lf 1144037462198173792) (lf 5973286937) (lf 5973286937)) (node (lf 16577880243) (lf 7674638245168773726220) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 68727732084845) (lf 8560036937906308562980) (lf 2483134469)) (node (lf 123708011454617) (lf 105564055535644) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 8855392002071987912728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 9150666030031676768320) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399556) (lf 3424537) (lf 936856487249707076) (lf 7379454317793767399556)) (node (lf 128104984289447) (lf 15033720928) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906611341) (lf 1144050653250650140) (lf 15906611341) (lf 15906611341)) (node (lf 136905372803301) (lf 950367284521107492) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035389090457605750796) (lf 3375433) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132504104607889) (lf 7379382255796850196496) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 1116992774421282856) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 8781316786604770230280) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546503) (lf 3408249) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065187498) (lf 8265042144118633463824) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 680011) (lf 116561118134336) (lf 680011) (lf 680011)) (node (lf 139104664576213) (lf 91268994875406) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1105927) (lf 14093884496544902398014) (lf 127554355527716) (lf 1105927)) (node (lf 1315106069458231330) (lf 94568940027934) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 57729796874249) (lf 900812289282998300) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 9298239990318203011150) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3178789) (lf 130854635290686) (lf 13624500363)) (node (lf 1342130965958639626) (lf 116561320263764) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405666967695) (lf 1080958479173025822) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976939) (lf 1044957720908464176) (lf 7449976939) (lf 7449976939))) (node (node (lf 97317584773261) (lf 3424597) (lf 97317584773261) (lf 97317584773261)) (node (lf 1990835) (lf 1143993478645252112) (lf 1990835) (lf 1990835)) (node (lf 729111) (lf 9371954888128416448552) (lf 729111) (lf 729111)) (node (lf 62129856716849) (lf 747672308692598792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307817394313) (lf 3383707) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 1008889885857382424) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 139651802185806) (lf 1728667) (lf 1728667)) (node (lf 8523817079) (lf 936836693356052500) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 22541666164743) (lf 3293443) (lf 96768432144426) (lf 22541666164743)) (node (lf 127005875314855) (lf 13087604776) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311039013001) (lf 105565330604060) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892455) (lf 1044951121154342920) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3309867) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 954870336271843392) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 954863187164561438) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 127557510332520) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 3162467) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134153036513428) (lf 100067102031888) (lf 134153036513428) (lf 134153036513428)) (node (lf 1728663) (lf 131953610555504) (lf 1728663) (lf 1728663)) (node (lf 132507057856721) (lf 114358336749576) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 878307490117713936) (lf 1269907) (lf 1269907)) (node (lf 35738356228145) (lf 100067102097432) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353237) (lf 900825490804768832) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 91270202982438) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1597575) (lf 8523833459) (lf 1044949473497514064) (lf 1597575)) (node (lf 8191075032088930599054) (lf 954870333587488792) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55531042054213) (lf 1116992773347541016) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714698912) (lf 1144050657008795768) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92918464454789) (lf 3408145) (lf 8781713125362212110384) (lf 92918464454789)) (node (lf 57727649128485) (lf 136352529481848) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906463941) (lf 1144027563506122780) (lf 15906463941) (lf 15906463941)) (node (lf 62129453998121) (lf 14161182740) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394254614662) (lf 3408193) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1369155863667154960) (lf 1117015860944044099) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 132506252353737) (lf 11544100904) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980484269) (lf 15973736558) (lf 16980484269) (lf 16980484269))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 12819341491) (lf 1116992772810670096) (lf 12819341491) (lf 12819341491)) (node (lf 16711885013) (lf 1144052855360962684) (lf 16711885013) (lf 16711885013)) (node (lf 66528306159701) (lf 1044938477039058956) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630814725) (lf 1711436586065690716) (lf 846773497975144484) (lf 4630814725)) (node (lf 1008911880453079192) (lf 116561319460892) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 9298275989428408090648) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 9372081002112122585152) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3375389) (lf 1062963873886077008) (lf 5033271307)) (node (lf 128104447385737) (lf 16643981347) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298791052) (lf 7379454321087469649950) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136904835899561) (lf 1071972720797663268) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88520417992845) (lf 3490121) (lf 88520417992845) (lf 88520417992845)) (node (lf 1080969475564863632) (lf 9297843639466133225488) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974726248130400632852) (lf 7600923341861002149928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017742) (lf 87970057486344) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 1126004372394033306) (lf 9298086833846011674640) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1007643) (lf 138551351017536) (lf 1007643) (lf 1007643)) (node (lf 139104933028053) (lf 936826793187803150) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 9597689991) (lf 140204578889967) (lf 846773498109362214) (lf 9597689991)) (node (lf 125905692598437) (lf 100066161614878) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877768) (lf 131952938975260) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 9372081013107238862932) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559941) (lf 3309861) (lf 8781695128555888640080) (lf 15944059559941)) (node (lf 1053936882281627786) (lf 131954483052656) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 12215107614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960491) (lf 1062965522482430002) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817673) (lf 3359063) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685041829) (lf 819742003263946768) (lf 12685041829) (lf 12685041829)) (node (lf 778263) (lf 13423181896) (lf 778263) (lf 778263)) (node (lf 62129454063665) (lf 792708304966385672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972861642219094152) (lf 3506559) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575607) (lf 774706007527112728) (lf 12953575607) (lf 12953575607)) (node (lf 9224371956932425629850) (lf 138552693194836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798732086666477846630) (lf 10738630676) (lf 13798732086666477846630) (lf 13798732086666477846630)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 936845484885475376) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 878307491728326696) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560226109437932765320) (lf 136351656640540) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 950340894765252622) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789794827) (lf 3244337) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884133) (lf 1116999922857476160) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 7600923336363444011038) (lf 14027448521) (lf 14027448521)) (node (lf 1639371844329750628) (lf 1827004) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1116987275252531216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 927851485944463432) (lf 1630359) (lf 1630359)) (node (lf 1085498367919587536) (lf 134149546344456) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1279072873654468628) (lf 1144003925214478352) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926222979120) (lf 1135001674298916888) (lf 175926222979120) (lf 175926222979120)) (node (lf 1040479) (lf 1135012671428460608) (lf 1040479) (lf 1040479)) (node (lf 13872496543863466164280) (lf 801737501433020464) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 90117) (lf 136905641238745) (lf 1071953479075741744) (lf 90117)) (node (lf 10551960982613777399830) (lf 711652308504789016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115624304800) (lf 116558433779736) (lf 106115624304800) (lf 106115624304800)) (node (lf 1826975) (lf 1144024268729729096) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605864921497911300) (lf 3293449) (lf 1044938479454978096) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 1409187) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181295691) (lf 1116998268757737500) (lf 7181295691) (lf 7181295691)) (node (lf 16577847527) (lf 1071972719321268238) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431691) (lf 3277107) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709976289488486540) (lf 1080973874818842696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178595529) (lf 9298059819944828796958) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484331) (lf 14161576004) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981046451145187346) (lf 3309929) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1107989974220062870) (lf 109960827043856) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 1135017068803883080) (lf 5973385289) (lf 5973385289)) (node (lf 1085497268139327664) (lf 78074720927756) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1597587) (lf 2072827) (lf 1071986464424575084) (lf 1597587)) (node (lf 106113677910169) (lf 1144021517937393688) (lf 106113677910169) (lf 106113677910169)) (node (lf 15369576645) (lf 8855301930079440338968) (lf 15369576645) (lf 15369576645)) (node (lf 876647) (lf 9150485886046581620800) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3391763) (lf 127555295051826) (lf 110512261177481)) (node (lf 57728186064937) (lf 1491011) (lf 57728186064937) (lf 57728186064937)) (node (lf 14027366541) (lf 1144030862041055260) (lf 14027366541) (lf 14027366541)) (node (lf 108807751488355205353373736) (lf 1728672) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 26939175854089) (lf 3547567) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030833321) (lf 1144046259834699888) (lf 132503030833321) (lf 132503030833321)) (node (lf 696403) (lf 116559507521576) (lf 696403) (lf 696403)) (node (lf 69826572574799) (lf 846753704886501384) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080563207) (lf 3506545) (lf 2080563207) (lf 2080563207)) (node (lf 12819259547) (lf 8265006115321614434320) (lf 12819259547) (lf 12819259547)) (node (lf 16711885001) (lf 15033876576) (lf 16711885001) (lf 16711885001)) (node (lf 68727329300565) (lf 81373390077966) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 10000375941) (lf 1139548161054703804) (lf 1071946878650089508) (lf 10000375941)) (node (lf 352291) (lf 138551552344092) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 954849988058529820) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 9298113886230101524552) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3522845) (lf 15570796648) (lf 10403029131)) (node (lf 1044928033423917192) (lf 16912769148) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556295) (lf 9371702681051725103134) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835670185) (lf 116011094556710) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697059465) (lf 3408207) (lf 114908697059465) (lf 114908697059465)) (node (lf 168232929878050) (lf 9663905808) (lf 168232929878050) (lf 168232929878050)) (node (lf 9003002018649834406084) (lf 9298023796645367906344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144045712696983758) (lf 6125057697579801018376) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573028832560988180) (lf 3391869) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2072765) (lf 756688302966538264) (lf 2072765) (lf 2072765)) (node (lf 2056413) (lf 136352864600136) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 9003056021156922195982) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208351879) (lf 1148555359906676926) (lf 1071947978161717286) (lf 11208351879)) (node (lf 125905692565637) (lf 878307491057238046) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013061) (lf 13825064988) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 950349690455752712) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206980094170578948) (lf 3260711) (lf 8781713156148537688168) (lf 1206980094170578948)) (node (lf 103915460059301) (lf 139650191876222) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 123155906297886) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 127557509644344) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638247921714299016) (lf 3375457) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16443138197) (lf 819747500822167568) (lf 16443138197) (lf 16443138197)) (node (lf 1777875) (lf 16644407416) (lf 1777875) (lf 1777875)) (node (lf 13577312604388730732592) (lf 1071931485487300616) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1946378259) (lf 107212047613968) (lf 1946378259) (lf 1946378259)) (node (lf 140200686117023) (lf 9371657641756916432920) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 139653010145376) (lf 8389369941) (lf 8389369941)) (node (lf 17114783987) (lf 127553281785876) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1106053) (lf 1121531563521933528) (lf 12617777208) (lf 1106053)) (node (lf 88521357615255) (lf 10939990040) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 138548666662936) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 1117009268035223636) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84122371432583) (lf 3244301) (lf 8560226095687728234544) (lf 84122371432583)) (node (lf 26940786663433) (lf 12215222435) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925323) (lf 1080973869248479260) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 116008409301012) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955787) (lf 3227961) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 1080980466318344227) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595473) (lf 9150593953745941037086) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177957) (lf 15570985064) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108257235091) (lf 3244397) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524816023577) (lf 131951059927056) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 1008922876307046484) (lf 8120967257) (lf 8120967257)) (node (lf 111830139851395719213236274) (lf 91268860657676) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2483101701) (lf 2056435) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 123708011454623) (lf 1597468) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 9150485864056349065240) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 8855446067257749012544) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3293461) (lf 15570108472) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 13423370312) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611397) (lf 1135039055815114780) (lf 15906611397) (lf 15906611397)) (node (lf 136904835915977) (lf 116009483042852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361882121) (lf 3260741) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751733905) (lf 83572547584016) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 138549740404776) (lf 1728707) (lf 1728707)) (node (lf 140203907735787) (lf 8781289765007005958152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282175639) (lf 3252619) (lf 12282175639) (lf 12282175639)) (node (lf 12013887643) (lf 9371810759746200797200) (lf 12013887643) (lf 12013887643)) (node (lf 761931) (lf 17047142526) (lf 761931) (lf 761931)) (node (lf 139104933028083) (lf 846766899428884494) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 13221666949) (lf 1139544861982818492) (lf 12617809956) (lf 13221666949)) (node (lf 1400995) (lf 756694358199435294) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 1144001175226662940) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 9372081006510169096264) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3473695) (lf 16376103028) (lf 11476787339)) (node (lf 163834346430498) (lf 17047249022) (lf 163834346430498) (lf 163834346430498)) (node (lf 100949364644900102929432590) (lf 927836091842150430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150634525732254580904) (lf 14966669354) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 88520417976457) (lf 3539279) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282388627) (lf 1080943082922541072) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 9150539916047970631720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946225) (lf 8781388844198808289288) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84122774184073) (lf 3506557) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472877) (lf 900803493189877784) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826971) (lf 131955220676686) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 134149948997646) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 7305658333200028598407) (lf 3227907) (lf 114360350015526) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 1080971123556745246) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119310502109321) (lf 16643981340) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 122604673761288) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940485) (lf 3195179) (lf 130857722298476) (lf 9731940485)) (node (lf 130303739125901) (lf 900827140743299136) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 139648580960286) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846250155) (lf 1728568) (lf 16846250155) (lf 16846250155))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 16443023509) (lf 9150341744470226436112) (lf 16443023509) (lf 16443023509)) (node (lf 1777815) (lf 113261912883278) (lf 1777815) (lf 1777815)) (node (lf 132507192074449) (lf 1044938476770623496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579283) (lf 13087408144) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833759) (lf 7822176175558769311768) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 138555109113976) (lf 1843421) (lf 1843421)) (node (lf 16577781943) (lf 1044925284241702948) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138823) (lf 8523849851) (lf 1540256) (lf 1138823)) (node (lf 105014166282383) (lf 864780748853870616) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 927841588997636120) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 1135030263614505056) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110511187370119) (lf 3244303) (lf 8707908134668730171440) (lf 110511187370119)) (node (lf 57727112241161) (lf 123156846370912) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027415749) (lf 1008919572671741980) (lf 14027415749) (lf 14027415749)) (node (lf 66527500754985) (lf 1044951121959649300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927820697673220230) (lf 3244351) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1369129474381381648) (lf 1144030866671910996) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 16175079633) (lf 9372026940224896368670) (lf 16175079633) (lf 16175079633)) (node (lf 16980484325) (lf 1099008066416705644) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295441557) (lf 3244399) (lf 14295441557) (lf 14295441557)) (node (lf 1405189058732695576) (lf 864791193677463568) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 8120901657) (lf 1117024660526923888) (lf 8120901657) (lf 8120901657)) (node (lf 9224480056519836713138) (lf 96766418878476) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 14020088513050675347548) (lf 8781397866791225835556) (lf 4630618117)) (node (lf 123708011454609) (lf 107215269134364) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 9371900836136794882072) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 9298239982621621616704) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3473689) (lf 1044942878306795588) (lf 1138699)) (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298791108) (lf 1144052852273938460) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 132506789388489) (lf 1044951123033391140) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10035389090457605750792) (lf 3408201) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 864788446778294416) (lf 7600743184681767469072) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327135043605) (lf 1135007172930797608) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735759) (lf 81372987424776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282224791) (lf 3424633) (lf 12282224791) (lf 12282224791)) (node (lf 1126004373065187482) (lf 8855337954478412857360) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 679963) (lf 123158187999296) (lf 679963) (lf 679963)) (node (lf 16980549875) (lf 792711603501269006) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1006706695) (lf 14093884496544365527102) (lf 130852890460196) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 107213927727134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485877828) (lf 1409052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 9372081009808703979598) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 127556503011396) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 123157516910627) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 1116987276192055326) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255283307) (lf 14161412144) (lf 8255283307) (lf 8255283307))) (node (node (lf 114909770817677) (lf 3473749) (lf 114909770817677) (lf 114909770817677)) (node (lf 12282388627) (lf 6198817656675055681552) (lf 12282388627) (lf 12282388627)) (node (lf 680007) (lf 9298239969427482083368) (lf 680007) (lf 680007)) (node (lf 62129722695761) (lf 8560036922513145774088) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720660063086346376) (lf 3408255) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 174826644299806) (lf 1116976278524887064) (lf 174826644299806) (lf 174826644299806)) (node (lf 2056395) (lf 123159530176596) (lf 2056395) (lf 2056395)) (node (lf 8121147495) (lf 1044923084413141012) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 1044938479052324906) (lf 13745036271621)) (node (lf 127005875298439) (lf 107214598897704) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035209) (lf 113261912113180) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 1071972718918615048) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3326251) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 1008913531800387648) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 1008906382693105694) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727060930667) (lf 1540179) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403094675) (lf 3195235) (lf 10403094675) (lf 10403094675)) (node (lf 134152365310100) (lf 927836090902626320) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023647) (lf 136351657066616) (lf 2023647) (lf 2023647)) (node (lf 132507057856689) (lf 8781695088973470040072) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 900827137522073616) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 954857689203769368) (lf 175926223028280) (lf 175926223028280)) (node (lf 2072797) (lf 927847088569040960) (lf 2072797) (lf 2072797)) (node (lf 66528440295481) (lf 1044926383753330726) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1204363) (lf 8523833451) (lf 13959954512) (lf 1204363)) (node (lf 8191210140627843104918) (lf 1080947480969109528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940559313576148996) (lf 1135007171857055768) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976446263456) (lf 1144052856032051324) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 92919001325701) (lf 3440913) (lf 129754184122416) (lf 92919001325701)) (node (lf 31338833158153) (lf 138550009159804) (lf 31338833158153) (lf 31338833158153)) (node (lf 13624713357) (lf 1008922871206674460) (lf 13624713357) (lf 13624713357)) (node (lf 66527500509225) (lf 14161510560) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333628944) (lf 1135030264486920288) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 123709085524113) (lf 12215189544) (lf 123709085524113) (lf 123709085524113)) (node (lf 9298240007368016167084) (lf 16376291444) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677910035) (lf 3408241) (lf 1677910035) (lf 1677910035)) (node (lf 12819341483) (lf 1135007171320184848) (lf 12819341483) (lf 12819341483)) (node (lf 14564368537) (lf 12886392896) (lf 14564368537) (lf 14564368537)) (node (lf 68727329415253) (lf 12617613324) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 9463472261) (lf 1711436585663037532) (lf 8560081973902582349860) (lf 9463472261)) (node (lf 1008911880453079184) (lf 123158389325852) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 10603446300) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 7822347338732888768584) (lf 1892515) (lf 1892515))) (node (node (lf 1812062219) (lf 3391773) (lf 1071971073140834384) (lf 1812062219)) (node (lf 128104984289417) (lf 16644333688) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970471896088716) (lf 8264898036627138740254) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 128108474212521) (lf 14161313828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015053) (lf 3539273) (lf 97316511015053) (lf 97316511015053)) (node (lf 1080969475564830864) (lf 9371630615761105649680) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 134704738771141) (lf 7822284270745919422504) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262788374758) (lf 103364831543304) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 31337759301641) (lf 3539321) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581245) (lf 9298239956233342550032) (lf 1581245) (lf 1581245)) (node (lf 104576584825608356753915930) (lf 139650862661696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980582645) (lf 9529917454) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 10134560903) (lf 140204578824383) (lf 8560081975002093977638) (lf 10134560903)) (node (lf 11342749829) (lf 100066498166814) (lf 11342749829) (lf 11342749829)) (node (lf 99135754527527676485861384) (lf 139649520484380) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 9298276029010826690656) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887580933094851559428) (lf 3326245) (lf 127557308317776) (lf 9887580933094851559428)) (node (lf 97318390292645) (lf 138550679928867) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 105563719991326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 14161428530) (lf 7181262891) (lf 7181262891))) (node (node (lf 114910844559497) (lf 3424599) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685041813) (lf 7084261372214724771856) (lf 12685041813) (lf 12685041813)) (node (lf 974919) (lf 13825835086) (lf 974919) (lf 974919)) (node (lf 13577312605488510992464) (lf 846773496096096264) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 972865490711134344) (lf 3539327) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12953575583) (lf 86871619387416) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 139652204838996) (lf 1810525) (lf 1810525)) (node (lf 16712130803) (lf 96766955749396) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 1044931877552980016) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 1080956280485314600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 138550679928860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 116009215311886) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794823) (lf 3309873) (lf 43432789794823) (lf 43432789794823)) (node (lf 130303739076749) (lf 1135012670153392192) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 9150449838557864919070) (lf 15101206735) (lf 15101206735)) (node (lf 1639378441399517284) (lf 1098994320306765886) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 46731190509587) (lf 3342691) (lf 46731190509587) (lf 46731190509587)) (node (lf 855784546461073558) (lf 1135001673762045968) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023575) (lf 954873083708735560) (lf 2023575) (lf 2023575)) (node (lf 1085498367919587504) (lf 6493893502061884063756) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279072873654468620) (lf 1144021517400522768) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691421873) (lf 1144008873553674264) (lf 106115691421873) (lf 106115691421873)) (node (lf 778271) (lf 1144019870683217984) (lf 778271) (lf 778271)) (node (lf 13872496543863466033208) (lf 96767761121328) (lf 13872496543863466033208) (lf 13872496543863466033208)))))) (node (node (node (node (node (lf 90119) (lf 1121531563521933528) (lf 1098975076840013872) (lf 90119)) (node (lf 10551960982613777399822) (lf 878288798956634136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305052832) (lf 123155503644696) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1843297) (lf 954876382914707534) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869319544422404) (lf 3326217) (lf 12617908272) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 1409091) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214667) (lf 1144019866924613660) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 14966439950) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 3309875) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 1135017070347386952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858284177) (lf 9298086841542593069086) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104127639725) (lf 14966980688) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981044251920580612) (lf 3342697) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 113259361976336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 1144024268058640456) (lf 8120901717) (lf 8120901717)) (node (lf 1990771) (lf 103364831576076) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 17114816755) (lf 15839002732) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 107212987154460) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490495621) (lf 9150449835259330035736) (lf 13490495621) (lf 13490495621)) (node (lf 942183) (lf 9371846814931498893376) (lf 942183) (lf 942183))) (node (node (lf 110512261243017) (lf 3178773) (lf 127555966140472) (lf 110512261243017)) (node (lf 57727649128457) (lf 1597622) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906611409) (lf 1080987063388209180) (lf 15906611409) (lf 15906611409)) (node (lf 136905372803303) (lf 1826976) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44531361898505) (lf 3178821) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751766673) (lf 1144052856904466556) (lf 106114751766673) (lf 106114751766673)) (node (lf 942163) (lf 123156577386536) (lf 942163) (lf 942163)) (node (lf 69826438324303) (lf 76974940848136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893331) (lf 3391859) (lf 10268893331) (lf 10268893331)) (node (lf 16845889715) (lf 8855301925681393827856) (lf 16845889715) (lf 16845889715)) (node (lf 14564270233) (lf 16107618416) (lf 14564270233) (lf 14564270233)) (node (lf 13724936103172250681444) (lf 103364831592462) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 11074117765) (lf 1139548161054572732) (lf 11006312484) (lf 11074117765)) (node (lf 417827) (lf 139648916504604) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 1008893184392282140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 9371900862525073948744) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3359007) (lf 1071986466303623276) (lf 11476770955)) (node (lf 1044931881915957384) (lf 16912449603) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644900102929465414) (lf 11544018974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063176) (lf 950363986120392742) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97317584773263) (lf 3440975) (lf 97317584773263) (lf 97317584773263)) (node (lf 1378164161560985618) (lf 100065222033424) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8117540287063797563540) (lf 9371810772940340330536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974385) (lf 6493992579054663139336) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252196339615170568) (lf 3416479) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980091053) (lf 94568200765464) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 139651399532616) (lf 1810587) (lf 1810587)) (node (lf 16980549861) (lf 127552879132686) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13355835527) (lf 1148553160883421374) (lf 11140530214) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 900827138461597726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 14227767324) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 1004392885984198664) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206980094371930116) (lf 3309863) (lf 129757942218856) (lf 1206980094371930116)) (node (lf 95119232770189) (lf 139650191573059) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 131951999451166) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846282987) (lf 127558314950712) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850316) (lf 3408225) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12684927125) (lf 7084306408210998558736) (lf 12684927125) (lf 12684927125)) (node (lf 1827033) (lf 16912842876) (lf 1827033) (lf 1827033)) (node (lf 132507192107241) (lf 9127264264) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946378251) (lf 9663963152) (lf 1946378251) (lf 1946378251)) (node (lf 12819292319) (lf 92369177608216) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 136355548954736) (lf 6241820701) (lf 6241820701)) (node (lf 16577880247) (lf 130851816718356) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1138821) (lf 136905708339416) (lf 1310776) (lf 1138821)) (node (lf 88521357615247) (lf 10201096216) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 139648178307096) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1135023666544738388) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92918464454791) (lf 3293453) (lf 8707800048277673082928) (lf 92918464454791)) (node (lf 57727649128487) (lf 12215222339) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663115) (lf 1135017065582231580) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266164902) (lf 116011094409236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 3277113) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446953) (lf 1080980466318344259) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101206729) (lf 9298167906335885885470) (lf 15101206729) (lf 15101206729)) (node (lf 16980517101) (lf 15571083368) (lf 16980517101) (lf 16980517101))) (node (node (lf 14295408787) (lf 3309933) (lf 14295408787) (lf 14295408787)) (node (lf 66524279021593) (lf 136349106503696) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288921) (lf 1080980470345105492) (lf 6510288921) (lf 6510288921)) (node (lf 16577896691) (lf 792710503989641228) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630585349) (lf 2056427) (lf 747687701855387684) (lf 4630585349)) (node (lf 106113677861009) (lf 12215148572) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369674949) (lf 7822347312344609701912) (lf 15369674949) (lf 15369674949)) (node (lf 1925349) (lf 9298167925027583557696) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 3375385) (lf 15972810808) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 13826023502) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832672909) (lf 1144046255204073500) (lf 14832672909) (lf 14832672909)) (node (lf 136904835915945) (lf 122606552809508) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44533509398541) (lf 3293509) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607913) (lf 819738704729014288) (lf 132504104607913) (lf 132504104607913)) (node (lf 1990867) (lf 139649252048936) (lf 1990867) (lf 1990867)) (node (lf 132507192090831) (lf 78074452492296) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546515) (lf 3277175) (lf 10671546515) (lf 10671546515)) (node (lf 16845791403) (lf 7600959357463881646096) (lf 16845791403) (lf 16845791403)) (node (lf 1007709) (lf 109964048269376) (lf 1007709) (lf 1007709)) (node (lf 136905641320661) (lf 90169483231246) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13221798021) (lf 2089087) (lf 114360215797796) (lf 13221798021)) (node (lf 1466531) (lf 878294296917508126) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 11274616860) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 8855392031758801862734) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3490079) (lf 107764890763326) (lf 13624270987)) (node (lf 1342130965958639626) (lf 105565331415104) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644899552838074382) (lf 954857689606422558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579047833768) (lf 122607358115888) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 97316510998665) (lf 3375445) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308953267) (lf 1116971880478375952) (lf 16308953267) (lf 16308953267)) (node (lf 729159) (lf 8855446054063609479208) (lf 729159) (lf 729159)) (node (lf 62129856913489) (lf 90169080578056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929289) (lf 3539325) (lf 88520954929289) (lf 88520954929289)) (node (lf 16980091053) (lf 927825091356753944) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 136353267253326) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 792721505279934484) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8781695105466144456742) (lf 1122313)) (node (lf 10847144904496058220550) (lf 1144021518340046878) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 16912449564) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 116011094310920) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 3244331) (lf 11611021453) (lf 11611021453)) (node (lf 103915728511141) (lf 927847087293972544) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412305) (lf 864791194616987678) (lf 53331750412305) (lf 53331750412305)) (node (lf 15772246187) (lf 1826872) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 103366039732372) (lf 9371702673355143708688) (lf 103366039732372) (lf 103366039732372)) (node (lf 1728711) (lf 116560447766612) (lf 1728711) (lf 1728711)) (node (lf 132507192074417) (lf 12617580552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671579275) (lf 107214598701072) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287656606) (lf 8264898033328603856920) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980386013) (lf 139654620758136) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363702) (lf 11007164452) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1204359) (lf 8389615731) (lf 12751994942) (lf 1204359)) (node (lf 105014032031887) (lf 878307490654584856) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 954863186761908248) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 1144037462869262432) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110512261111943) (lf 3293455) (lf 8781695110963702595632) (lf 110512261111943)) (node (lf 31339370061861) (lf 123158389948512) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906513099) (lf 1080977167783411740) (lf 15906513099) (lf 15906513099)) (node (lf 66528037642313) (lf 1062965520469164052) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927828394321764490) (lf 3350935) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1369155863667154984) (lf 1080987068958376032) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15101206673) (lf 9372062969021915398174) (lf 15101206673) (lf 15101206673)) (node (lf 139104127590573) (lf 15839420524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408773) (lf 3285391) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058262794264) (lf 900819990696493072) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272277) (lf 1135039059036438640) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 936825693676175372) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 1711436586065756268) (lf 91270471270436) (lf 2483200005)) (node (lf 864779649745617040) (lf 109964249595932) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5302198343) (lf 9298167903037351002136) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 9298276011418640646208) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3490073) (lf 13154877508) (lf 1006739467)) (node (lf 97318121808009) (lf 16107462768) (lf 97318121808009) (lf 97318121808009)) (node (lf 990906280788394124) (lf 92369580261406) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132506789388457) (lf 1044957720103157796) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389090457605734408) (lf 3424585) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1080969475564863656) (lf 7822104113566684741648) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632900) (lf 1144014372185554984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485263) (lf 747685508200841224) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282159239) (lf 3449251) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065121946) (lf 9150485859658302554128) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1007691) (lf 131954281152576) (lf 1007691) (lf 1007691)) (node (lf 16443662549) (lf 7674638246268285353998) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617319431) (lf 14093884494345342271550) (lf 93469628776486) (lf 2617319431)) (node (lf 1315106069256880132) (lf 10940039198) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135164195684672269221896) (lf 12215222300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 9150666041026793046100) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3227941) (lf 130855037943876) (lf 1155085)) (node (lf 15772000427) (lf 123157516910659) (lf 15772000427) (lf 15772000427)) (node (lf 131405532717199) (lf 1135001674701570078) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742795) (lf 14966718512) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844559501) (lf 3490133) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308953267) (lf 774706006990241808) (lf 16308953267) (lf 16308953267)) (node (lf 974931) (lf 1491116) (lf 974931) (lf 974931)) (node (lf 62129722695729) (lf 8781397851398063046664) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 174830805057599) (lf 1134990677302804504) (lf 174830805057599) (lf 174830805057599)) (node (lf 1663131) (lf 131955623329876) (lf 1663131) (lf 1663131)) (node (lf 8523800691) (lf 1071944682177413140) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 40134925950981) (lf 3326211) (lf 12617859114) (lf 40134925950981)) (node (lf 819747502366670982) (lf 864783491727163427) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262142083443769540) (lf 116560447045660) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 14966390792) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 3178801) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812916909) (lf 1080969474624847936) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843385361) (lf 1135007172259708958) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930661) (lf 1728700) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013707411) (lf 3228003) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675118133396) (lf 1008900884195442704) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1826967) (lf 138550680322172) (lf 1826967) (lf 1826967)) (node (lf 132507057660081) (lf 127552476479496) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1279038238836817932) (lf 1080971122617221136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 1008900884732313624) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 1008911881861857344) (lf 794719) (lf 794719)) (node (lf 66528306077753) (lf 11141382182) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1335435) (lf 17114833147) (lf 1062977066146562152) (lf 1335435)) (node (lf 8191210140627843104910) (lf 1080947480969371672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 1144014371111813144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 7600959383852160712768) (lf 843877) (lf 843877))) (node (node (lf 110511187370117) (lf 3457297) (lf 130853695766576) (lf 110511187370117)) (node (lf 57728185999397) (lf 138551552737404) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906463885) (lf 1080980466318344220) (lf 15906463885) (lf 15906463885)) (node (lf 108807751488355205487820840) (lf 116012436684880) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9346855575561) (lf 3473729) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124835161333628944) (lf 1144037461594194016) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132505178546321) (lf 105564391079976) (lf 132505178546321) (lf 132505178546321)) (node (lf 1957999) (lf 16376389748) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 3441009) (lf 2080579607) (lf 2080579607)) (node (lf 12685041835) (lf 1144014370574942224) (lf 12685041835) (lf 12685041835)) (node (lf 15101272265) (lf 13423263816) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867109) (lf 127552744914956) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 10000343173) (lf 139105067245805) (lf 96768029491236) (lf 10000343173)) (node (lf 1008911880453030032) (lf 131952334995484) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512007) (lf 864777994168942620) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 9298086864632337252424) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3440925) (lf 13960183888) (lf 2885804043)) (node (lf 792726454291169416) (lf 16643981379) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062970472298741900) (lf 8855193846986918133790) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 136905372803273) (lf 14966620196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059469) (lf 3162443) (lf 114908697059469) (lf 114908697059469)) (node (lf 8855301943827363070096) (lf 711647907975233552) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134705007206597) (lf 8265006128515753967656) (lf 134705007206597) (lf 134705007206597)) (node (lf 1080995317913796814) (lf 1044923083607834632) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759285257) (lf 3187075) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 9372062961325334003728) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 116561655005256) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 936852086116188174) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208302727) (lf 140204310388927) (lf 96768163708966) (lf 11208302727)) (node (lf 15369314469) (lf 100066161877022) (lf 15369314469) (lf 15369314469)) (node (lf 128106595147973) (lf 1490972) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 9372081019704308629600) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3162407) (lf 8781713142954398154832) (lf 9887580933094851559428)) (node (lf 103915728511147) (lf 138550679928899) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297806) (lf 109961766567966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960235) (lf 14966734898) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844690577) (lf 3359067) (lf 114910844690577) (lf 114910844690577)) (node (lf 16443220147) (lf 9150296708473952649232) (lf 16443220147) (lf 16443220147)) (node (lf 581655) (lf 14228488276) (lf 581655) (lf 581655)) (node (lf 13577312605488510992432) (lf 8560081958509419560968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 972865490711117960) (lf 13087719459) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17114341567) (lf 819742003800817688) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 131956428636256) (lf 6510321749) (lf 6510321749)) (node (lf 17114800375) (lf 12617678868) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 11811618864) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 1080956277062393896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769480) (lf 139650191573020) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 950349690858405902) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961376916589078724614) (lf 3326257) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884109) (lf 1135014321366990912) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948559) (lf 9298023791147809767454) (lf 16174948559) (lf 16174948559)) (node (lf 1639378441600868452) (lf 14966833214) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 46731190542357) (lf 3178857) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 1144008873016803344) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002143725928598) (lf 1008916279237279816) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8892402629997261095088) (lf 639588116658765836) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1279072873654419468) (lf 89620398440472) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691323553) (lf 12215058456) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 927851486615552072) (lf 1843423) (lf 1843423)) (node (lf 113643491687329514818043960) (lf 103365905481776) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))))) (node (node (node (node (node (lf 155655) (lf 136905708437736) (lf 11812470832) (lf 155655)) (node (lf 10551960982613777367054) (lf 94568939978776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115489988768) (lf 131951596797976) (lf 106115489988768) (lf 106115489988768)) (node (lf 12986944728738600517712) (lf 1144027567264612430) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209030) (lf 3178765) (lf 8560145030894435418160) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 1597612) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 927851479636181020) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911015) (lf 122606285127700) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431687) (lf 3178809) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709976289488437388) (lf 1144024269602144328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353743) (lf 8855392005370522796062) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906726061) (lf 1062977069569114216) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981046450943836164) (lf 3178861) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953443865) (lf 116557896908816) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 1117005968829251662) (lf 5973385241) (lf 5973385241)) (node (lf 8255348851) (lf 10738565132) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 872488965) (lf 17114816747) (lf 15973220462) (lf 872488965)) (node (lf 106113677910161) (lf 13087637532) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 9298023787849274884120) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 8265069192104676802624) (lf 942187) (lf 942187))) (node (node (lf 6198790635083801870468) (lf 3227925) (lf 1540152) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 12886237248) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832771213) (lf 1135030259721961500) (lf 14832771213) (lf 14832771213)) (node (lf 132506789404873) (lf 1004393987374891044) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398543) (lf 3195205) (lf 44533509398543) (lf 44533509398543)) (node (lf 132504104607917) (lf 684626310076760080) (lf 132504104607917) (lf 132504104607917)) (node (lf 679955) (lf 131952670539816) (lf 679955) (lf 679955)) (node (lf 69826438291535) (lf 6493893499862860808200) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671562903) (lf 3178869) (lf 10671562903) (lf 10671562903)) (node (lf 12819194011) (lf 9150449830861283524624) (lf 12819194011) (lf 12819194011)) (node (lf 16711884953) (lf 16644489336) (lf 16711884953) (lf 16711884953)) (node (lf 13724918087124272316500) (lf 936836692953399310) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 13221601413) (lf 1139548160517701820) (lf 936852087592583204) (lf 13221601413)) (node (lf 1351843) (lf 139651063988252) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 1080950779503951900) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 8855446071655795523656) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3408159) (lf 15839232108) (lf 13624254603)) (node (lf 1044931881915941000) (lf 16913031292) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100948774286038799349235726) (lf 100067102146590) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063144) (lf 14161330214) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114909770817679) (lf 3457359) (lf 114909770817679) (lf 114909770817679)) (node (lf 1378164161560985618) (lf 864770297587531792) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002018649834406036) (lf 7822320299542938452008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 738665109437841416) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988168) (lf 3441021) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559213) (lf 10200776728) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 116562057658446) (lf 1827019) (lf 1827019)) (node (lf 16980549845) (lf 129751902421006) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11208417415) (lf 9408965512754617893054) (lf 1044938478783889446) (lf 11208417415)) (node (lf 1324080283297005574) (lf 954852741804097566) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 114912455598217) (lf 15033171996) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 1004399483054063624) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940491) (lf 3326247) (lf 130857453863016) (lf 9731940491)) (node (lf 130303739125925) (lf 139651064447102) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 136350046027806) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943819) (lf 129756532932664) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252850312) (lf 3440993) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443220133) (lf 7822176171160722800656) (lf 16443220133) (lf 16443220133)) (node (lf 1777863) (lf 17047060606) (lf 1777863) (lf 1777863)) (node (lf 132507192107217) (lf 882808890184990728) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080595987) (lf 10939924496) (lf 2080595987) (lf 2080595987)) (node (lf 17114325175) (lf 819747501359038488) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 138554572243056) (lf 8389369885) (lf 8389369885)) (node (lf 17114783975) (lf 747687708834709540) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1335429) (lf 136905574121688) (lf 104466222415934) (lf 1335429)) (node (lf 105014166282395) (lf 13087473688) (lf 105014166282395) (lf 105014166282395)) (node (lf 614467) (lf 864791194214334488) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 1144030865799495764) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110510650499207) (lf 3326221) (lf 8781587024572645507120) (lf 110510650499207)) (node (lf 31338833174537) (lf 13087719596) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772278987) (lf 1144024264971190300) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 950363984912433172) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 3309881) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62125695639569) (lf 1080980471888609364) (lf 62125695639569) (lf 62125695639569)) (node (lf 16174948553) (lf 9371954882630858309662) (lf 16174948553) (lf 16174948553)) (node (lf 139104396091565) (lf 1071986467847127148) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268876933) (lf 3342701) (lf 10268876933) (lf 10268876933)) (node (lf 1405158271937216536) (lf 138548129792016) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 8120901705) (lf 1080987067414872160) (lf 8120901705) (lf 8120901705)) (node (lf 16443662515) (lf 846773496364531724) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 846768000416923684) (lf 1409392645)) (node (lf 123705863905425) (lf 13087719452) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295801989) (lf 8265096191712208519192) (lf 14295801989) (lf 14295801989)) (node (lf 1990885) (lf 9371954901322555981888) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399558) (lf 3408153) (lf 12752224318) (lf 7379454317793767399558)) (node (lf 97318121824393) (lf 14228676692) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906414733) (lf 1135043453861691420) (lf 15906414733) (lf 15906414733)) (node (lf 128108608430249) (lf 116011094540324) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398537) (lf 3342661) (lf 44533509398537) (lf 44533509398537)) (node (lf 132503030800529) (lf 7084234350616960499728) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728659) (lf 864791195288076328) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 720657313366704136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282159251) (lf 3375481) (lf 12282159251) (lf 12282159251)) (node (lf 855787295240175770) (lf 7822320286348798918672) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761883) (lf 113262583201856) (lf 761883) (lf 761883)) (node (lf 16712114419) (lf 846767998940528654) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 7231862348606289805445) (lf 14093884496544902529118) (lf 8781695104366632828964) (lf 7231862348606289805445)) (node (lf 1315073083908046852) (lf 94568603475998) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729259970569) (lf 100066832744476) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 9150539936938691559502) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3522847) (lf 114361960628286) (lf 11476885643)) (node (lf 1342130965958639626) (lf 109964250497096) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858267791) (lf 1008900885134966814) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052578913616040) (lf 116011094638640) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114908697043081) (lf 3391829) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466515) (lf 1134986279256293392) (lf 1466515) (lf 1466515)) (node (lf 974937) (lf 9298167911833444024360) (lf 974937) (lf 974937)) (node (lf 62129856913457) (lf 6494001586253917896712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520954912905) (lf 3359103) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 954846689523630104) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 138552290541646) (lf 2056403) (lf 2056403)) (node (lf 8121147507) (lf 87970862792724) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 130853024677926) (lf 13745036271623)) (node (lf 100616656707719) (lf 11275624488) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668971721) (lf 17046683676) (lf 128107668971721) (lf 128107668971721)) (node (lf 9003074085041038983332) (lf 950367282642059272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11610988677) (lf 3260715) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 954868685058244672) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 900819991636017182) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224444023324234301610) (lf 122608298721342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3539297) (lf 3422724115) (lf 3422724115)) (node (lf 134153036513444) (lf 11543904272) (lf 134153036513444) (lf 134153036513444)) (node (lf 2023635) (lf 123157517533280) (lf 2023635) (lf 2023635)) (node (lf 132507191877809) (lf 104462731952136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302683) (lf 864780748316999696) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 11543969816) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 139654889193596) (lf 1810645) (lf 1810645)) (node (lf 2039929) (lf 792724804620124198) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1335431) (lf 8389615723) (lf 13154648132) (lf 1335431)) (node (lf 105014031999119) (lf 900827138058944536) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 1008906382290452504) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 1135043457754038392) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 84122371432581) (lf 3375377) (lf 127555160834096) (lf 84122371432581)) (node (lf 26940786647049) (lf 131954482970736) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027415693) (lf 1135020364117164060) (lf 14027415693) (lf 14027415693)) (node (lf 66528037642281) (lf 1098994317488193556) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927828394321764486) (lf 3375425) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1369155862660448272) (lf 1117015860944044067) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16174948497) (lf 9372080983420424912926) (lf 16174948497) (lf 16174948497)) (node (lf 15906676909) (lf 15973638254) (lf 15906676909) (lf 15906676909))) (node (node (lf 954846693886673028) (lf 3342703) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511308769138242289688) (lf 1008906381753581584) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14564368585) (lf 1144050656337707128) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867123) (lf 936852085981970444) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 4630683653) (lf 1711436586065756252) (lf 792723698129174564) (lf 4630683653)) (node (lf 1008894837821472912) (lf 116559171977244) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6912860231) (lf 9371954879332323426328) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 9372062987713613070400) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3522841) (lf 1044949475376562256) (lf 2885787659)) (node (lf 128104984289445) (lf 16107724912) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062963874826322060) (lf 819747501761691678) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 136904835899593) (lf 1062965521542905892) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79724190736521) (lf 3457353) (lf 79724190736521) (lf 79724190736521)) (node (lf 1080961228892078224) (lf 9150269686876188377104) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762089264516544363790356) (lf 7379562412976084877352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773452495) (lf 792721504474628104) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6715326495144419672198) (lf 3473785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126003272882405530) (lf 9298059812248247402512) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 614427) (lf 136352327729216) (lf 614427) (lf 614427)) (node (lf 139104933028069) (lf 96766553096206) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2617368583) (lf 115457101795695841518534718) (lf 792724797640802342) (lf 2617368583)) (node (lf 11611218085) (lf 13087522846) (lf 11611218085) (lf 11611218085)) (node (lf 99135754527523827993837576) (lf 109962706092060) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564517) (lf 9372026969911710318676) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3260709) (lf 8707908152260916215888) (lf 15944059559947)) (node (lf 15771984011) (lf 123158390030432) (lf 15771984011) (lf 15771984011)) (node (lf 131405532684431) (lf 1144008873956327454) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742763) (lf 950363986925699122) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773257) (lf 3539285) (lf 97317584773257) (lf 97317584773257)) (node (lf 16308920467) (lf 86871082516496) (lf 16308920467) (lf 16308920467)) (node (lf 679959) (lf 12886310976) (lf 679959) (lf 679959)) (node (lf 62129722499121) (lf 91268592222216) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972865490711134356) (lf 3473791) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 174830805049374) (lf 1143997876691763224) (lf 174830805049374) (lf 174830805049374)) (node (lf 2056347) (lf 136353669906516) (lf 2056347) (lf 2056347)) (node (lf 8523800679) (lf 1098966279941685268) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 97868346441776) (lf 22541666230281)) (node (lf 1035927981128999074) (lf 864783491928686632) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7969930299079227113608) (lf 123157516910620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986864231) (lf 14966423564) (lf 7986864231) (lf 7986864231))) (node (node (lf 43432789811215) (lf 3211569) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577741) (lf 1080971125838446656) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 1144014371514466334) (lf 62128917192721) (lf 62128917192721)) (node (lf 13429788193594314408036) (lf 1540191) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7748434236364146507923) (lf 3260771) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036398740) (lf 1080958478233501712) (lf 134153036398740) (lf 134153036398740)) (node (lf 2023623) (lf 139650191949950) (lf 2023623) (lf 2023623)) (node (lf 132506789224625) (lf 130851011411976) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164980977407000588) (lf 1135014318145765392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 1116987275789402136) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 1116998272918945856) (lf 778319) (lf 778319)) (node (lf 13872496543863466164312) (lf 11409817642) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1597579) (lf 16980599027) (lf 1071984265401319528) (lf 1597579)) (node (lf 8191210140077751713934) (lf 1080971123154092056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 7379562404179991855128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876645) (lf 8265042170506912530496) (lf 876645) (lf 876645))) (node (node (lf 92919001391241) (lf 3490065) (lf 11945836594) (lf 92919001391241)) (node (lf 57727112224777) (lf 1490979) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832771269) (lf 1117009263874179100) (lf 14832771269) (lf 14832771269)) (node (lf 108807456308923179341512744) (lf 122609506451536) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 26939175854093) (lf 3506497) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751766697) (lf 1144037463741677664) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353681) (lf 109962437656616) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826572574827) (lf 5239505895649074839560) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1677910023) (lf 3457393) (lf 1677910023) (lf 1677910023)) (node (lf 16845873323) (lf 7379562399781945344016) (lf 16845873323) (lf 16845873323)) (node (lf 16711950553) (lf 13825917006) (lf 16711950553) (lf 16711950553)) (node (lf 68727597867093) (lf 130851279847436) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074084997) (lf 139104664527037) (lf 103365099323428) (lf 11074084997)) (node (lf 303139) (lf 131954482479132) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 900806791724777500) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 8855392028460266979400) (lf 1925315) (lf 1925315))) (node (node (lf 5033287691) (lf 3473693) (lf 1062977068025610344) (lf 5033287691)) (node (lf 1044931881915957412) (lf 16644595832) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 9150341752166807830558) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 1004399485067329574) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 88520417992841) (lf 3342667) (lf 88520417992841) (lf 88520417992841)) (node (lf 1466419) (lf 756683904920027152) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 8855301938875533361192) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144046262788374734) (lf 1071944681372106760) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10330428896601853558792) (lf 3219847) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980123837) (lf 9372080975723843518480) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 123158724870216) (lf 1810643) (lf 1810643)) (node (lf 16712114405) (lf 1044938477173276686) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13355786375) (lf 1148555360443678942) (lf 103365233541158) (lf 13355786375)) (node (lf 11611185285) (lf 107214598815774) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035271) (lf 12885426204) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 9372081028500401651824) (lf 15638241477) (lf 15638241477))) (node (node (lf 1206973497100812292) (lf 3211559) (lf 129756331606096) (lf 1206973497100812292)) (node (lf 97318390292621) (lf 138551552819324) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125265038) (lf 113260301500446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846266603) (lf 14161510456) (lf 16846266603) (lf 16846266603))) (node (node (lf 6493974569610265067656) (lf 3391835) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12013838485) (lf 9371657637358869921808) (lf 12013838485) (lf 12013838485)) (node (lf 974871) (lf 15033794656) (lf 974871) (lf 974871)) (node (lf 13577312605488510795824) (lf 96766150443016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 139651063988259) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 8264852997332330070040) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 136354475212896) (lf 8389402717) (lf 8389402717)) (node (lf 16712130791) (lf 9002893894868871446548) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79790579942186610048679940) (lf 3211529) (lf 882808892869345328) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1080971124227833896) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 954868679756480540) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 122608164126734) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593089371192508422) (lf 3162419) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 6936768500368374268044) (lf 1144021520621748288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448465) (lf 9371810767442782191646) (lf 14027448465) (lf 14027448465)) (node (lf 139104396091627) (lf 1062965523690389572) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190509573) (lf 3211625) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974220161174) (lf 12214992912) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 1080973873275338824) (lf 1777753) (lf 1777753)) (node (lf 1085498367919390896) (lf 846754804666581004) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302559) (lf 107212584484888) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 105563317338136) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1827023) (lf 954873084379824200) (lf 1827023) (lf 1827023)) (node (lf 13872496543862660726840) (lf 1044931881311469616) (lf 13872496543862660726840) (lf 13872496543862660726840)))))))
set_option maxRecDepth 524288 in
private def p40203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c0eb527f8bf249fa941c9d112c548ee2fc923aa5031f34406527f8c16258c4e8923b918a273c91d527d8b4e489a92bc5f924ad48f62f3923ca4f707b40808218a483161c2919240a4f343bc93bc3f324eb25ac939c96d123d49c62d186bd1019490e921894ea4df258c936c9d1139d49ae08e81f6a4d317cc3868846a4cf1f84932c1b324c70d241bf526192c643ba92fc3e5036643c291ec3d1247949762c6860aa4b721444e789d124b3245c1f952578bbe484492289c30a9e27144b2860aa4ab17f49195253887211f2928c9c51385493e4b290eea49b25544b689cb106d48be2d3922e92a326d44a8524b8bca492629185810a72491e88b90eea48b17e4409921110a2270c921c9c513a5490629c81c3247f253c4e288aea47b17e440992111386271446389d32477080c2af8850a47320a43ee92378c020f744305235929e271446352338b3e4872918c53912a226d445e81f8a45f088c0d381d6a45b19ec42f522b906e182c887d10f138548a63ee86010d4a1914413872b10bd489e0d581d6a44b1e5441b47b78f561edc322522392da2332910c3cf0405487e88881f89177271445d521d8bda185a90dc96b12da26e290cc3f3242f231490ac9d1122d484e0d587e906fd48464098836a41f07e4906c8c52417274445c5209834e43c28a5c5fd2295481e3ee92058f82480e2cc880884a700e412952018bde10842a251ff8716164c0e351fd818a454246ec08311ba26f443e51fb8d161a242be51f98dd21cea8fbc82923eb1fa443051f38c8218d402e8278a3e326e48f7c96d116947b645b88d0a3d7196c36351e98cbe11a436551e7827603c28f2c313131f263c46951cd8cf247328d9c6812365478e343873aa3c3168c2be44bd8d0e1ba425e827ca3bf1dcc32d868105621b1a8eec6dd0609476e36c82cca3b31a041589182a3af01842be51398ace15a489c51d58cf61cea166c0bd0599474e1f68735022947462f48546a39f1f842d186c31015473611f828304d1472e06582d8a39317c4422441f8816107a8e3c34511a14716078800b021d24b64b0892c896345fc468449d893a12c42ec51c3895a17628e0c67d0c891bde3a386f6a37f10f401251bd816e038a20ec40b0a66107246ac23f017a0b2447689ab11aa09528ddc8d3131e0c5237bc6d10ded46e605a811f01b546de2cb857c901f1d943644807900e15a44074981935626028dac1f303e200928d9c06304f922264df8888a36317cc42251af93a226ba8d6c8ed10da09aa434c869001146ae08f8312a35307c41d951a784820d0a8d2c8dd137a468e47a8312a343199c38d519f842e043a8cec74f0d39466e4d5898aa33345d418d519788161954299841ea32b229c4d5888aa32712ac24c85d891ff229445bc9bd11fd21ee43d88b6a323174c25c518f8c52261c4de89709087210c2e1884aa31b01a42be518b8cf61b228c4c67b0d8d461e49589a9932a26a28c2c98f13110b3e36b8243059d460e0318278a30322244c7c9bf11ed21de43b898ea2ff26f446e42cf816e453c16748e1930e1be2436c86d11c145f637086d711e625ee314887712f545ee209806509ae1a1422246e18dae0b2a36fc6df0dc217628bcc6dd0e7545de18a917591ba26f447a51738c8a00941398645004a1fac8b8c1b5070545be05b82c8a2db237c475c9bf11d54596154824722d60994315862d22c945ae005800d04f218d416c51698dc60b62481c16f068121be4378902a2cf0d1444348e988220134336843091570614439c87311550d164de88e8800f09140038344a2cb09e425ec01305b112de25e85c1096d458e2d2847ca2c32634446c9611119457e445915d935624a28adc247009a19b413251599316455e4d588d4a2ab194c01a825492eb21b44ba8628a2a7032c8a8c6e905b1453e37c914d91d226f44c3514b8bd2165430a426b8486015c1355149912e045e4e888c4822b0454009811697cf0e241c58be6981f0e34607447f80aa11fa8a3c2c5057a198436251458f1e19743e551439eca1fd47bc5141819a176289fc6870dba1d0a89ec7d10ffe44ee1fb89b3136a246a89cc5fd0c22217c2e984d8a26f26dc89ac9a1126d1b3e2fe859d0a361852366c6cf0c561b32899c311180d44c62fe85290b2a15f2897c28d05023d22896c5fd0b3e185a895c5fd09f6122426d51098bfe4422894c0c505be03c2234c46908ba15f2893c6e90e79449642e873e8dd71bac16c51238dce1ce2890c3b7223f20b44158644a23b43d410f81ed004911fe33a826c88f311fc2b384788dcf1b9c37285d8a23716940ec51198b4a076a88bc9650d4727144a746a18d46187435051158bca14dc889c1f712a226d445e51119176443e4e2896492931244270487990f22522886c19303b115662af855910a1442e2ff8439091213e426d51098872137a883c4390bfa140426d51059052218a881c5fd0a1a17ac30951019046212287fc48909651d067a78f5905223d7239fc7410c6a1cfa87ec8c513a222b287dc5a703b543e642883b1919a25b44ec41dd8dda17620e9c1dd0ad6074a1d7c3b10bae0eba87bc6730db21ca287ac1ad03d6087a879c65d0d891c5638187130c891c1638287150c8943c60f7821aa17f1d343a490bea1df17d42c085dd0c15031e2fa84f70b1a183a061c0c3018e1762876c23f04a5) (q (ReplayFast.packedGroup 6 0x2a2c54793511ae2182c4b5896d1346258c4e889cf118a0c340f083d1040608142af80f310aa1c743918d6b0bfe4d4c9cb8577091213829cbca8b151e4d446b8880b0d1e4e5a9a9c4e309e24d4a9cbc7630de217cc42453958092065a7fdc36f1ff60dc293ad2751abd21c6004896110e1484e1f39212a4eb49d46b153938bc20784967c5fb259d4e463e38546a71f07cc8a8c24b22a14e3632d8644a71706740e152218bf648829c4d15b08f14e160f9848d0bb149d679a8d570bf64bdc4b5896d1372258c4e888c51a320e242c581e103fe4e1411c823b24ea35540d585fb10460f0c1a488450f2a1fec910c7cd0abe48841bf52758bf64bdc4b5896d1372258c4e888c50712162c0f085c51aaa4d8c1e792750406157c3ff869b054a35640508f64a70f1d9442153859a320e24806538380ee071a9c0c17903f14c7e300931ea6ff0a9c7a6537d8a4605e429c537b861e401a7fdc04904c93cd679a8ffb198925564b689549143248c4504ffb8bda4dd47fd53799ee63d2c1438f54a6ef27444a0537590460f0c3dd88449ff7355c0f78d191ff60e246b983e526c7208c1e19288a54f0c341858b769ff734646ab8ffb04524d8c199907c9ff717b42fe8d19254e186428f936306663fea953cd1926b64a9a9b9c5ed26e317f411285a10c2d45a69b887609137092c8b441c9913604ca0dfc1c90aa206fa9b8d26d13313cd61e18f34a6df16e42d681f8a6db070c9b5d2c712354b5629492d4a55f14a495752018a5248029b4c69b0b1e01ec9b3c43509d211629b2c92107f14d8e1858b6e933f26844cf53618ad615ec404535d8be6210279acf3526ba3312909c349242549d62fa9274a6bf109c2a1535d90460fa40f783b3049a454c6aa53558c021f7443051538fd2454c95b4f359e6a4d5466252d18b4e1f841a487bb06e20dbc968880aa6b314a43dc85f1255d4d46421935110114b563dc92d4a6ab4d546aa8d63104607bc1da83b3049a4cf41a9935903661f841c1535b861a35829acc0cb00c645ac8c1863900494d5e2c392f8a6ab0f946aa45478a5217c42a3534b834e180c110821903b6075c080934aa6a744246b44741a0b60a9c3a053518e121bfc962534f8e461d829a6c5f3108d4d2e0c4930c9e6b359c6ab8f35198a208c0f783b3069235529a4c96b12da247c1fc4f359e6a0f946624f35998e0f3c68c838903de3cd46af92a117dd3cd61e785f91a323cd411093489e6b069c2fc8d190c06086479a934987122dbc6af830b24eb49d497b4f358bf21f440828d1907122a0c6af82750b164bdc4b5896d123e26e41fb87ff0d360a941468d5901423cd287ed0fd04054d1e0be81f8a43317ec90c53458a52151a4e1c7fb06fb0df44e1515390520f9c0f79153267943e62fc90f8a687164c2f3852302fa1e7c29c9341a61e1fea92dc5f924b54c8e291817d26454cfe0ca818d00494cf630181b303de087a99dc69508b14ce62bc857706fd4cde0bc8370a66b12242ec53338baa12ea97ac5f50bbe204c97a53318bc64c42997d1f10ff547de1ec85fd23ed0df64e289b086f70dec2bd837ca623204c3e885230b0a1e7c98852e5a5ca1fda87cd0f904054cb63f492fca65706ac994c59b03ad4bf630092fca64f170c2e283b2a64b148c991c79f0a714c8634a8760a4bf180c92f531f87ce47da98ec5e70b261e7c94652178406485c1fb531b89a2045290ad21507e94c6608f83f4a62f0f9c931531581424462989c5fd25e54c4629c894f12aa27144b689b113a6272c3fb884f0e8e20ca987c6a313614c3604b808b00494c2e1988406a6131f44922522b8bea162c2ef922aa60f26c43fd495993a225642b053058fc61f9c3225275a4ea0fda981c5fd0a321674309492192462482980c9d7128f26844a352ff82fa1e7c92052fd903a218297dc079038d47263e391c8a5f305f40e152f78b16178430552f590a249bc30552f38a3e18628a9d15307694bc630183e921e1151e0c98546a5df163c34a87fea5db0d241b846078b1213c430352eb8a5a1762974c6810d91030e0618024a5cf142c26f52e58ab61162971c7e110114b862f592df8a26184a960c3bf25814b764868629132a25da96dc55d038148ee03c81c0a41707e4905923aa5af180c96b52d98b1213cc30452d787b643c296ac5f10a8d4b4e2f0925ca527245c48f89d112da23144b5929304054b46330818f04c9474629491d0a59f49740ce896f0406233e49188cea59b17ac28a8614a597175c42252c98bc2163492e81c312ce4b1e4da88b0a58b1f7c3ed8644a587274491d5219a432080a960c82310894afe48b891f13a225b4462896b040616bc3055215a42a273a950c5f90bc24a8295ec60107c6086c2eb8860a5074a0c46252bb89a21cf295cc827104a1912939c52d104a1e4a466c8cd24e60fd295bc60110520fa443352b58212136a959c5290bde151a958c5290a8d4abe2108542a55b13fc24484b4a557196c38d52a981aa07ea953c3351ff54a962948542a54725b44b552a18b1a49dc305529f83f24a7645d88aea53707840ce920f04054a6687e81c2a52f06c4058c43d0af902be057800b01614a562f68844a4531ac4914480f8cf6196c40752938aa2182a948c68f10194a3e3d787bf0c894a360be92318a4648c2945c349075d4a261a483b2a50f1cac3978644a50b) (ReplayFast.packedGroup 6 0x952263c5f7098d14e629185388a6b148c29a460d8bea1832428c5f910a108262fd8208840317ec10042078bf6081a429c5f910a5213e2fc884e90af17e442b44cd8bee1332265c5f7099513162fb84c4899317dc264424f847e093a44fc96d113d23064b688c0927325b449c486b935621aa453c9ab114d22064d58880921726ac485493d937e24f2493c9bf124d234e4df88d292e326fc4c4489d934222722b0c9b50ac124564da89b28f1727143c548a3938a228a0b8c9c502e116ee4e885ba90eb245443a4961922a265a4afc915130924be48a892e912b258444a488392c2220a3ecc9950fb124364ca890c91532654454495b937a256a243c9bd090d21a64de886892bb26f44c84891937a22423ecc9ad0fb11e2e4d2878a8c5325dc314495b92e218a249fc9790c5124f64b986288b7725742dd48a392be16ea2b0c95b0ac1121e49e848690eb24fc2434171914605c2004c875001121ae4358008a7a719d4136c24104d9181e2fa8606840717ec10146098bea1822957c5970bde4aba42ac5f910a91f0e2f887c2a45b180491652cd8bfa4b32979c5a725e54c4e1199312a43b180490e5197806e465a8d9c2492365476e12191daa397092c8e551838492460a8fec24b23f94f4634391268dd7092c37551058c0244124a4c5ff129110c620884308f2714b43c941778a5e05da132c24704c909ee124827a84fb092413e46198bfa186230bc5fd0c2d18562fe86148c2717f43094279849209e213bc24904ed09d612482748a9714a42a545458a5215122a4c5290a91136e2ff84da8c3717f430d44458826111216cc24b05b113762ff84dc89b317fc26c44df8bfe137a270c5ff09c1219e300886690bf180442f48638c02218a9e7c1ab21f508663018218a1e3180c878421b8c06086a10ec60304392186300886090cb1804432519b8b3a466a99ec3e526794f3640e9354a65b0f8499652738fc649ca8ecc24923b1459616d9164a207167488150f58c0643d29e5c1a503a9087e301821ea79310ec2be53c7840216dc26353c5891212e29e1c5a30d7a20129e0c159015d4d7e32e87cb0c6e1b1a3e1c5290f864d7a916c7e724594efe40e8f348a871a6c2a1484b8e121f1442553bd8f2a202a9ddc1d703b6062c986527b8c0649ea9dac3e503660dfa970c4170de212da8cdc5fd0bd6143430a4d6d8df224a68cd8928926b35b449a52d392aa272a92ec5fd25c125ae33086c8929f06ac0ec49378fba202440687af245122c62fa925d12d6259c4b689b5137222c49cf48b58bea4b4a3fec07d0d361ff22a1c52900fa164c1c693b50abe156c0e388b3116a26844b689371372115c40084170f2a150a3fec59302fa4c8c3fe894f0abe271445781c48ffb164c3cf9323261e1ff2991c5930bce4c8a9cfc593071a01f434d939ea773069c978460b8bea182a9dbc37d106d4ed62948593071a1a6c9da87ff0aba26dc4dc89a112da24dc45a8457037e105c0bc8544a76b164c1c6807d0d3647c60e391f10ffd4ece24493b18bd613ec25953af8cd21f2a9d6c22524bd48262fe822524114eae4d887f6a753064c99553a78bf6067410153a589ca35f29d1c4f10ec146be0bc92b0928346bc4a053a1922e0fd2410c821103e19129cec9b512694e1e9c38806a6a31c249ce49238f764d42461c92311854e7e96881c6a73b1bfc322539b8bda4c0a9c8c36903ad273e4e885f9139e21429b6c5fd243924064d58900a437486c3ff535b8fc24d663dd8808a4ff49fc2a8854f21f14bce3f0880ca56b1eec40352758bfa08a497952338c0610e428292b4a3eb166c9c84f358c060fac8fa454781d6009229bc5230a6d146e79a81ff0a8e17f42f692750a3648cc2cf82350a2a184a918d36d07f1146e97c8d191aae49d49ac8f350a8e17b40ff935b0a36167436692311b02364c34c833520f548c697c85471e6a07fc2f68d5724ea4d6c28d859d066a48c228dc5fd1a32185c309823502ba056428d86cd24622fdc6c08d9300fa1a647ae52318d9a34649ac9230a6b74d6c68c535987120e1c5fb52f990460f0c93452758a8e49d496fc5ed26e94b5603d8f5ea42f17ec90b52d18abe1ffa953c8bb123149d66b185470b4217f42f68617045e49d42a385ed0b4217f496f5275867a34646ab92a7071241f2918d0fd1afe1a6c83d50fd8d2e425a6c8c699212d35f621a84589adb26d44ce48c5861e425a2a3cf351a3249d46ab85471ada2fd41c3819d1b2223144e888ad21fa15fc2c885871afa4d646c54d9183c217ec1018d6f07a24c7c6c850fda5f2070c6c581790b324b526b6c54724ea35b42c0858d17e617c49ba4d6d9a323cd493a8d570a8e17ec6b6931f21fa2fec1e187bb06920e1c0ce837102f24b2287ec7e10bc207842fd882307a2182c9c98963140e27441e187bb069223141b78371040601240cc8265070218ac3338279109200542f881969adb3cd46ab85471ada078493a8d190f76208c6bb9355079e2a3c2d185fb1ad22fc403e8387033a43f40e34d6d87a24e4c5f84a93a63e35522a3d2750a8e2a4c1e192d11add2a2e2f292308a8f49d42d387bb25c649d454585810f76169c2a38d6ca733169c4044a8ba4ea3cd46ab8d1915161eec1e1834925a24e5e123836ea6a7203433f857c9517169c3dd882307862a2c6bb8a8f8fba2022545c5e10bf6))) (q (ReplayFast.packedGroup 6 0x2fdc3cf90ef12c625944b383bb24da494448a94fb17f60f744148bf106924e3aaa0d21f1abd54fe1a48829271f53fc3f483af271e219a8d0c6e3234154f60ff82371aae35543f083d9077654541a48401101a0dec1bf832b2a771a040da8278a43f05f42f281e1243e22d2a9cc7e12a2a0d24405837b06e20dbc0248661055a0992a35d46b09954e0e1c69382aa6f031416c553589fa1372a99c4150bb154c633587caaa5f0cb4200552d879e1002a95d2a321dd54a60cc837eaa4f105c25a552592de228409955238bba1822a90c73309b1547e3ca92c0aa3b1f8454783e1101a218443287bf2a3719ec95c551990c22194547880d104e2094a8bc67b0cba1912376c6ed01a20b62a8ac56b0ad20f64931551383de4d8a9cac34926c60dc41b78173272954463e887faaa1f18b416c550d8d5e1aec322550b8cc6542636e8644aa0f10041bd836f2a0b45941d75503927e24b420d54f18fd21cdca7855018d76108c23a54ff869253f641483b2a9f7204c3e888330fee1d1c42754f9a2be106aa7bc38d0d2e2002a4fc0f7293e1322a7ac6c3101953ce07b8200a93b01b40de949d278d53c61f092b910c153be132800b04f153b614b907c9b17089c6634bf3a9da2fcc2c68d8aa9db161c2c08bf4a9d724bc46d54e98e6e1cd432254e783c2080aa72c4450af94c3e98787f6a947528c10054e387864bb2a70c48d0975537ea6794dda222182aa6dd2a30c15536606080f0a9af06ac0ed54d58872136288ad27b22294fd645d925127e9534e2f792b30a8a1e5420b93dca9a324549ce93dca99f07840fc54cd8fb61e4aa65c57b03ad53262ea84b8a98f19a421854c58b4e530e35f880ca983041c01254bf8d7e201aa02d4050a7152f62188665097152ee031827ca97351f442454b790460f0c42450ff89fa43fa470c95b11c152d636a85baa5cb01ec34d92e4a967027c0e954b18fba217aa57c09f03b552b62b3857903b121d643a8008a9571ae4322541ba73a2454a0d54a98b4e07628a2c36d228a0ddaa53c94712d152960d381daa947157426354a18e46132c264855d293f16dc100549d882e14daa4dc3cf10c15266936937710261c8c427855b0995525e02e82bea92b105c3ca92a4a92722ec0fb549187d6086aa47c67b0e794d069a085388a9701e42a5548d8e3a213aa45d2d3106552262629301109d521e0ce80f703825216963942aa90715ec10d5481886a03dca3f942aa47f48fc29c547fa73a116296dc45b08b214cc96d547d8ba612eaa3dc2710fd61a32a3cc041015151de3f483eb10cd51d602c80a8a8c7204c3e89462a8e7067407b911ca8e30fa4a37c82910c151b63ca8808a8d7251c46540b180c202c2a34c8210bb14df63ca937ca8cf204c42754658abe1feaa31c723109d51862bb880ca8bf010401d84b6a8bb12cca2dc0470861516602180f0a8af122c32254558fca514e1a68792a8a316d4427544f8b7221428b5c59522d55136247872d09b1512e3968644a89307bca23c349267a0ecc1d7882d2395511636886470d3e510e37c944192e225faa1fc813287b1f44427543b875a1762a1cc1ef043d50de01e80a8a86b00ec25a54338cba43cca18c6370f954fbe0d793eea85f4ddc265542d81964542a15c8c9128a44722a5c69508b6116420b855d0ab607043fb81790a9550a6378875ea84f1f4442851af8f2a46baa12c43909b5508e4108844a843123425a541f8fa24bd2a0ec435098d506e3cf869525c95066331871aa82f122c2ec54158b3e186a897c1b5225d5026a04894ca827167c30951138bce05f48899322a82306740f08200a81f17743cf90ef222e14d2a06c5e10c160784a05c9632813045c10054078a6e501635189650c15500e29b86a312ca1822a00c4c50eb621e643c89a2a7e74fcc43353ff886a4cea9fec1ad00494fee3e893f9902621429fbc1ef04314fd69b78836a7e71c7426553c78b461b0c9e3847aa7e3271c41b53ef869605da983c48909b149062c3879f0bc614e492086a30abe4c1a4c7d0ed131e0c729f6c5b7098d4fae30491170a714fa60d68176a7cf1a1c13e53e58dce1cf29f1c81d10c54f86438893ea5a34b1c48a859325a24d5a9efc59302fa4c8c91fd23f038145c61379170a7bb4f743fb454b8f2a152a452c86911494f762ad8452a7b7045c4b1860ea7b3207442f53d78d1e0b1a9eac34906f54f1e2bb880aa5b34b6406f53bb8912136a97bc4950bb14b9e3618478a5b321ac44552c991b2223407252bf8fc2202a94dc05900be136a94bc17925654a4e3ca8832a51b00f40208544a49306d48bec05f0af945be21692a4a2d717a430951558de220ca897c1af004944762fb93c6a22b166c9dd4c0f848645f249bc5a7126d27462fa92c8938b17d495f49bf8bf64a6a4dec5e5251926d62fa92929367180c88e49ad8a4644524d5c5dd249126962ff92e6934317d496c42538cb2094a4cbc5e7242126562fa92f69323180c94b46f78c8e1bda166c241059912f612584bc93130e246074985851644ba481c245120511fe149847e92f3090c8b746e184861b824bbc24b22d525ce11f915492db166c88642058bf60812133c24104cd183e2fa860e868709141a14347848a0d1a1a0c245068109a612082688593090c16442cb84860b2a168c24305a1106e205841a84a308fc1284255847e) (q (ReplayFast.packedGroup 6 0x131aa49d493118d559e2c981c2aacb16542f48616aac716d42625561a4da213aaafc1ef046d55762e185c50769556e8fd827caab343d4aac821f1366175422084daaab315e40d884db0923124401252018b2e4802aabc043008e1512aaac69521cd554e32d82c0aaa302640468024aa9f03040895237905248daaa6c95f11b5552e11383db080908760f7821caa93110408384daaa8f12c413654058bba5012aa2d4eb08354fa60f593e8aa870f6c10e55418be61c644234a8981b22a22a9ec69f010654e64418982aa3f07ac2ec551d8e1e211aa87c72310a94ff60d893fca93b17aca4e54838b0a163c61452bda906185c2b4856b2579520e2e285c307c6520c1f1886096fb1bc45be44559262115266ac5eb19a9541e0f093a6a99f24543ff549d8a2a1862a43c59d0a32186aa24c06d08ed0826a358208a65b10d49965409a2ae222a9cdc70f060d11be2c5846ea72b1c3c1805299833a4a649d3532d80f2521a988c5ad0c1530be937860888df16142c98c2e88bf11bc22f857ca5a719fc33e857c8487090c12952c1a5a64842375c31f0dd549963e88e0ea49f0ecc37583aea49b003416c5113817a0b226cbc5070c313656175889a9b130314a874d71863e0c1a6b5c2d50c893356289861899a7113c80b4cc991d623da5f9c4f70c192dee2f094ce96f317845bc89948e3f1c7c6ae4b558ace184a529c7c51085294643b86f88e3f1c7c5f749118e1a43fa457c3d907760d24993484b917607ea38fcd570e3e08ac1198c530bca05cc0be858717e622bc2f6939b1ad64cb4668891119ae334c5aa8a5114a633243e880790e1a2dec29c894d12ae49b443d81bf071a34641e4884b065a54bc4238821079e2044354885716fb1c743bd4b7b8f2a0f2442148b3a58e4d5a457cd570bca22bc66888b319aa334c99188130f3e4932459c58716f6358c3cf8d64915f35c45be8d631b061e544598cd714a2294c45748b39b0222ca5becd7116fa07846cb92649ae3444c6b18cd18b3e49725f9c22b04662ddc6688d810f2a2fcc6ca85ed25812fce6c087951b12364c6c18d708e3f1c7c6ab8d7517e548fe1c68077037d35d64118d74a45322ec92751178be61c342594d99877e2fd26c5c3db0801361e0be89d09aeb0efc9344bf382e6358238fcc5302e6355c38f8bee95371e7c3fd471f97e62a6c38f4d698b461af423a4a9b9ad235d454d4d6997e635a46bac3d9271e0eec11b8331080135a66af817d0bca43bc90f896512ce362c351939d258e14e43ca88070d1e1afc35e8d1916e235a4279807725b51c7e0be85e51b1e1c7c87789650d4614e43ca83bb1ae20f64a9c4d6fa452201a665c68104f92dee0f089bc8e3f1c7c6c94b7992ca22eca674a9d8a2e058a38fcd8f0e3e365254dcd631ade35d438fd0ef222e4c8a0b9cd5d1aae1c7c62981731b0e17b441183bf07b20d244239363075e033c44d49118bda2dbca8f8d8082e705cc5f748af8b3e54720b9cd5718a61c7c6c3822b046605f42c388af0bf205cc66a8b552662334c2cf87e112222034499868f0bd6440c3098cc909c613ec03c8d7d199505ce2fc817d1b0e179411985fd16f24c4454d8a9d16f636043ca834907760f64a8a837b075e0dbc1b8804922ca065c00a852f02e606bc8fd83b3223e09743308d19014e1a5c18780771eb92de66c382330e8a2de46c0879507b20d241dd95069b07167c9714d81833a07842c3817d0bca48fc29c894d12ae045c461926b04012de65bc859f0fc220341ec834907760dec20082b1066d22be6ab88af16fb47dc66b48b396fa2de2457cd57033a07842c3817d0bca36049328d891b321fa41f088650e3a440c6c184f500f21a540e088ad115e22cc08b88bb133e08040fb811f0ec1499698e8b7a9b03161c0be8d811aad361e6c38bef1ad708ac663823316e2208c0ce858702fa17b42f28d6b1ad201e4932923e9ad716746b552658f2a0f244224d879b0e2fc25bed23916f9361e11582331b0e444e5b88cc71b2f35946c4c19d03c2444c99193df023a50226c3c22b046635cc663859f0b0e05f45b88d6b8bd6440c3098d6909c613ec03c92651ad536066c48b7919a6365c41483dd10c215a42f591030c26360427184fb00f249946c34d898b3e48e45be8cd70bd6440c3098d8509c613ec03c8d8924cb10d4a43471f9aba1c7c5f74a8981ae2a228a9c04501e11c7e629871f1aaa2fcc6af817d0bca43bc4b286a30a721e546ab83d9077e4e525fbc0cb00492fd61ec8400940f0cac200471f97e6314c5fa871f140e3572004c97b00de0022503cd5724ca281c9c78cce940f355c877896312ca259c9368915140e4e3c66a4a07a4a21794a248a0717b22fdc3cf94fb17f60eec8a954498d464c8c669938f87be0eeca2452659ade35d45f890ef12ca1a8c9918d7295130024497841a8e3f35745f78bf318a61c7c5448d5e97f313442904a899aae22d44888964927b1f841ef9264922317940be86a30a721e541ec83bb2a711c7e5fa8bf318a6357c6ab8d8b1aea355c91c85e502fa22d44b288bb03f217940be88b512ca1a8c29c879b0a6e1954205896324da16e45448b711aee2fe42af92f5109e1c8438f893d12220f4a5fcc5e502fa22d44b286a30a721e544b392c713a2070403b80791a3252746b44bf597e6314ca9e8d5d1aae1794aa08bf517f2) (ReplayFast.packedGroup 6 0x1fcb0b4ecd80fe3a9476685fd0c060fbc11d9617828a3a12776c14502293ad634082769d5b1e241a34ea787da0eca2e3c01305b101fe75296571d4e346477c807f07de03ccb2b85cb0b8e15cc30085fd0aea180c2b283ed07320e6c11c8ead0702034c0ec824904de063c0c48a8700493a9e77c827f07de595c753961707de586c75a8eecac3717f42ba86030aca0d94b0d4ea787de17f43018f0d04723a9cb32d6570aea15941b2966303b13c367868ed49d5b17f43018ead0475598e3309662abdb17f42ba86030aca57b2b31c2b92cc300fc132427b856609eab12c34907d9586e11c961b03b1585e0ab833280ff39dc03f95ef9dfa3b36b0b8ed49d5b027c11c4ea99d5a236203fc3ef2c56046c0ab8ef91d523bb401883ef1cea0a6c0298ecd00fe21fc46995d69d9b17f430196249d5b220c03f4ea99d7a0fbc2fe85750c061594af74e6b91062362733c89101fd39967358e651d520a6c7334e6585420a547324e6b9d9a3ab414b8e6aacbf11cc0554f0d9dda0a8c786565d827e58aab2dc23b02960762167c651059d09ee340805d04f5596636b82d0acaf0f0477c56558ae615d41c18381074257a2b29d2891d4947c60ce91f0aca31c8c6e7564f8d0e09dab26c18927dd592e3918c62ac93018c13a564799b636bc07b8b80ac8b1b4437c564387a2366ab20c4c121ed4a262fe860304713b062e585c925113afe01e80aa9d6b39d414d8ebc9d4f3ad47538ec11d9a0a0c14d8ebe9d4f3ad413f8ea91d5a0a241508ea72c763992760c27f05020a5414b8ec12c7639aa75fc27f1d6a3afcb1d8e66ac7f017413c563d80ba09d2664ccc9063158ee02e96398d0209e2af0c0cb2bc158de47c9635a2ae575aaf0c5ff0c063b9415e813f2bc158ce08d8236ac634f44160562fa812036ab16c78911a222dc1a1562b8bfa180c11d562984f200643225627902649fa139c273070158960dc8238ac470154afe5621855e587e02e961d8d0e09e2b0dc5fd0c06055c11d5619817a0b42b0bc3f11dd9585602a826cac27114434f561182360452b07c5ff0c021cfab06c6d905a1582e3a796098ce61a7ab03c12f062d581602b95fcabd3180430195e907d9580e02b826cac031b5c46895ff868a0b2aafec67904d957ee2ff86010eca1cfaafcc6d92b8557de36c95deabeb1c1c32255f380ae4f4aaf3c6e92bcd57c60f085e103ed57be1b295ed83b208e2af4c5cb0b9257a2af5c80d10121a94947559d8f825672a91c5812a4557a61a483b6abcf1a1c3a155e5910223e2af1c95f11cd578602c8110abbf02f4ae1d5c3062557762ff86012bb71d1439f55d98d0e460aaebc031049d471e8e382d09dcb17fc30180cb00c6046275aceb51dca3b3414c8eacabab168430b4ed18b4e203275aceb51da20a747544eb5852a0a8c75a55d38b46169c056454186de15041b655d18066106c8af80dcab9f00ac87655cd80d2018c26d55cb8dc60b848e555c98ca6571c8acd1590df1571605b95c4a5771b7434387672575571e01890ecab8b1b6418b95c399920b42ae0c5f30bb156f602b95bcab7f460406f55bd8cea45d618b917504d956ee30e86230df156e604195b7925e2212adac0b705a156ce2d0822f25994f6e07b84ed27b60812ad8c43509ca131a1bcc57b10be2184343837904f91eb632e867b0dd243cc3d686448397016c0e595a6ab5f16642f887b9254956b6398843f09b156ae2f7848909fa1c2c21684b2a8d317cca3455a988da197c0208430ab3b169cabcc193256555a62c484e50c11529e2c49568a34f1624307502380c607a280fc3c129fd400e2c7869529a1153627587230a9a213c2a7855b0c12529c262454d93ae27644a392a3098a15343044feb8b36025c0c881d49e931ae44054a998f12469a54bd02320061d5480f4a958296056425a4173877e05cc40e934c82e717cc0b94a9195224104818828f1e912a46548828305363d4a548cf61050a41820b9c719077e55e47f586f10022007c0b9840301e205442004173903a0efc93495791fd6105420884b509c605ca513c4fb0e791d7e4cf896882e755e47f592fd103a0efc431871d0ad24f341f78a971532100c20091c9061205cc5488a272b0616142f28a950c121d7c4b4557984960efc12683ae9fe7111c3624f4f8cca19a44214f459e8a0a6414682a51e853d167a2829f050e3d3a7a2d5791e893fae1df881d2b3a17cc38988469e7b3cf47f982851fd5569e01e80acab4b136c39e55a382ba404aacec3bf25fa2074431959d260956861f78325045a1c7aacfc28704a1567636e86e92aba211aacdc13b02aa136aaccc00b002a065aacbc76523d5565610680c9021d564e12e87c506dd564600b80192609563e3338264ab1b0c7c20053eb8b024faa202c3250809562e450896eab13088c10d5587864a1002ac2c4fb0c25560e118936cab0322ec0fa557fa22207eaabec09b2af702440125579852640aaa5dc58b0d2e486c30541fd8d0e52ea0fac1f50b5e07f2abbc67d0fd955d62d58608aae7218c43287e7257155c6086956f82160092ab6c1231f5155ae024804d0a89229631c863f0e791036316873c83d309f43f3868710cd079e1e7871d2209061e01493a7040e16cc0f081e903ce014c2b08187081a22923afc99f0ebd55a62ef86088b63232c4a388c90bf603dc21a85610b62)))) (q (q (ReplayFast.packedGroup 6 0x1b043be56ff8cb61b12b7ec3d11c29237623f805511b95bee6ee830d1a494e6e12b939aadf30ddc3319686ad571e7c41b562587a2378a456c3b72c4a0ed20e1c7e710cd061e1c5819d0b2617ec3e883d110262144b5589d513b226bc45692230ff647fc0e1879f030d5aae08b926d2d555bde40e951cadeb18c431c86c68fdb18e432187ed2d455bce31886390d895bc696986c4addf0af48d982c6addb18e413c56698c72104c31f84152cd14d062c29340add70304b74c059021d2fae5f5807b16695b9e18f8406adcb1fec4d7811724da513c9d351f180ee47c2b71c4730d995b861398704adbf05e4b6ec25706ed5b6e060810ea65f1fac3f28704812b525c04a82c6838b164c99781c4adb309d413b806723f55b5e13c806706fd07162c9819d03895b56123824b05fd5b4e34a90daa1e70b1c15e868121e55ade1ee96b70c2d5b461d08300a5131a5c6a349c9a5122722b67c2571ae14c962c29324aadb3d04ab69006ad9b15a42b5837ead97016405356b3857e5acc16356c98fd22192b60c2d32d81530608194c0ad8f0b4c1da5171a2e20092b62c44109c15b0e40e8846ad8309bc01256bf87ba4412a4bd497058d5af61938400ad77546412b9497a92e02a2b5cc3dd08015ade2b4946ead6b0174055550587b20d24200837b2a0a0db2b59c05d04f95ac6123836ca4a7002c006810e8a0316742809252a27b0f4490b8551227949661e892592d5b045c93696acad5f0f4490c85b924b549661c59258a42f1f441e883f7242e245c2dc89cead5b0f44b55d4270b724e9ab54c11724da08142dc9426ad4f164c1c587fea3e3164c8f856a584ae0af2b51c4130a5615f29e5c59b03164f2ab50c34f02ef06940bb569f8ac615c40eb54cb8ad2532ab4ec1a900d559fe1268249070159960d5967f03b53d160508f452cc95a0602c803b015528de51b8a39004928b65178a2d004902264378628810f021c00080888ff31fe42a78800a95f06aca5752458fa20f4492254258a0a5092b14c5670c2944de400913708a556f61249628ab3f0a34ade53838b264e0aa7bc59329ed53fe1e3958ca7d717749f5540f852e573a80fc64d2b3d1e2e1f3901e8a4f1604a07452587ce53fa0b8c52702e1121e292878a881f103c243523d83c248f2acbc6012d01562633d9596ab0b17acac25513834e56221bcc06706f1520e2c99482951f167c547549183665242129c3e52a2508fe11f8252a66317e499854038b021774a01568f834e5a3a789c5951e25560e2d09582a57b08ac95e569b8bda504a3e1c5970f855a6641191c987864722342c35124e5133e898916b099e45ec34285190e794bfe2f392fead2f1c8cab18852ad2b204c1e8927ead272334102449189be13742208490ad23181c27889692513267c3b1425d8692097412d9288ad1f088c96b568d8fce1f8c95c928710c546de29491b6ad17139421a84c4a62f1fa498b5689835602944b6568786ee0db43c787caad0b07bc30188232b815a0e11081a703b649ec98656818a56104c2d387dd0af959fe2b483809e8b18e431886cb1e8a1b1ab3ec09f0d9159ee28b84b4a763104420a93b0acf316542f492a4acd7105431f84130c721424b355677882210542f5851509654de619283c7080d3dce7b9937905260a7c81956758b3e59ce2f58616ace31f74768566f8a2258aab36c41121b3166c0c98544a1af435c845874b21b159ae39d84d8acd31cec2705667856a0992af7c10f09c141b62eb8846a09f2adc3918aca9ee73dcc8368285209d3d1628e962a930b3d14af7898520620a5c7a956658822104c2d2847aacbb157c101565b8a2e445ab2ac3a70bb1594e300852b082657863f495e0ac5b13f488bc411082a445ab15c411082602842d28476ac37142cb0bc41508265482af7cf451eba40ec142905a9ad310442098d68aaff1774abf9522a6b7169c9ad55ed856e39daaf4c5a70a56104c3f095e1835615f2ac7c1a72509559e0d98382aa33095c18f82c6a9df069c2be54ab8f76169c547548b8716559a944c37b04de09c48da9283a23e0eca8f6c3c104ae0dba49ac4e71afa24d43b151758bc6522c29c4f1d8d1e1dea789c5e90a893c3635694aa937b161c4de4f018cf61b94322483b8b3e1f74a8c4835906a16b441d4ecb9d96356a766c60d25060812765c0f716dd3af631f82d89a77350469d879f1a853a96005800d023139fe5618ac70c8939d634082a90cc253ba6cac35f076501fe03f8ef891ab093412583b68acb03146ca407f80fe0fbc2fe86030aca3b3475245659e020fbc2b296652ca5159603f83ef0bfa180caf7839b1d4a3af4765823b2512052c09c85651cea3a141b4802b1cfe2352780c07f07de595c2fe86031d4a3c3411d9289029615941b282c71a313bf602b917488ff090423f4eefa3da0d1a772c05d014d3b76022958e9d9b054411d4e7f8cb2195c3298f01095e3c4a73bc6611ccb011413245658bfa15d430185652cb6075a1ccc14b047501fe75285ff0c060e64776807f1d090e6673f8ecd00fe3a142ff8603073204fc08a439987de17f42ba86030aca3bf41cc823903b20d941b48e651cea3af473b8edd1e3a009cb16824e9cff3b3403f83ef2c2e39fcb2e95ed1dde172c2e486010c0657841af83b71dca59541f655e1acba595c7328d192bc257a2b0bc3ef2c56) (q (ReplayFast.packedGroup 6 0xdb2be8c4f70c1d5f3e8ab95c69c3b2e7c2768e1caf935f245cf84f71c415f3625d84b709121482be5c4f309ca2e82be4c4f309e22e92be3c5df2421121e24393e0ad630934b5857c58126446abe1c4ff2f83122426e48498e322122bdfc19d2915443e8878838af7b177429a57bb891213f425c57b980da0762a9ac4892a6956ae29485ff091213f4ad695aaa66b17fc99a442f885e151287fc5ff091213f4ad690ff0e161c0497554a181ee5282bdbd10b0d895ebe2bb806aa93f5ebca4f493f924e25fa439c873127d527e276949eaf6b03dcbd857b3871a52eaa14c71d28515ec6a4f97af8aba132a4bac975122525ee3cb897aaf5b1e7c3fb57ab891213e4a6a57a980f204caabac8cb022e251c4b19575098d5c462ff95ad25d556aead59710a5d7191488f92eaaf4f1fa41f08864a94703dca5157a5891213f4a9057a3887e2692a6fc5e129bd5e8634a9690a9bb1784a6e95f0a61f4c3c29c40c38ae206a4061579f887e15f2bced2d30d8d5e6e40e9268af3305f429c579782fa2deabcac71901da0f34bb05793879a5b72b46d68d10c15e06963938aaedf496cbc083f2ae0b5df4bb756ad8fa25ab4b82578d89e25e32bc8c9b507e95e3e278860eaf1b258c8d3578b92c2239a9d1c69527455e261e883f2a99f533c1f954dba9b6247aa67d219299e246a38ad4550e2a2122bc3cf411fda0a147fa56a183125a82946c5a503224a32bc2d38125615e0e126824907095e0648c88bb26dd5dfe3af8760aefb0f0c80954538f8e47423d8c7b128a55dee1459622aef30fc47fe5777a9d2219abbac24d04960ebabb9c70d296d5dc60bc80d52be1241e39f9026871f241c1c7576fae56404cbb6c3c11aad5dae0c99200aed3259445d8b7aaecf1c441948306aecb05e40e953cba7960092bb1c85f0d0a4a1a4a5c94b119e0802bb0c25706420c1abafc56b0ad2498abaec5ef0bb15d6e27f93baaeb31a5434d8d3eaeaf18d438d5755922a1fdaba9d3050af9490e9fd92432e7d5d4621784b4a3af01948eb574f8f6a5152967c5df259d5d3612b832105792a6e2c28a9a9393272441a57378a2e05a2953c3f5254e07eab95c18320260f046b2570b8f2a47b2b50c1f12d415b960c1900d071234aaa65c3c11a3152f6a5e84b4a6335b945c75195813e0c840ed82c7057a06a466551398136373e0c781d297a34c7c6f749a78a2a452a4adc95b134d2cd60c18de08683373c07b8b8e830f44e4102418387de07fc59a8183109a0f4480a8341030e0fb21a0d70f13b624844ec922313a622ec1e881e1247a179c0fd97372632080c9d382050f3e00bc05a81a1048b06148ca80de830f5c3c4ec92a32e82274c351818703724ea412292271fb215fc1a48c9b2012178c3cf83410a6909160bc973f1935061eb8789d925465d041a49009048a061c5e84bf18a2e12da4bcd70b07e5060e59a81831b46060c59a8de324262fc20c1cbf1030625e4992d013078235da4bcc58b2e6a25bc49089651176258c08b8c5d16f205e44bc83892996346ca598b7f26ca4c624bccc5d0b165cd45bc817912de24841f983cf299651ba455c90302de22aa0c1c58b2e6a259445d85df17e24ea40d59213069240240c181e116f207ec80981791206532c437837f11de0e6c4bc8ff68307162cb9a89650d46177c0dc8183264a328a0c1c90302de24144398183030200dc2934bfb8daa1be21a0c03706812fc65fd9013078255ac5f84bfba63e404c1e0956b17f54d3e49083f491ff17ac2898614868305bc1a088ff03012cd6b998b34a5ff0f04809524585a60eda616c3470c420952455c8ab12092cd697f8b3507165caa59ad2ff2e1e276c49089d92446275c4cf89d311760f449229565185a144c9a78b35179e4c660f085e703f64c64102534f979e07842f381fb040a0fd406a80f306120592616d565233630a42f58c31293a186434a8b3509c613ec188934f185949162f1879f24895d2e1a4836d0672095c19d5749822e4882ba3c3c1214d4bfeba39565181a31bc1c5819d25fe376aab5c38b2019555e031810ea51b10a494695572ad6013a466c8cd04055d1e806838b2e85365e6cb87330a0e17042e184d92e8b15dc42f5743a63e2ff23c5c78b05b20ee2ba0c58b2e695cde0f09736ae7f178c992573d89261762b14c5eb09f658a4983573b89f61852b9cc42d2cf15cde2f381f8ae6b177c3055365879e51ba43cc76110f2132a4ddd36513755cce2f595d4a8cb1544a32570bae164862a67c55f299d5cc61888b7ea26744cc595570b92361544b8544538d2a163c48a84530ab64bbab97c3090ef55cb618683f8ae571f441e8881324b55ca61c494baa5131a54944513b87a244eab93c257060d37266ee87331b915c967c98f5f023a3eda89dc7d1242e154489d53c98fd64f22b91c7e907ce21929eec58f27b95c86052911aae3f1f143d98644ae3b141c8b5571b81aa0bfab8cc86d11154f7629a89530d4644d44d893dcae2f1a5c3fc513ba2761feab8ac3d118195c4e18883f8ae23447c2ec570f87a24feab86c34923d95c2e48a9464a3a316548e851bf882646fab84c2d522415c1e44b8130ae0b26bc97754958fa25aba400c88910fd114e48a939d1002525422956e58622379a8a4c38b0b261f441e896e4a27345240984d978e66141c6cb91390c255c0e2849548ae03) (ReplayFast.packedGroup 6 0x4ee2c54c5f30e3252dac53c2250f5162962d394f4a99b1914363911f0f5e0d44a664eed84263bb2c51c02b2c2a12c487658a18ca6571aaa1c22b2a856126391984928c55cee3f0837eaabf17acb9d528387b2498c0d593d50fc20d24a8a83bb25c6100c40687bf2abe1a0494154db846e100a491c5a71245507e2c5941e92b7536c1fa47a792b61e9ac4fc795132d62761a4970ab137505c322589989f65f02931c7e124c5513e0348278938b60b44b149b5922e27144da926d0a9e513ac4bc7d10716496a1e2c823078a211a9d0c3d126224e82c4ac5710ac60762bbcc70b0c89540e07480ef004946b62059502a017403cbbc900a9ddf0c5447c886d2c0930a68d682cc97d71f7443246278c3e189c7778254975f1a048c1441d8caa10725b3cbeb16ce01f403b8bae97d72fac61458938cbe10c2b0cc6d72c31461e226841a8f53168430d441d8a6610748c387a8b1231ddc22f86cc985b23b48ab89011859623e0d585a5279125864b08728b11b1c4425b588b8ee647aac44c46d30e9621e33c82811df96216009800d0155620e1739662b103004c00680a6b0ff1d2cb22587d8e925912c3dc0bd23b603fc44a88f0b0f30a0c87648e791ce23ccc3bc26d000a0b424dfc3d1137d61d632f86cab0e716743095871845e575297dc59125f546fe2d291bf004a024c23b586f87c605cac36c0592a9d61ae0f58218b0d30d249ea837f0d12460ab83c0f712965c1ac33c2312ba950860d48221020a0862946c0a10b4a17bc21092010a224a3423b818b237e039ca1058658ee61b32c31c16f030161867b6844f2169006e00a801b0225617e0fe8687022a229439f873d1e6a18b495c585d8e9e1d54875540b83c2502c3065769aed21832c2dc24704920af2c2cc5e12be2615e45d89650c195a76b6c969cb0ab162ca064ecd83c23b32c29c22d0142074a367c2290d9d562eac58130b0a348948e8462590524cd4244856f097213444324347a2fe22dcb0a8625068d613eadb841ab09b0b248b68268b097612c84b874d2121612e3a8874f21b5612698084cab08f014c013811d01056116323867508a21d4c34f58438c96606c23f5841924e237ac1fc059015260f6006811288b315442ae8458b07707bc41492b7285a0ed2c1cc22925994a561e192949b2b0d946ca502383d2408c0d8821e837716442ae81bb08b14d162cd9344b00f4af41158d67300e33546b05807aaca3574c0393311aca60de9b6856b25ad601ec038d5c838b60dc6b198391aae08cc1188b6f17de1c7c5438a8306920f641dd837b075e1004a82983522ca05e468c836f00ee0e343ca81c4b06f355c2cf8d830bd660dc30b58398fa2358c2cf96731aae1f446b18d83306f08c43e0871eb06b0f64c198349075e0dec1b6836f04e209bc99f87c90f6a0b5c322583387b2097274fc28904d13a7674e8e9f0bb1273e40983d103c223341fa855f139d60c69098234b05f162c307582da6ee49b4264582b8bc65ed2c14c79f2291609e1ef8402b04b4544c11c01304f1608614c95c6b03f02d406f57a980ba0aac0565037a06e4104146902ca94747eca725295903a4a52a28d377022e528a42bc225034e4fda280c0a50a0116be1f3883a8b5713ccbd4455387de5c12261c5530986228a264c4cb0992156ca2844cd89da252c4b185af0b55081e10382050aba157c2db85b9099a4c0442b581d9052217ac0dc8df124e106ac0cc0270c8e605e227841a9c3f046cbe48e1f09ea38aab41c1e11199147e28f9414a6974d2c0f59682a98b1f74a62581586224d245f958138dc6472a94cc17d253154c6a988370b023076c1ff805d055e09e2c07c5e10c1560361f0980b8fd251bac04c79f2455601e0be8c52adaf0dec31b87e52dad60160da837eaf6b05f44df455987a21562566cacd2cff06ac3f0967e8ab349b408b855892974ddc08b97b48b57183430785ab1295600e2ef860caf6303dc08b937727da0f3c432871d2f6145be3de916eb0030934124837b154145be2cc916eaf7b1604bde5681826e5a02a69c58f29a54b6e2c892da84bb091c12e52e58b1e4b92a0dc58328355a562ef96948f5b092c3d645b189d216c2a68c58f29a15ffe3c084a10ef55ff624586eea91b0c3c34c813308b203cc219855b291a1382bfdc5df221d51862b39460aff30f443919310afef03dc6e655578d0e47e2a4fc3d11bb544760659556929715444a545af8b5e18324a5c0f712961322433c0f709da447430683cf12c6219c08b93770e3a527a9a7d34f12dd5fd6158833aafe705e44d552c387a24b0aabac4ed27d9156610282070b72156288ec4ed0c1a4fb44b149a189da03dc2c489a1086a258caba93772239273e4e78916a623045c936885310aa16e4b2e49c587a2245c48f89c524da4a8c98885589a8f1f7c4064b6796ce01e46a357f1905620b4786911f0fbe202abf7c415082212ea7dac81310713e067c081291f695fb63ca9210afd718044149533097212d433292eaafd3256c3d257e790aa156cb4b57e5887e136ab62c4892d895f8e7868321058d4ace2cc92b2afc3006400f8413021e136a9f6d377022e03dc10382050aba4fb2befc0f90e4e4f82becc6b32fb15f7612b836cafb7359c12b8d2cafb31a9c32257d7891a034abeacb8709ee3752a99c52b2a655f4e38884b8ae2f0e24b8b5531aa62))) (q (ReplayFast.packedGroup 6 0x1c8c8135397844e404a7fdd3971ff5629e27198a6b2d71c443bf5969955613945565967852a4172665c2bd19960b1acb2c32b07fd43ee0d390fab2c717cc99a49c589d61c8c4e25961865e1afc3c1552baa562762ab1c71d01e66262a1ec43509ce1c8cab1943c937301e434a84f525de26dc4dc913523de1162425c11f1095644e141907ab04f1eccc8957e98caa5fa21e4c3c9304d530e3f094c2af7f05e4bdf5111a22207d2cafc1930a914986a759260b0230d249ea837f0fd66042a9fc3bb07ba54faa61c59f2985081e2778206b2bb1f048e857e7a4da4ddc39184ef2fcd6306079933c840f0f4439184c901ee081a90ad21510a512c625895cead930e2c920533182fa4cc2a35c3bb3181147e114851e8b6710d439180f728d653ca2b0c5b10ac216cca79523b8b2248eaa42c3eb2d914bee07b84e9086a0674a4292fab2b717acc3359598f2a3602cabc59132ab01e4a4059538c0a0712ca8c38b2531528e2f29346a31b4634a51594f83c226f2906c1e116f64834101551f8a5e547aca6c7e10af907760ee83b8b2970accb1d49118be62442352c7df0d4a2032ca4c7832a161e0294ed29d0381651e7ac8f5105023d1a8d8c81f236165161df83d908054c2e116930ab2871cac3775941813e08ea0dbc019004606dcb51593fa0c20a6482b593d801a05a40af84d1023164ee28884b8aa371f745f5951b10c164e6117851ea53307842c39298ab5717bcad559378456497ac9ac22f0f515ed62f297b4841307841045933a2ae08fac98c65b0eca1c6ac96d92d308964be0de80290109578e33a95e2b25b25f4c95d17f08fd578e34f95e304d523ae47582d0b25345fcb0a5843889e00b4c21434782de0d1ac0bc02d302d634633a805731a14ba615892e8b24f05bc75651e78182479ac92c67531a1599e01f9666b247111c05450fb813e43eac90c22f2e09116622c92faa48305f492052258782095c1a483b306de2044912579183c21784bc8551d8452497aa75c3d12621132646789db1196251c07b872309913fbea75823e9e6f3fbc7f482851e6d01ce0318112801301cc00443cb87965472a3bd4910bae51dac8fc23d0476069ca1c591da7fa15f2c8dc7e9070564661e898c6b22f0cac04f815e899710d427484ca938b2714a9159158032007c0894f098e961d5478448cd83c223341fa855f122e246493688bb26de2142c89c81f28a9644611694b2878b17cc1e2484182fa14da3dcc5f10a521ee4ad791931081643e11c9704b21b0f449c9590b80a6067c0e059098f3e5012c83c7dd28dd6416119912cb20706740f083d121f150ee192954a87570eaca1d57998bca5e62c80c38b28ca522a9f8c9510b724fc2c7fc3f926d74dac0df58fd8f824acac7dc5e502fa07dac6dc6c331b563e6274941cb1ef1f74a3858f583c25a52c79c22f24a9086e0f781a70442086ac78c6f11f6963be435889301fd63b60d3822127ed0f1638c83c4b1d707841e881fb1172045c93694e70abe4fe2c74c09b03b1639e3e09344b1cb26541c49348b1c7562c30657b9af7204cac70c0f3023e087cc6fc3cf07e907a612b81e8b1bb027c0ec552d83c254b49d354b98be61c64a5c58db8b4611f2c6cc4d10e7d5e76330979cb1af0934124837ab02f192cc0b58d583de20a41f483b4b0ef19e436c9876b1a745fc1a2826b0c460b32c68c26d2bc61a72c67cf7721ce113c86a48558fa221520e1c2772c9e070ac66c70f0789632e2f78421096563262f1879f2611631e4099215284d63160529118b1870bfc6ab58c186920f649ea83af06de45941ff58bfa4ee22d2c5ec11d038162ee36b80b701c662e68b382d0b16f093412583b8b00f069c10c577786222e32066c0cd02255d5e95c9776ad5b457c07155e1889e574290cc6012bc124c631597568caf195cae740c3834a030a0e2cd5f038a2fbc2d09343126208c4112822f0b42331427d81151d9649746ab8b6f1ac20ce41888fb6a3e30f440f0881324b6157c90c41c5838a357a308c697071a47c20e2cc53038a358c2cf89310c2208a466281e11aaa1f8440487950f825ab2308c611038a358c0dc8931046a51cc6aa56ad937a3572a39c3e524cd4d0e2f58612a50305e40fa50c58fc24812308c1b912620fbc38f916b0c2207146b181b912620fbc38f916b09c6314c1158cc503c208cc2cf84fb16de01e42c8819d1ab653cca4085b115271a3c94046118a1a35620e2c9310c220fbc1158cc51aaa07148fb8d668c232a4c62986111aae0e2c3e890c51aba4786289916aa18b05f42f29343268235943ca85ed10460f0c42246119aae35841c591030bd6356430886130a2a2dbc19c831120f918466ab8d61071624c430890c504523314b568a939526359a862cd611aae2dbc19c84f506224242498d73317de466c2f58d590b2233546b0949d0c2e18645b7859f09c613ec03c8d631ab61a5421a8d7d1262045c9bb9473198a601c6ab83390622401a860c5a1045e52ba85fc67d25a611a421885990d9942ee36486c70fc2478285cd0bb217e42dc3a390b8a17742ec8608753218962d6853904b050641a2c59c1ed043162c686587f521850fee1fd83fd202562be1ee817283d30c7ca8c82bf00ba07a2b63c093013a294e01291b52d8d1c263848a52b15b1cb4a6a4209886a13a407b8208929713bc4a558ab8442) (q (ReplayFast.packedGroup 6 0x6dc2d185cb330636942c68aad09da2afc30281b70b46660c4528a370c122594351896324da059c11e923907de565c20a852b2d0a07fc57397e707a62c4452143d38e46163420480110046007c00c881328ce15343eb87d5145a277456883d309065e643d18974914b06dc2d199830b960044011801f0032565c0cb88a5145a26860be8ad0914b2ab4c7b88a5209e3f520dbc1670c0a2ab40088023003e00640888a372b2e08dc0cb89a10b46172c5318a2514d205f45268e870fba663c0db4a6381ee3ea24d0c58d09da18244b181170022008c0cb8605046e00640548a63033a53cc4d081e11469298e5328a2514d2172603c85c88b97143c6b445c982fa3cba2dec3cf29cd059e5158aa50b92059caf485bd0356169c208841524fa2a540ec4167954a059c2e495e90b7a59bc208841502f2172c25a80d532d261622e5c1790c0a28dc27197688b932ab43028a3702ce28accd989651176565c0f08aaf268e283a28ec7231faa670450741678c0a443c0b38a37154a2ab40088023144a298c2e485cb140a565c534819702fa293428e851714ca13947e84a4d94da2ab431f86390e7266a453545cb882210542d3966f2bd24f3ca578a650b7a01b4526858909ca55a425a89670a2e4e7453586991af91726531910f154a2ab406a8a250c0a28dc2e48a052b2e66cc534896502fa56022e4c4152cde57a49e78a650b7a17242e5814f09ca3a72531d10f154a298c8878a25154a0044011822d140a565c2c68a69032e05f4a02879506920eec1b84a638c0a298c11c807f2bd15fbe2f99374ab2f10442cc85ef0f824a920b3c829082218fc31c94b10e7a147428b81670ed22fc40a899692035059e31c863f105252c439e851d003e443c00c8119320e0f3c3028a37155a059cacb819914ae28aca73811712c655a455541678a2e596c4149907079e00643ee92390c021814008852b0472665c0b281672ba6658424e81df141e295c9c992cf1485443e887925f154956be1dd9964a21f18fc31c910f2b5e1f7439e92b6ab5f443c556863f0c721ce420a852b2d0a66f4ad78b2109d61c8c8708147267a2b7aad7d9bd0022008c00f80192fde56bc51f872321c2051c99e8a2cafdf66f440982210c0a28dccd9896312ca494441c86f12fde287c50884eb31825262bf7d9bd2fde035409c933d33fd5fbe11084110022008c25b97ef028e17bc99e819715a236940be99f2b37b105429596850442181451b8411337a291c5118b25333218344b288bb24a207d49b7883901aa1bc457384b7028e4cf2887d8f7082208843028a37082a14acb428aad34022fc4378910f3366259445d925134063ed441c8a2333324dbad01d47315bd66ce45a99b2a21f181451b8a432b5e291cc018813221d680611080110046007c00c80d502724cf45088a2d33ff22d44b288bb03ea05e40be98fd15a167f620884150a2a17ac25a554383de550acfdc01f003267e6089933cb3ef08ccab253478bc24d1acbdc38d32f567d631884110c7e07ec06a84b7078e1c6ab7ac5a50822104c23a8477014a5bd2cf9c7231fc967c631f86430c7218c473f59ef8f3e08c48144b098f3e2c22cf6c4b3096a67ae076871aacf7104420a85ef2cf567662cb85f108226762cf4ca190f3e2882cf3cb130f3e2c92cf2cb0f0f3e2c82cf1c79f1609678627684eb13e93d162d294af1e89677e11099dd834e4c521bec37d1535676e2ce841100221054209801f0bd6143425a847508ee12cc07896f505760bf484059d98f8e4a92cebc79f155d67561c590a6b3a710443e39678a7b34f649b659d1957e5c1452b59cf81ee3f2ace6c0791ed9672e114949cb11b145c076988cb39317bcb3659c78a56104c2cd9218a7b315a445293d8934f08a44d353ab906e49449d559c58822004420a801f0bd6497488185130b2a52f4259871101e1670e089821e9623046c008802300322b7ccc185990b462c440cb80a9337e3cce0be8f32b38305f455759bf944201e45825999882205e40be9999162566f627284eb160e147459155af89ca13ac51a851d147d28ee27289f2946f28dc51d85e70bca56ba51bc5df146d66ee150828f20b95cce1129732b37301e479659b7a2ce5962cdaccd1164543ee11090fab36755a43068a1709c613ac6b48a1e946f17842ee8a36b363069cacb59af8a3235a2cd6ccd122062c0a28ec51d1ad1334e6699020ab5f1044ad759ab963e2b9c0d9999eb3531c8c7ea55af963656bc5844a3788220044011801f003228dcad78a42b34f1e54547572d870e5cb2cd2c4110f8259e2cd1c1e133434a7c9c5599f8fc2661accec8232a65666e2cc87e12d455cae11c972ab33316643e08548b32f4c7ca3881b6b32b144c88b5993a4be4cf41108112b323166c2a255338c0607bca99598f914a5c8ac84c58b02f26422cc6c58b3211662e118946ab31317a4b3656cf878e5b3acafc59b32bd661e2fe859f2d45661631c8019065609e2cc1c7e10c0606ccb5153a58b124e92ac5d58b0c1141b62e2906cb30321ac489597f8566076acabc19d32ad03f6446889501be000407e597d8dbe4aaacbdc5e12976157c4e859798802101c09f997784265ba2cbac2db2ccd65ce36b95b4b2e3047c7e0596f878e404acb6c58b0b0a374abd6c5830d2a5eb2c1ec00b30794ca60c993288a9f5cd42a793f8a04f) (ReplayFast.packedGroup 6 0x44011801f00321c8c55995830466674c08881971f923f9407b89e113c605f45c34945b3c22adca5089ea8dd71f44c81453587820eca004c00914ae007c00c8aa524be14d499e45a98af651c229ac2290225130e1c58a10801300245594437928a2754a1e400994ae0024b4784c302ce162c30286030fde2ab400f801907b6277c11386eb0b5214d4307896302264cf4a1c8437159e06642bd8a2f1466059cccb99e6945f10d42c585f70fa225642918aae8a6b13b451d44378dd6277c11384370a6a2b42375c9df044e007c00c99f913be089c1ed81ef0c06059c208801f0032044ca1c856b0bde4a942a287950dd6283a516d2a506d615124efc3db13bb0eec20144c382ce130c1ed8227043a4b5c2b589dd0fde18e431883bb32ca1b1c198954a93bb10442098475028611ea261c4c30f2a4abc26199fb02ce28cc4e8cad10f3e2b7a261c4c3141e0eec2cb83db03de104431f801f13a20874c8a89df145a27742a24a2d87760d8c202924e93bf0eec208863f003e4a944eed55d080a0b624e8c1670b2e0f6c0f78603044e67ec95792010dd70eec3f7817906c60dac1d783b310521fb40cc8a2f0b16007c45a89d112ce2b9c1c68915258e1f4453981c10fee1bac03693d68987059c50784c3044e14d4cfd8ad08a6b059c2c5840933f628ba261c58b24be2b442048a2e886f089ccfd8a10881305f4a02400994ae2aa45318acb0a6a2bac53181670c061fbc556801f0032277c2cb8009034e664c3f640098012258cba0899514850026208841300122a9492f8a352679002693687d10c0a1fbc2c586030bee08f492f8ea10fda06644ac8adf086e162c2fb84090022008c00f80190bbe204cb9a943f12ca259c3928a2d13da2774508925109864b1c4cb91ff03c607943cb879d0011277e3028a630a6a004400c89df13d62c1411e80a924be3d045088079159d2c160b386030fde007c00c81a70b3667e43f649df8a6a298c30181670fde277c0d3859b0442497c3f649df8a6a2bac4ef8aaa95d717c4cce49df955a059c27291a712c649b49bb943d12de24844b3891512ca49443e88a630c7e18e43a18a2b33e2283c55b85e11f6a0e2cb5383f90de21a3cb9745358a6a54cc408999d158e2abcc0481668a6b176c53181ef02ce2ab45198535158e204cceb922a8a6b190c3f786310f962bfc4ef8b13164a679c5238a95034e40a429a822113f52a5657f8b13164a291cb648a2294d7678c5804a65b23e0872531d31f145e298c55788290bde54ca531c8292a66176c0b3858b0c1625943518a33263e298c9918ade94c728441f481ef003e00640d398ab338528e63cf8834946b051c09f84769467105429596848f170f9c41483490c7e007c3c549ff869254c24e1c7d11386265a1bec79f0fa20df44cb49758c7e18e439e96be841317ac98999c482cf059c1048a56919759dccf599fc84132afc4ba859f0bfa2ab446589ff146a2bfc3ee9907303a298ccc39997079e1c74cd78199327228cc575820913e128d655f923913fe25d45238167155a0044011801f003217acc829867022227ec51199a501ee66640cb8fa293ff25d42f58abf12ea167c309851513fe2ab446589f101ee00640b3801f022225d455f8cd1109a2ab431f863915ee1ce43918fc893ff2afc4ba859f155a6414c338613334a138c4ff8a39170e28640f0819d19a2440c58785b3160127fe55f897530ce64145568a6513c603dc4f189ff0032059c00f8111109a25d455f8aad002218fc31c8cd122061ce451f8a3501521c8c03c8f2a94cb25d455f8a65320a27aa532c01112ea2afcc338023334a065c2cf861309c600640b3801f320a044455681e1109a25d455f863f0c723344881873914ca287c50b85b30332667c5084a6581ee161c0be932d1f421c8ccd648cb91962afc4ba85fd154a57a41f78167155a007c00c8a650e8a298c535811113f603dc27789fb1446004400c8a950a1a2c1c05499b8952b08d47d34a6b8e8a18fc31885152cee67f4b4d99ea94cb4c7ccda48cb91962afc4ba8cd1156d232e556820713d62ab41e88975157e2a94ccf819911960f44a738a2a91971c8c2cf8411082a104c46588cf128e276ca8788530ab6204cb4b84e309ce5a6c58292cd0bd62a5423b4a63957e18fc31c87dd0e7a6072526c1e10409268627784c882cf059c5598abf1342167ccc18cd11b49268655f8a4d334a167ccc18167155a18fc31c874531ee1ce4cd587230022089401181971fca283c4d08a2e916722cc1fc4a4dacea2afa4bac167156522ce459891a914b17ac114912c8b97028488d451d8fba60720dbc3bb0801059e55f8167036e27aa1e9c1970a3906de55f81b702ce0f4c2e58019003e044455680f71d0a2056af48aa48b97295c1e9caad082a14acb428ac733620f4c56545358b0213b4306896f1242259492886a312c64ddc29a93eb106e20d401b85b90b6a205c40a86512afe6384ad884c7086e46b21e9c4ed0c0a28dc306896524a2180c2d381a72d461f34cc183d308220044011801f003228b456885ef313e4a921e9c81309da181451b860d12c649b442787270e4a1c8c4b2925108120044011801f003228b44ee8fb5132e193c37c879b231d06de5078abf07a6059c00c81b7003e67e4acb81670022008c0cb80190152007c5678a2d15a201e479943d3957e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdca20869e936b0f444da441d806e1072750c3e930753a762f0940a9d0f0924c2f4a2d807228b2204c58108113a162f38fb49afb032ccbb43d38b220f4a6b8c82732852c960d5991a964708b4c8b48418b0e2102590c651230d107e32c841e96370b9c8d04b15845660da589c6dd32612c4609b96ea961f161cbcc448f891e62b2584c03f2f51298e20a8a628f6320ac3d84b07acd20022582d66b00112c0e17795ec96030bec76e4aff8bde45ba57ed61700112bdeb0d800895e74ec40044af1ac5a0022575d1830c6a472a56fc7252fbd1c562f9871495b320a4bb14ad787b25d2a568c31f2d752b3ec6b9172955b52bc8ca4a8988162a2254bc4ef29412a562c2930e812b002c04a4a73a9e25e9a535c0ed2ecd298ebf08008948f1624bc747b18fca1ec2521c3bb2a09107e01c841e947f213c98084ca94770accb1f4a358fbe1a047684a3380765362517c82b28a928b632c9545047d288e32990ec94432884a0498a0944300c409080de943f4104149902c942f3cdc50f8a171fcd287e1458289328d10be2f7842e943359cc2904a17852a3fc23a0ca1714321d0415182a11ea5286650b8f5120ae0a948304a17942e2864145828d1ec1286650b8f59052641ea50bc28905220a3c7ae4a11942e284481b8289052240ea50bca17327e0a5414e905a942f40b481582a3206128461408287322527fe7b28285208927de32995ce93eb2a5c4fa874b0e9e40724fad0010e8e3ffa4efd0ed0c3a580a4e8c5e11d991336978857b256d130e05a80fb25b10f2e2d38223294908262f280d902fe07da0b3d4dd006614da004c6310c72190c31f83cb1cfe0024515820902ce2aa4c7a89de82cf0f2c31f86430c7218c473f816704122aa20b3c16700120f2c5158209099a2744261931f152a47c491e838b33d1130e2618a1124822b424e8c167001228ac2f383cb041213344e881e108223c4cb3c81790f2a07e491e88bd122a4b1cc808a11263e288a4e8c1ff2e562bca266c16700120f2c5158209082213345798b1b15ae484c58f923d0f2a657c4fa44cd955a059c00483cb145608240ff87ef0c86007c318801933121f2cc908111099a2bf457889f10f3e673a266d921331213345c389f70f3e48f44f6921313f51336c9089d133121684ce284cd1b4a6794b29923d16451336c9099c501ee190c3f7863133121f2c2d0820709de0c44ced96f3099a594ccf38fca899b2b44567879f099927462d0852b082667145908207164a486456f420982ce1fbc1e58209154a25d61dd863f0c86007c31c863107b24f5445783492cda0ebc3e595bd08df0d248f682d88413059c00483cb145608244a28aa5141e11bc1ec84110c7e007c31c8019077654544578349254a1514516837b075e1e540bc827905b267c455985e70b262654a6e896501aa49445658d7110264552237c9d112ea11bc50749758022008c0cb87ef0c8627ca237c46f12e927460088023032e1fbc32189f313a127d65848b1a93e70eec4ff497595a2102456b455d84ae4512104c3cb02ce1fbc3218631142e1f2ccfb8643079618c40b387ef142e10443e58f1302f266242f485950f2a08244ba86130c7e18e439c8a2b001200640ff801f022207841e58167155a0044271850d015215744f989f513f6163c34a84370fa25d522aec0f7143215742648723337e3caa2aeca1f0aba2c0a50ccb07144615762c783d2899303dcc2484c90aba53ca50bd103082259e40048a2b0796059c5568a1733162b445158aad02ce00241e58a1733162b7c0b38009079628ac55699ef142f1044b3c80110046065c50c8a1714d62c040be8d811fae08cc4f94a19882259e451782092906004401181970fde6794b79869509ce288450c819d119665545c348cb8c7e18c44654a218f3e28840be83d31fa608cc4fb4a2f80221044b3c8023032e1fbc51782092de628cc5108b2102fa1a547f04a3380221044b3c8023032e1fbcb7984cd143e06740be93df1fbe113c7f04a2f882259e43f78209161e5bcc266c69521d10f4e274932c87970f4c2668aa9150e208c1e588af154928562f698cc908b168411a44cd87a6665441184150a5601fc26681df2b811336556816700120f4c4a28ab315960f442c593db2cb627aa1e9c3d30c7e18e439e972315490f4e55b8aad02ce00244228a150c7e18e439c8a2b15962acc39187ef0022008c2c5980f099a258c9bb926d287a2a944f58aab1e8a67641e94a15908a2ab431f8639145e1ce45198a35142a409c5234a158012059c5568a152b065c1250ac0110046674c0cb8a3b15fe2854578872302fa3f5251dc3c30022674c01181972a0a409c5734a3595ee4db4a8a8ad8946700242a98166945f4f64422c845156627861e29952908b21144efcacb128b4c7c5524845908a00240b3858b155a2514275860f12c65fe45544945909a2bdc51f899512c6413ca7548458012059c556863f0c7262bc39c88450b16277c4f099e10c1e258c08b937712892786515822d315e1fbc00886390c622784192832b330a055c13286c7209e3dcc53849e18b16603c4b18117077e54b450749dfb15e2b2a422c63f0c7262bc39c83bf104600244f089df163e17b4ac18233148e2114ce98a2313f61e546c08b1293c32c542f6958304662114ce98a1f147e27d43ca8d81161d277e00481ff155a) (q (ReplayFast.packedGroup 6 0x99a51bc6792c0a5e2c3944a2b84c20dba507c389196d27d6315862d0e7527ae56a93e093a3006400f810e928b0784b4944d38bfe15b426985d890b32454963939e902b1cec8fc91dc8f17084c0a283fd046a08ec2d095851dd91b86133916d0dc1190e36c86428eb71f843ee83ec8c87588c8b682d08c7f0ea4b2a4639804e04ac04146318fca47022e4c175032d16ae2258a2c8a975fec307450785ea0ce2282c1ef29f90f2e004802309fa0f2c55980230c7e190c31c86310a0a141c55f8d69155613cc2d589ea8a0f008c31f86430c7218c42a585068a0b008c31f86430c7218c4283802315fa2b2c1e58ab30a0a2aa40048413082a136438e84db01e6204c2e48abf1ad22aaca53896324da15644298a57154a0f3c93345c98bbe162c617943e8a0b1414011863f0c8618e431885ab8a0e002420a841309b6042452b802315fa2b2c26c871d01e60f2c55988130a962afc6b48aab0b1228acc07940d12c6157cab0454b87962acc0118afd1596002420a841309b21c742c5943f13b24a8cc078a2a8a0b008c57e8acb0012104c20a84d90e3a0f2c5598505155635a455f858b15e22b1cb9a926f287d14164f583cb15661414279901a8a0b298c1118a0f14560f2c559802315fa2b2c0048413082a136438e863f0c8618e431888b512c649b42828aab1ad22afca1f8507a22e39fa282c3cb1566283c4f580110032111c279807901523dc21e5c02319a200240118507222e00240118d9715962afc20984150a0e136438e8ac7102650fc4e992510a0a2abc3cf85e307951416004971d00450f2e41986f115e5008e004802309f617ac30c8009004613ec20884150bd612d420984d915e644ac1e585ff002214ac00f8639003204e45319595257a084411285d91d9a03c442c82fd05ee661c88196ff155602a4c3090968797008c0048413082a18fc31c873b09f61362011cab70012105431f84130c722acc01183cb1552152c39d8b071596136407981090a0a295c55585592f19152e559802300121724079810914ae16ac00480230b92042452b80f315660f2c554854b156e10542098a2b03c252ac55f99d1132a61540a3896312ce25a42af84d92dea045c48a899f0e3a2aac10284f10d2a4bbc1f887608b93008c0048415082613fc26d454b8046002427f878a8797008c5598009082a0f2c52b854b0a0a5094b1580f30b57283c2c6819d281a28aa2a5c0230c7218fc00484150826152c39d84ff09b1152e5598aab0b122adc27883cb14ae008c0048415082613fc26d8a2b01e617840f08e9d301e27440ce8965079e283c55288bb02e608b459299f5330a0ffa1e5c0230012042411383db0439008e2e489450c7218c431f8ab7156627ac40a8aab148e25a44cf8967258e245427b854b01e61d6c39d8a8700462afc36286950796088c81043cb95560044507939f15a229c2011cab313d62aac523896f114228ac4b392c7273a259435184f70022008c00c83cb2d1e283c054959700f22abc0cb817d161e3cc43a792da879704cc2d5806d0796283a3adc5c90eb648e455f475b928a172431c8631156e27ac55984f7102a2aac523896712d2267c2a587ef0d8a2a1c5558695156661bc56385df07b618e44f58a4712d2267c27b8011003228dc3ad97a10e3a0c241878a7113ea02a4a8c49f584460ffc4fa947705f25aca51bd86f158e03cc1ed8ab313d62aac523896f114213dc0048411082a1bc451b84d11dba1d2c09885ab01aa283c25d85c52a253b76aaa8aaa946f1bc4795454b960e61bc91c8abf0826002420a84e10e3a136c963939d122a2aac55b86390c621fbc2a549458c7218c455b8ab313d6172440a8aab148e25a44cf8967258e4e7448a84f700121054209801f0032043c53184e1160e1c74c579239157e152e36286950ec225142a599c9141d251655f8695158e190c3188aaf0f961e7ca0d81231f852056004801f00322054087910a902b17241ed8ab713d620541878a7129fe2a1a40acab313d62adc27b80090822104c4a28abf0b4620540798a371dba25bc450813309f251224a2cab3156e27ac27b8009082260bc4b789691142267c40a80f30262035427c97ab285212da40ad10b0011172655b8ab313d62aa42e48abf145617844a28aab102a283c1c59814928b2adc55989eb09ee172455f982f12d2267c7668009082a104c34a87610e3a251426c48158b92002427c96f48b931724acb8aae8b9314c47978aab13d6004401180191456205450780a9032e08f42e44815801217fc40a4f2f801217fc40a8ecd1566565c55790ef1456259435180110046283c0cb823d02fa2c3c7e687950676473c552494589c62afc7978ac7128a2acc2ef8ab7305e259c48a896524a2258c936858b0822007c00c8b071596043c40994fb30121e545528aaf24be657c11e4f2f90462adc2718ab3305e25a44cf8ecd00121054209801f003217cca99810f09f21384555871d26411e2e0048415082618e4318863f09b21cec20899ed0b8a1e2c552454b89c6164c00484f90bde152c5554f2b9566177c0048411082a104c26d8afd01e62adc54384b3096e03b451585c50bde03544f58a63155e13dc1f4980331c6259476686a32472544c55f9323141d3b763068ab29d9b2aa455b831113d52dde287851116ed01ce060813d09a201ca37bc6470ce6) (ReplayFast.packedGroup 6 0x1e2c73fc27f1cfd3a0633082b70d8d25163c5901b1d020f6c4a291d90eda1e2c74184b716062c446e497871cdd3a0e7408e7b09aa19ecc45831f162637246df4e818eda1e2c19d827f056e39fe15d901b1e82405c7f68e73889a28b26e4c0c107b60c7c8e2499b89ee406a4a2c3fb1cf61e2c0798309079e266c084949d1b6625146714dbf8be612d24a2c94518cd266e3b6833b05760ce473d84d7097e19ec347871d0f160c2473984b70de21b7432d873b1ce237245c4875d13361a8c80d84f51b7e4b9c23b87191bbe165c2d28de11ba630149918c669ce71db473983389cf719ec3b68aa91cf63a0473f83389d030f6c08a8e7f827612da73ec5a308ed39ee33d8aa91ce612da73cc4eb203539ce3c582f3202539c6a0a861b0b3a1b12737cd2709ee2d821acc67b0cc2091c36e87651626191439d87b324e60d648d84e6d855a5762734c5e130ae07d2731c7c92561398608e8b609b2f19d46144d8f8072263a2d8c5b129e5363638880ed0971352e36690c2985f47ec1c24b998826002457b89d10e661382385c70b25c52dde32f865d254925de32f84b292e708e4809490587e2429a41fd8b51a311f2e3ee859f151e1c2e32e880c8def179c40885c3117649440fc91af106d1a3633395528c4f0c2c695453389f61224a2e93c4873b0f441cdd65d27f10ba61098147047509562b7857106fd093e09480e482df3bd412a816f1d2e0e6c48286271d9214cc1ce8e990d1a0ba4371824f11b224b437b8f1b07861c6c33291971e051bde41f94188d1b3c5c74c824f11b6257c46c892d06121a3478587810ce619348ce87ef0a5a14a438584a10e1a1f2c78191971e351a36354852a873b241412a816f1d2e0e6c12788db10ee0e72299c25529950e7678b8f150ca661fa1cdc16f1d750d9e8c0831685c7047c77e416f9dea25cc48286271d920c2406a85d10ada15bc2b8856305c60d9c37b816f0a6639e41ce868d30260aac0ec83c307760e6c58d821f153a08d4751453396ee3c1a1cec2e30ada15bc299416f8dee158c4b983670ade202c3138ec905c6095448285290ada05bc8ad8d4b073a14ce3338e7904ca25dc346439d9d2a3c442998efe82df1bdc1b386271d920e744b9890517323c1c74a8f0f1db23c44773816f0c9239fc4be88b71d592e662b1897306ce15bc40586271d920b8c482830901aa17442b685711cf21a34a3d9813055607641e183bb07362c6c10f8a9d046a30bc5cc4b779e221fd477346f78ac625cc1b3856f1016189c76482e304aa241406a85cd0a5216fc3788d97082e23a425c84470a1e14342338f0916ee36346c98d8f025239cc73885270ded365e37880d5185b17342df84ba92e703542e685bf12e63a0425d49738c4e3b2406a85cd0b7e39e417389730d521dc48ad84b492e7189c7648b1b07863bd212ac25505020a247558255051a0a2c14486271d9239a476f82e32cc63b8a12acec704fe24143138ec904aa00bc6cb8e61175e1a042958c2d052a3b9c4b98e6311b239b47414e638ca625cc3a586d122b130b6340852b04fe2ebc2948eb91cfa39bc4c68eb70e961b446168eb12b52398c1508eaa985b194437c452b849614b42958c2c9cdf047c05a802f1cf539b6446811f303d39866cb8e61052a0a647714e619d1a3aca6cbce6111de189c7648e611cf209fc7448e6d05c6456c6cb8e6e9d13189c7648e611cf209fc1508edf05c6456c6cb8ee09d03173429485bf11d2119425c4e79849614b429586e30cce1912730c6811cc20a841528ee29cc31a047308e71054639a2730c27f0c4e3b24315803f04ca0b8c3408ef104fe189c764862b007e099417182a31dbd095612a86811d260a8c745425584aa23bc73082a11d15095613f85291d2e3a2414c82971d2639845d795a91cf23a4405a811f0cb2095446c8e7b911a037a616c6e327192a6614695f2920b24147754a8d851a5c64af94905985a189c7648ef505c60e741b3942d1cf615bc2b883810c4e3b241cd83bb1aae0fc47628e811d1e3bec76b8241016a015c0178a9902de241454688709cf715bc2b88eda985b189c764824b0612035474e8ecd06ee0c1c61686710d0e3b0c73d8eae9d8723448bf8e9f1d853b361e08e9d8c4e3b24374824b0ade15c4766839d06e63a7476dc4bd07360dfa74ece9d06120afc508856f0ae20d741c08d1a9d9b189c76486e904960c241b68377069212f44818e9d8a5a14aca8b4903857e284468c46279dd6189c77a83591d7602dc4818e7a9d2f00c40178e889d1b0a8c75546278c4e3b6a6b4cd6911a139fe33982a30fea4672616c52d0a56542a477c2ab2c7d21be109823884d319e41344627816e21bc3138eab1d163b7c1b388ef1dd1189e43780b70062189c0b78e8a8c4f189c61682d0920739fc468486f816e3a3443789029d1b02dc73f88d11cf63a34744836710de3a5c3c483429cff0d1416448efb24e21be43788ef059139ee0188295049d365e06a85bf082e173425d4d69868a5962617c11f1cf5260e496898d130656ec34f4afd927e1a7a579c52f032d2bc644188fb06252b2e09f96ca958f193414386750d3d2ade22380ae9567196c3b886c8955f19ec555c52d0a56196ca844aa98ed22a9636e873c950f014c091808294e30abcb1d4a638b9a14a42df94bc94af0a0c13482670c3a0004c3c4a4780ae))) (q (ReplayFast.packedGroup 6 0x8e4bbe4f5d9b4251cc6d08c031e623ccc6d8990d19c13d669c1855f2f653d4e1e396bc9ea313acc164f4592ca603a798cda107b23cc479bc1b3267a4e3ca7f98689e633cc46d04f33a63e376a798c3d90776181420184012b4208da797c38d214d03ae8da80eb0971151e07385469e5715ec2b586bf10153c6e25183069e2f509487945a98b524bc278ac311269d0ec61d8839c8f4f204cc4b85df0b1a495cb9a92f512c625943ea87d724da49444298fb50c9e1b443d34f11850e3d42787d6511bdd134e2f59334819b01942b685d909a60332785cfef083d1cc639897a29e133db4825829f21853c1e7748a109e073ba468c4effa33257ca77dc0550cea54f2771cee320a23d34152903c9de3208c1db4ebb882a3aea776c5c5076d208641092689dd33ba4771827b1dd641f414090649dd70a0ccb34ee9a08a40f415082891e9a09ec81a4ee79dc6411481e82a11e993b8e7718f65052a3d7a771c29b29d93b8607f889511f53b7e30f87289dbb104c20a84d900113b6e1a791a89daf104c20a80090a163b5a76cc6e90e853b5e26c942d0dda136a766d24d04c93b2635486448b7b0674587894d0802045c2de4ec78efe19ec3c14ebb88263aec0044ec5801e00840cb96b09d871fac7fd837104b609c40cb81af07013aee28584da9d731224ad64eb78fc24d841c14eb38dba1d948ea4d69816e35a4c504eb18b4e1e549714eafa5a61b2a756c04731253aae184812f02463e02751c62b28613a5e340963f1d2d2c961f08b2487f70fec20140c789ee54940634e9daa2a3a660d598109d2f06ac9e791190d993a469ea972306921a1c7484e9580b2045408981ed2a2662024a4c10b12913a4e41188498be62122748c27704f21fa4c024e8f83525f12746c82924591e4e1a887928aab1c642f997cc873b0f449fc87d50fae155440985f90bce078491e839d118e49444518e850daa238632788e0873b07841ce4e8b8c964f82744c8292d193a0e02191fd236a2b5a73dc3d9045a277273ccda9279a36aa40bc817296a20e2738c7e1273135662cc92be9a6352a40e981a7047534861e696de97cf167cac24af38bce4a7ca454ad790520ee2038c1f503f206fc01381e503c601dc03892d8923f178c409838b0fa21e7c9db8a9a8a9f0fd448b891f24da4a8c2a745c98b920dba16cc2d90dda07cc2ec4ab5989e0e2463c4aab88ba2f9c1c38c1893cf1f342ad93f2933715bc37392c4928b3c3440348dd8bce4fd242ec2252b1d216e2d393588a0b0fa4282475b80b213440a184688dc31d1cb2245538ca200cc20d44d58e8e5112234c0cb022511766978be71a610d66326829f21d90bd6440863885e702dc142864285db17cc25c42dd804e237210bc13b2a9d08563c5867b0eda0b74268814931b2449439e81150c02085410b8ea308be1b9c2f5852085bb1db433d878b06b20fec16e813b01820cec19c894505ee0bcc17a82ed0e750bd616e813b07f61db419c82df05ee0cec13f80c123b21e2c17a8215021e01447fa8ff70dc2409217ac35905ba04ec25686e50eda0fec0608641008e0f2c22e852f05ea009222ed33515690bd633d876d0f1604ec060833b0672251417b82f305da1cec39f82bb1606476408691d306922b5c2a096652b310bb6b2b80470cf6216c42e934d05da1b0c22e91b7318a11a4579855c85db197c362920708610b761fd876d0f16154c19a82dd05da404a16ec3590cbe1db433d855309aa05048ec878b05ba39c44f382f52f0e349a17ad787203613ac69042dd86b2197c3b6867b0aa61b2436383fb066a13540a091d90f1604243ad899b05ba205439a85a307964a3c40442dd8f161db48ec83fb09aa05042a9833505ba0bd4bc38f411fea40947fb80550dc1279ebc38d2493375e1c537455389aa0fec1ac865f0eda19ec3c5832113361b745548b130e760424255949d10b6217475193350796279c5588db319c619142a98ddf0f6e0e8c3c949e7a03635844f384f10d8635624cdc99b038a358473c8d5a933704244cd89e79aae33142a98d629337042432f83cf0d8636fc218804b296607146628bef2726314a26ac3fb06b21db43c5833b06720adc15d89e71d462ad426a899b15552ad632f867b0e7e449408a8601042e11a4362917b0afa1664c1e843089ab3a8c32f867b079613545558ab50d860f0473d4e7f8bde4cd273dc4d70bfe2054182885d29d2032c1d083e9128a49cc929857d0a76531a55ac65f0cf61b1425c84170be6632c80d97d5156a13dc6f385271bc92ad65c68527171d2aae32f867b1ce22e2480d8f4102563e1a4f3c76d06b2197c33d878b1552135c73889e71556266c55849e78cf61b7439d885d10b657ec73d89450192464a4cdcab51336279a73dc65f08d215f436285990862494c10a91929b7f17bc9e243599cf6135c1ac84d52b3619ec73f84b71b7e622c1908b129cff39ec26b835902821354acd8e7d1cfe19ec3b68e8306421b2432d84b69d072c4c25b4e7f9cf6135c1ac84d52b3636fa6e4c661056e1b221acc67b0eda0d6439d8e830f160f7473f494580c2467a1acce83128a39ec26b876d0cf61e2c31683591b923a2473fce7f06753a261ed831f162239f43644dc98672372419b435986b212da741c359160612da1acc3cb1d060bc41ac4e838cf61db436e873b128a3a0c91c833a9d07) (q (ReplayFast.packedGroup 6 0x3f541f798f7046a59d27efc33b21093f560af8fd51fbe2ff48998c050b021794305896511762f6c5f7979116f60f3c0bc834919e23a427efcfd507de057c11e8fdf17f93f5698f8fd531ee487c66c4fd5a63e368a799d82b1c253ab61b48a8e9d3b18f439e4e838e324d7272ac2d51e19393e08497c282bf63dc0af4e4d82125d6a0afc15f17fa057c3ee83e72e46498cc6b93d50ad61a1c74883cb1c861ba494583c117dd057e0af8e458b3e2b5e28a934282bf057c66c83ef0472057c0be853119c622d420489650f2a22ec3ee83e72e46498c1a493d51d2215ac0d781b5239e3d2440582ad05664ba41b981f5032e0354c9e415fa43e057ccd3994e82bf0fbc11c8da30fba0f9cb91926306924f54c6b856b035e06d434383cb1d22390c31687350dd24a2c56b83c103e646d4ca795510232096c3ca837310163a0c0af91cf25d1390e9478a2f1e921912720c7bb151d1ade35b94e89c770f0cc13971f26a244026ffc10d0049300e6eb8dff180535c698282d51ae137fe6218e3b1bfe4c7c6d04e3b9bae300c3758c431fc238ec71fc82907d221842b4925c9c7738ec50aca1532a514d61a485349c77164c1c58ddb1bb2204c4e198971b421e541e783491aba0f041d79327108e38ec28997d29c770b941b74e0f80f213a40994e0d879a4e6a5bed43f16fa3a12375cdd51bae1bac6d04e0b844a4ee2375c6eb1fc2310c2648e0b275a3382705d921170e4c7c6e3c3111bb60f441038dc703c24e84ab196929c0b0fa453246eb9806375c3758e0504a63682702cda118864c7c6ffcddb24b23382375c6eb1b4136f6bd584392a0253a26bdc05527c11bae38a8dd71bb213247998db11baa300c40987d109920e2c3758ce124be35ec5c3823d1372440c6de4d7baa3a374a684c4f5086e4e746664d0783fe08d40c14cf187825f72075d3d10e7a2b5c24586dd01d533362c9807927fd310e2648db0982b156ca3f4b678fca0dfa58ac1e103f52ab635f82572d652a4e0528cca947f06a40ed49e1845a4de238fc25715590f1e1e3871e908f174c2ea83b28e3f089c1928fee8b630f8c11383c7080913262648fe10b622c541e28ccc8b6313247f085b10e3e59d4684925f1c151c7e2648fe10b6233548cd85eb2d6e1c7c67892d72a8615ac07992cd0c2a2e1c27d8e0d1c1e4994409884732de35ea423cda51fca381238fc4c91fc264dc67044c99fc227847f085b119aa466cb3a85eb2d6e1c7cad985a1170e185427d84c9193a328464f8ca31912324442388130fa203dc51f44c9970e3a747058e0f1c1a07846d284c91c091c7e7f085b119aa466cb3a85eb2d6e1c7c5e78c9d1942327c6518c890b261a543e88847287e275448a87f718ea1e54a3548478e3a1c8cb148c908e3f3f842d896751bae368460181e11fc216c466a919b0bd65adca8a92cd0c2a2e1c27d871f1c7e391472184c91c751c7e5c383d907764a2c1a483ff27aa45941b6817907a6371a2d8c5b11b411c0e763877f1d5a12247ea45b19fc216c42899515268516ce2548f9a8b6316c47f083c5077e17ac41188470e0617f46d083d9077e208c9b1928b0ba20b622d8cfe104662e1c11885eb0e2a1c7c2d88bcf188632746508c9f2472167c8818be72826328c6448c9109c6204c39180f732ae2a4c51f45b18e3e3f841198b87045608c42d88c311a0e39548818be71c7e39341e98da502f2290a2d8cfe10456338438f8fe116ce08c460a81e104662e1c2f5819d0b62382c8818be72826138c6ed8dff0b6638122d8c19d04662e1c91c83dd1052218488185690f9a3904ac285910b62393a5b3c71f1fc208c460181e104662e1c2f5819d16ce375c8818be7282636f47f88dc696cf47dc6ed471f9b423f841158ce107de08c41ec95151baa2d9c38f44c989de13225b3c231180606742c98233170e440c9a1958529fe4a245b38dbd09c652046e34ff189c616ca591c0f316453a761dd83d91d393fbe1ef83fe9d5b1e0c2598ead09713f963918a3e9fc31c546e94c9b84665272621cc9b0456310a7efd4910bae3cd25f9c5e117e534c60528d309e2b3c545f94fd78b86174c25a4fd589161d0a7e9c5170e226234ad487829fa30284b3e4fcb84be44ba7e1c7d12f653d763688f5c8e2b1c546324fa38442497a38ac7151f451c0638097789f4736842f08fa31f860d246708dd71bb207bc99e83e5276a26549ea87eb12ca460c92892251ab93f0e1298ce09f4751cc67047158e2a3e8a7d3c6610cd6202a7d1cda11b623e8c98f8fa09f470f146ae4fa19bb663d46ec4f738476404a74cc4e100111c5638a968f19c23dcc6d083d931ae06ac9098349115e54541dd93d5267209541d7837f1d323b048fd87e5045a3e844f9897502f2073c1dd86051bae162ca6e80d51aba0b5432282610e2e0dbc183865d0cd20c9c23d97cc9f432e1c1ec83bb06920ebc6ba936323f217547d084e11bb6375c6ea899512c6045c9bb8a971b8d3e8603195949ee736847b0c3d91e6306ac9314ec38a1e5c0238acf3118c91c4e41185f306920f0c3dd94b731521c541b787131d853d7633988e09e633cc46018da10c0a3d747b088b512c6259493692511ee606cc92f933d047a05140848147262e37646eb8ddb1b8e3a14a1f94630de21c743bf8dd49ee7181411c8db119c237640c18dd69ec336841298f310c0a) (ReplayFast.packedGroup 6 0x1a3c8ec876120d2090433c8d7a8caf17ec3c483ef047a404c1f7823d06920f0432b8bee8f1317ec010878907de08f48098fd10782331a3c4cda507de08f42f28d710f2a4d848788b7f1fea368a314c65f0d9117ee3c495b30c5200846f787d90bf521d60da912f236a49123ecc3d12f6a302a2fdc7890bf6547467486298f1256cc2fd80210f122c1408d85e50a461f642fc88130c5222cc0f083d131d660ac50e8a1b073a274c4ec88bb24a2228c91181f91d0a02e436a8205040605fc0bd84c3034621d2459d51d19c914e696085388c5318a41e8923d139e60ac3ca830d17de5c345f24629aa3a2f6c3148ff1196a0e1c1fc88b3122e06642af926d24c60f3c9fc46299026547452a859f0c0a17ac28a86290de2071419083c104ae03b418347d98bf600843c487d9117a303438fc1e10bca05f42c381f90e3e34b245ec021181a653c3ca834923da359a3ecd51d19d518a62c3817d0fc2179441c917513961e544608955145e202c0fa88411e1a035420b86288e3f22f41c397808cef196c9744629891612d22fdcda90f120fbc2fd86292c86273cbda8da5061a346c5fe871f1aa918a62cf983919b117ee01086292b6600846d285fb183918a62cf983919ed17ee0f085fb00421794291817d0b0e653cbda819d03f21e543cd87a315ca2b8445c88bd117e230c9638951133e27349c581c11082205c1f8838700da105c69a93c71c061124226844f12b21d8433b87d90c511e26010878892072f841c38cc08f13240c3c48fd9201a0f44bda8eb121de63d44b288bb16f6302c0bc834920113ac66f08c051d6248f2806c9030f123f641a48de3243e43bc4b288bb16f605e460690098fc2169c0d583812952637451a963e9fb30fbc1f68dab07a242bc1e08d5f31ea35927e8cfd107a25ed460b98f518353f467e8921f18393f46b7e97b5186d1e26481878919b21f8497981ab1ce20d2432e8795070228d47e894a902f226ac671478992060fbc11c901319b20d245ed8657a01a40243f0853102fa0e1c7ec959906d20d94814880726c23fb43c4838106861a0445b827911a20acc32b8f40920751cc81685a721f6069cc7682212d425924080810933ba076c0048141261a404c319863b048e0f0436489029ae317946b89031139616e4815502da05a179481b81f902fa2ff281bc8bb12ca43bc6d150318bca26f46b88c1b183a272c908502d9b4a16e42f2902d206216e42db85e51b46367c2a68daaa06339342b38577101140b63ca8d71139640ae41b8e130812306a6b8d2a312aa43bc5878c16942f285c6f2471f8b4208bc38f4a17861a34a2384c7172be90de63d983cd103a0de4b7b870f0e12170450b92871ae26072813c5690af66372690d71f1a411ece3d98684a04b5ddc6f2501d8c561ad4b594905920a42ba800cb8d061634a27ffc18f31d13fee03c84e91ee1008698f80209d3b51c474e8a4a9fef17ac27d93c49e0706cc98b40218042369a74ec7e7224d3a6e2d4823d028a0dca6b7c7e907d6559a5ccc23d0b512b661e098d494970fa48824373a8e20fa42bd943882bf0fa40f783b88043057c1b98020942f41b446a451d802a0694a72437394160dcc0ff87dd1da2531428e87650eda0de449b82470496285c1e08f02942f0c047814a0b8c0259fcaf4893686e7169c3ee86a527321efc3d783728f974e4474d43738fba1474a38872b06f22954322402182be33440af837300421e540ff851d0e561cbc1bc928f329e282a010c1ff0a621a141bc80211add0de620a8b9886e70de40af4021849a003c0108247032e0dca1bcc51d0e6600243ee83ef28e208e4397872b263e0de44038a5b251d0de63ee92710a3a1ccc004872f0e564c7ca3886b10d7e1db4b278379251e2b621bcc017001e091c52580ad142d057e0af86b702be1f2c1bc445f88be463231bc6371d393fc61868cb49d2f65fc74b47cb8b4e1f74406868f0f961f74c0e9907079e0c4438e83f5123a267c3b08ead89c64d0a3e5d21316fe1f742d3880d0f962a3c117993530e214242e185c510be48b47e881d31d5a0d8c89383b686f3057c1bc86b690cf4ae4a5843799fe20de40af98f710cd3fd61e78f1490cf484c5bf84f70622484c41485810bca182c4b4899f0b4e1f7478a83cf10ca1c743b0868f10161efc3d78cd910ce0f2c55094e91b3d3fc60af92131b451cde41486010ae215e40d48025236a0b4c24680e90bb20edc18280d306a21c1c38b84a5022a191439b84d89fcb47ec8c1437986f2057c35bd2131b490de60af8fe50b021794305896f12421f7498f882912d2267c2d38ff1101a1e543df87af245a26ac7e8817903b20de435b974d1aa93fc690985810bca182c4b4899f12de24844b288bb0b4e1f7440586851fe21ade68d830d07961a3c3ee83f515420f3c432871d0ec213c42758d9d0d6e367a7f8c7dd0b4e202c3479213013e1b0c34287dd1fe20fd41e788650e3a1d842788d9c9fe30f2c1848d55078247b412b824d06ee5f8c0bc82d52e3607d27f7ce9707013f960af85a70fba20243df880d1fca20a49168fd11fde1f74a3783cf263e216c70983f51232169c404879511ba05e40ec81992d06338a7f7c7dd303a20a42d388090f5e1efc30083092df6357c1e58ab1314a5a941e094e906f23bd48c64fe58b4e66c4558934a9fab4e9407f415f82be)))) (q (q (ReplayFast.packedGroup 6 0x1b4496e4851a1de259492886a31176258c93685e502fa643420488410f2a47b49b7885310a21f5c3ea89231d0a33a2491c40b0da2293c470490f879e0f449318ce92fda3caa460c1e5069216042f290ef12ca1a8c460871f87821c7a460cc0d243e335a0f2c60503c922fe45f8bdf247a30d245fcb0f129a254408b89c72a0e265c68648bdaf6a3012459c3d119c521c6011806f10bb334442e8cf31e66305a42ec3d119e5147ea618d0f2c4a147a29bd6fd0a3f343c72e982b186d01be011806f0a3e4ad43dd882303de0f0c9c3884311aa1dc476e89228a3f01bc0118537034e08949b885c50432521c28f85a710ba529402c8ebf297e0da48094537a8e614da2a7c09b2add14de29b806f004600846d588711b461604877896312ca25bc9369251114236a44cb879511662dfcb5081a70b4e0f2c68d8aa10616153c1e7943901e604340858025031e52a4bdc809d09e63672459c8132d42069c2d386bf1ffe202c2bb87cd25ea213c1e7871d287260041e589491bfd21c62d38da3116636a48778967273a1d14438868f0d7a2dfc68d8d9f1b3a01ec9d248b38b4e1d1435f8da910e343bc4b2925112c649b440989971d0a1e543cd880b0f9a213c3688aa3153e367c39388e090730f2c012463386462ab229bc02300de14dc00485a70a624d2ccef8633001e10c4c468a8280df008c668802325f201ba392c84125c220e2037c023004251cc6d494731b5621c46b88bfd0f4651cc2f2817d0b0e1f64b9a896312ca25bc9bb88bb0d4649449a381f510823a142db840b082e1bc406a8745153e2dfc03784b7131a13f428786f91b3e3674392968a90e351cc5fe94731b52161c0be85e50fb25cd44b288bb0d4649440fa88411d0a035442bc4170de22fc23ecd4731b451c869de84088bf70fbc06bcad70469008e01192df01ad14de08498ec8047008c6ee80d70a6e339490f8c0726b6369229bc0d704a63692011c3ef0e42008406b802326b60fb41e18537105e1f6441a85fb0476403a2fdc1b9023617ea41ac3ef2c8633622fdc5fb19b11f661f783ed1cf11c8606b87bb0e27094c2a6d8a91aa914de06b802326b6368a011c71301ae15340118021181a0f0c3dd882f0bca2f6c5048a0d03c25c5493f926117fa206c40c872106924cdc29b4713980a008e06b854d00421f642988023106a487c52a871319b120de37a8380906b05f42f289bf19c51f666f1921f19d5153606b82530a9a0fbc11e80d707861eecb9883ef1ffa3a4c19c454d81ae094c5fe802101ae094c3ec817d0bca368c877896511761a8c9b781f903ea21042db80d5082e15341b28d9e8fb3094c6d541e583ca30723c4c179244d17ee87789651176258c08b85810bca07841e897f90ab207ec4ad927929ce02d418681a3072a03fc44a890e86cb17cc95641e59c2a487c67b40d783ca379c2fd80d706ca07945c783110b3e17f41f78789067636a43f081ab06920e0476986f48f13167c2fe9953078236a43f081ab2cfe57a41a48fff070247b4138826f0f7e4a3c8da97088a6717ac299471f84ae47b4379d37d06d9172627d930683cb00842fd80d703ca37a45c586051b4a0d242e4923d139e1e541858d2723da07122e4c1e519ca152ea398da483cb0d9406b85fb03ca152c18889cf1026167c2e48cd90356498c1e792150e3a1c8c66f8cc52abe62641e0878b2109152e5bf93ad06922d5c91e89cf0f2a0c345b091ed16dd07961b280d70b3e17f430285fb0bca152c0d586f306221f841f7834924c60e041e781c50782079419d8ecf0deb15f48fd944e8de717ec0108b908b930c442cf920910ae069c11283cf01e6076c1fa806d123a2274c53813286cb00842fd80d70b920d9460585fb01ae172401083651bde05f42f29473137e33a21b2c3650de6301c2f2817d137e51cc67246f38de62cac18889cf28e62f6a379c7e10b3e17940be858728da14e21b2cde9181a05f45c8831101b20d940f1879528e60d248f6871f1985078e2f281e286cb2e44188817d01b20fbca398349046a0ce47fc8ffd1f9a0da41b290051fd21e6c3d18343116e234412845c98b9236a232bc38700ee4dacb8945c99b4a17ec2f285310a962dfc1888bfd02fa161c06c85391aaa346c3ca83c104ae0ddc2e4803d00964f1cce68d9c8a9700846d541e584ae0f041fa891924a207940bc837706da1e541d08835106e1bc42dc830501aa4a9a0f2c2570782494445d88dd26de07d43ca883901aa47b437883a10609078e4de93f1161d03661c3807731fd01be43d88c303f207d40f281e301b221c40cf806f0381035e2fd83ef0cae169c06b87e125e606ac1a493b5070208ec74b4537a1de259435185810a6d035e32b80210bf6035c6d4453793565fa429b40d781ae36941f7854b0476404c1e086f30622273c66346f3972e63d45ac454b9026169c2f283ef034e2dfc1888da30b0243bc78a84f70a96258c4b2896f079e1bd49369251114250e44cb80f30f2a1e6cbdc9399100e05e43e687db2806519c2058721181e1bcc1e08d548de74214bba9075067635540118e5481af37a499280d70782359a06bc3ef0476069c2d385e51bc61604877896512de25a445d86a324a222844cf8b9106223c5427b9085079e299407997b9026604c40bc80d901ae23749b781f90a6e1e543cd87a31072078c20588070de6) (q (ReplayFast.packedGroup 6 0x14fc69881d90a9e46323d2c52915fe17bc37bd11f3135131e21985e10c1a258c26389648b6f1f7c962911f282d131e9bb84c70a9314a42db84810dee1762237d335105a447c962979e885310a42a440d9914a00847f080d908de51cc5fe47a38b8a077cbc241c78fc2480a06cc02101b21f647f0836928e636a4a3988b512de24844b2925112c649b42c68fe10b3214a43018e850de21e8cb6c87a51b4a346c1c392a1038e2a841e583cf033250e40828101267e63f20e3c8b512de24844b392c70b1a071c1fc8d1b00fa0a941458d9d1aaa1af41e090668f4b5cb468d47a3902651cc3e085990f0e1e8c35f832f10161f3497a884f079e1c74a1c90f1028e1df23d1cda5240a15dc3e68e4d28ce1c8c6cf47878af6481236fd8f71bb517e60c5817688df069c110819325090e5626d800886d3180c0f788230f710366c7b94731b5502e636f871a80470f44c7589cf023e0c441d88a4c804302e4ca983c50f96008401183d103c203640dc87d70bf21794291881331d647c491e89cf023e1e8c188830b149a0e54463890924a2228c4b88bfb1f69008e01180b901b20da49d68ce681b303642378023181111be01083d103c21f5c2f2817d1b020674a83982b118e232445d86a3258e0824420923b0caa106c49589a90f4a1e1c3ea990281b3008c06c836904a6339a06cc02319ce0da401183e51bd6008c60487d70236008c0be81e30f2a212c06c885b07824a2c16a82d308de34a242dd95301711f5e01187d7171a56cc05c47d78042008c3eb83d12f6a3022425d0012e1a358a3ebc023171a02e40118da72a3a339a377c5c5259509ce2ea91b50dde09cc32247cb804637aa247c503091e56b4b8f46f38de60dba3e2c34925160decb66825505aa47ecade472585aa0b4c322802504e71fac139455986924a2c993837b2d9a095416a91fb1c75103e3e28a2a8173008401185e506d202e42c090ef12ca1a8c20785590692094c358895b0e4a40022acc0210172008c3e586b10bca046c87789651176258c08b8ce703c21564a738b7b03f602d40d181a102fe2ae455e886b1126130c07f440f80460fbc20787cb0476404c1e08d628f970da401180b921de259435185810bca0d241f2933d276a4f543f591830e4b1c7c6b1440f804602e4010840f0dff339cc7a8dea8d630f44673440f817200841b490ef12ca22ec0118fa324be4cf40a38139081e16e440993471871103e877896524a21a8c01185e518121c946f543698046369a05cc0231bbd01c60f783c1244a3f7a010c023004237b2037d941129d008e0118cd1004601c437f806f06d2103c05c4537831e097c1b6440f87de01fcaf487d70356169c3f0834907021bd4738879503c2179420790ef10ba26ac4b28179117605bc0fd440f9ce21e5491e840e81731bfc011806f00e20da41e881e10d62179405c85371c261604877895b1736258c4b2884b0ab114dec7a8da281730f440f086b10e8a17941f7811b0172103c2c090ef24f2256c56d8add12c625944b381170ab222ec9ce94e716f607ec0cc81a3034205e40bf80b50a6e52a42e5886b1a6601b4700889305463f52207c6b11bc102e61e881e10bf2179429198f5247a204c3d198eb15a62b541ce89d313b222ec92888a3244607e47da80b90daa29340bf817b0df2130c207898686d333641f7807f2bd21f5c2d381ab0fc20d241c086f51ce20da411d87ca86d301fc1f795e90fae169c0d587e106920e0437a8e7120120da477a48518e22145c1948a6b311a1df435e88e88dff01c4037802300422144358c8230f76216c95a83c326ea1ac49c388430b8a1bfc3b888d51dba4b12428ccd11b5606ac3f08349070201fcaf48ceb0b4e0fbc3eb86f510a237ba42ec5810356498c1e785e512b521460d59263079e378c0f085e50b025cd4bc8896511762dec0fd817902dd1f5e0d587e106920e04b50967f0b4e1afc7ff826f04e214dc40591b5004a390c1b487bf05ae44823cdd2c52bd514de2d398dd04764a1228fc23b2015079637a838280e3008c97c802300de008428f81e50a6e01c44288bdb0fc243bc4b392c702fa10243ca93c30f36240c6818cc100fa06fa3cdc5e521de25943518841081610240be92511176258c93685810e8a204c7da879b03ea1bc406a885d079e4a8497a8853070e1f5c3688a4911c121763f084090f2a4f0c2f290ef12ca1a8c420841702fa259c9638871070e2fc442e48719b0e0664931485d96a632e49318199247501c68778967258e259445d85e5121e2f7452c8a5d196e05f41c380708a6f0084011806f0a3e079429b8cd10fc221741e88c0530564a641c38d4e90bb0fbc11c85311a1a2f7c65d817d03c60e1c7e787952b324f0c68095a700fa3ce229bc021004601bc28f885d03cb0794668853710e2487c606487197c6330c1c38d87317e06641e792628a6f17946a88d0f186e0e1c0f0817d0b0e66820f2c1e510e2334429b487199a2343a428d8f5321a302a28fc021004601bc28f8871116643bc4b2925104fe1d142f288509167530c45988bf0f2a5c3445e8cce90e30084011806f0a3e21c44878cd890e30084011806f10e2147e460851f1b55243ec7a990d183521461a4890f10a2248cc7a8c0a924743bc4b2925112c649b42c085e517c2280c500927925ea204c9088fb50f361e8c1ca87d710a6) (ReplayFast.packedGroup 6 0x56ac6e68b8d0a5224cc4a188990b5e03ac7078dc3255e4f243e487b506920772075cb8d061240046b1871101d516be6e6871d0dce132c3a193c91b8503ae3be8ec30d1e370c2c8807926cd008e06c80d71bd6179c55d8abf032216541f78ce703c217ec6f2802301d62e3481297230e3a16bc6e697f709de252c48b889711725c4c09981f902f206f460481ab2f7116be41485950a52557c11a92190cae16ba075c0d70322165406c85fb00462aec55f80ea804703646f585e7157a2ae46f680230be117ee8f08190819b1fa441480cd226117c60c880d915ae40944e78bbc8b5f134c22091b481d720a40f883e70a2a17a498b81b51d220d24b9183e727aa09c407541f18a2a17a4294848909a65c0c0f885472ea246d2267c1b30fd20fac79a94850bae209c267821e8a9f0f041b6439d86924ed20e3c5e711764944940985081af03640108dd7038e06442ca80d907de0e742a78ded01ae48722a7c39d01b24efc6f6439d8322165492e8253073a064406c99530a9e4094bca8a16873b05e4a2941c781b2071c0c893730b2a497406c8191073a1ac41fa89171bca339cbfc81e127425a4cab18dcc8a9f036435888cd19cd0e7681290c1142d062e287818b3195071e98f8dec8317123490084210a1e062c8df419183220e748fa85af01b2153c37f81c68b5f03646f685fb0321153e03f819101b200840d385af109a0e742cd81930be2153c1e0853f07ca0d243e5837b06da076415590008be3166c0f781a72d4208847d1927b28423fac3f687bc8b5f03642d78ded07d2153c1e090ae8b5f03646f68191034e0f3ca1c821b03de01fc06c8829316e0e742cd81930a9e2b6416a8abf0bde14a40668e632ea5153e06c8d62873b03640108dd68323036460481910b5e03643d2990d19cd06462d787a50042036460181910e8a2c6458b8d0b033a0f44a7388cf13b60e7472d85f10a9d16be2d787a28f4b0364604853f0366180c01080d9180614a41f7925f07ca07bc99e823d01e604240a38145038e1e942f888230f621764c5b8481116a258c9bb80090a5203646e695b11b86165c9e487c328ad1e9645a896524a216bc0c880d906920ee46f686f101b23a146f543b99d8e1dfc3a186e9105a0ee22a7c7c72ee511be1f4882903de62dc57b83c115b2141416982d5069e0d44aa898b7058a1ad47644369a60a4ada0c8c0d91bca11bc3d281910a7e071c3d180d90d6217842a783692eed153e35883f5136a339a1b4c02101b21bac2cd8a17013e0da467341918f4a11bc29f81c70f464cf407980d900421bac7d19025034e166c0c88b8d09ee1e9a0c8d33d01e60f9406c81910316635c55f8b8d17e6258c6b183c52ae2153a3e5c59b037214a40c9834927aa07648fd88ef2c7e0abc7ed903d20ee00d445547bd957600923dcc413082a3a623d3cbf312de2284bdc47a588de17ee909853e88df11bc2d781c701b217ec673990d1bd916be98f853e88df0fbc237823d01b2409480392ff067111be237802101b25a64375446f88de071c2d785fa8f4703646f645fb81b230222d7c0d9116a258c6d3933d01e604246f28ded0a9f37ac6e684eb293114fe06c8da688df03646d381b3290a0fac79a85d7104e087c084873d0d0e35ba0e3cddf01b3071c66880d8876306d4137838083bb447c0ee864481b3071c1d885e931ce03640e383b107de17a42cf80d722590ec60e380d900420ec42378dd50b3e49542fd8ce1263e63cc6e38b86876300846ec8021038e11bc06c83b119c2179c2a785fd2bd259fc0d587e10b3e16bc29f8b0d1616395c91e80230f2a2e1c95f8349045e43047f7453f8bfa57a4b3f85af0bce0784302853f1b8e0fd45c38919045e22ec9c0927c8a9f17f4af4967f079e0f4441d8dda87633384302931f293e37642a781e1161a2c2c6188e5707624e9a2a7c53f139e5a0c0ce8c328a7f0c346ed8d23038a627491e446f804236820e3c1c7004211bc862871488df00840e390c51ba5071e01081c72b3a3f820e3c02108de071c29f8da288df036401081c70a9e11ba3c3c0090a163b7236fc5171b19195e0c8842e8a9f43145ee85e10f82166445a896511761e8c862807f240a1f7c3ed8a5f14b61e9229fcbfd0f82166445a896511764a5c5bd44c792de24841fc8ff119c911be06c8ce286d3253c0bc8b7b241a22ec2a88f44838f1c5470440d9804203640e3846f0bd24dc466883688037006c87a436988de51cc5fe87c123a205e4a3984c7334a17a429481ef0b3e180c6d2865715420da468d44c7a8e62dfa1b4caff0b6e202cbf886ad0f261e920e3c021038e0da47f041c780423f84ace80d907de08f492f8da901b20fbc11e925f038e00842638fe117fa497c54f8aa30f4e0f3c3c390f0898f3f84ace83ef047a497c6d1446fa8e636821a9c76f2179071e01086df06d2008406c86df038e63dc1a987b901e6153c0d385990a5207bc301846f0fc20f94ccd97830a7d11be2cc852915ce386c5718aff0bde11bc2db8e070afa13b426347b9a67a36aa2a7c1a70b3214a40f78603173a27e44fd87e107ca14fe9da838306aa47ec3d24353b1ee14a40f7860307de08f492f8ae715c62bfc2f785b72409071e36f98f70b3214a40f7860307de2c7c58e8e150fc206cc92f83e5267a15f411e8065276a0e0c1a991fb0dea071c3de911f019a))) (q (ReplayFast.packedGroup 6 0x368466c98c9079e48220dfc5e70046006c06c8c030b0a0df43cf872b071214e45fe8be502f20d246788bee822b302cca88022816302c45e88da90163008c0df83ef0392648421780b1022a060c0ff983116fd07260df842f0162212c08ac02307de1fb442040b18162045498f8da8822b37bc058c1f5085e07240588311263e14046d240b1a63e0fbc08d80231a0e1e7c0ff860515420f2c2808da510ba346c05881151b3e03dc0e283c11f8114061f7811b004621ac68341c9885e07d401181e11b5616143cf8a8b02f20d240e4830b1ace5f6c2a741c987de046c0118d0703c236ac1a485a10b0a1e7c5458179129e01b40d58501071234b4b908dc524ba4d0cac28de909c63744a0d81c88a030fe40cf9749122d07d621781f5037e140231ec20d27c91406674811b1c7e4c6498f8e0b18362b6c0cd41bf885e07d442581bf24263362058c5eb0046168408d85e50bfa13ec24488711b3a14046de91070d5e1aec296863d0fc6494c97580b1236921c63cf869509ea4f7420b84b30de22722435c5a124b906fe011879f037d21761c489bb2e2d216e38084b290974c7c3958bfc83eb37bc425842f00461e7c67581bf8b42069c11290292722404a0cfc9bb0ff5066e011838b02fa17942c2923107f2157c0cd819f1232246c9a088bb0d464b1c96887a103ea1bfc0df844f1511212e2178def10831cac606442f81b2006c217483b82d63762416c7230ec226649bb926d28791fb6c908b9080375a6400d47db9ad60ed23ecd0251b6d1f5e33c87288fab0a14c5144919dba12423dfc7bf1e91103e1e6840e8dc3191c37047c387de2aaa385c7e10e150df61be80228f7b02d451047b18e9a59023d3d8e500451e96149984482bf20a40af435980560d623c9c82b0f251e8e09b8a328e5f04fc6be472bad92008a37fc5e510811ac60168b208caf1934c1045fb899231fa2f8c59b0cad12364ca802281b31fbc06c42458e5e1cac39980090c8907e60a4931a82d7204c2f3802307a24fec4e9848d03c21f4487c89cf13b2488c102811f117607e401780b5320605acc64824481f703ec56f45afaeea5b1a2a4c62b217d13560659978891b179cc7540c38aea030a22dc3bb306511561ec9868804328e40104347851e0d1a229c67309a910de274995687eb2de4011401b803655920f8c82b2e9d07760ee87eb185d03360f9848d25d501c608f8f2c803747842ca8023003608bc11281f100e2033472f8bbb1a220f440c983f5129e36921facf13082e45ac271859500da119c72495850b1e394421a93ed08a9033603881f10036089467280cd1bd101c60f880711b4907c61fa8da907ea008c0f8916b09c6006c112822f0bd216540d58b8f062210dc0f0934503261e5478981d9082e01b4233958508b6081c71e834908a5116e72585491ca5072607b81c8886f06ac8b584e3004617a42ca8d17268a064c3ca8f1303b2105c2338d032b0a400c21b8d0487eb07c48b5801b044a17a41fa93450f2a116c0668daa88b714342f3802319ee33bc3e888130d2a163c9d543f5804607c48b584e3003608942f4859503564d140c987951e26076420b806d08ce0fd40f080cd08b5152607b90030391116e1a48dc508a71a542c7900308b6232489a9221136e1fda1fac5e9268a1e540c98f13082e179c0118cdd2006271c9088cea80e3006c1f7807083e3006c1f7807103e2064c78984170bd24d143ca8311004648046ce869509ea534448d899d07ea079c3b041f180360fbc038822f16fd01c6112822f3061006e1f781f1023608d400d80711bce01c42ca80232b0a302c1c5873f1e1e42b2038c453180e3694011838b07de179c881916b09c6046c30283e5267a03cc2a483f912322474928889d00e204cc03c8d7e8a930d24011859307160c2c6f48d27038a5c2c4e1445380461654ac2910322d6138c18884530a9230446098c1d0d2a1c8c8b494628a93071c29fc5952b0a0024267c1ef0bd217f429483e50692635c9da87eb0fca0772229c31100460fbc2f385952b0a440c8b584e3023617a41c583f9122e246448d926d24a2114c2678e0328c637f2267c3e5267a01c40798d79293236120f8c3ef003607c426782348a6b1d5486144cf8046165488195850a6a2ce45dd8bb9177e2edc1c584ce8a6b2e2c01191030b2a56140f7916b09c617a42fe853516662cec59887230fa2204ca318435291215244e9453580460e2cba38b6e899f133c21b41f18b2a2b5a00dc3ef03e2006c11a41f184524c7c6d28829119636a45fe80230716164c66c81e1033a2bcc550817903e23c4c8e892011b3e105c3ca8d9d0d2a139c21a9136899f17a42ca84e708a510be60185a124ba1baa1adc35b06ba474200dc1ef0bd214a441483e9266a006c2fe85e90a5207bc41485d9091612341f498b72a66165406b93fd004a50e403291312b22071e3e4973883230d3c9f44023804614fa075cb770d89035e0ca842e819b179c0f083d1247a204c3ca91d102f2482a011c0d90042375c0c885e90b2a17f406c80230366269c06b93ad03de4cf40668c091bca2e346f6861322065614c6c8dc3307e373403c87231eed035e06c81910046269c0d980d71bd6179c2f485950bfa133c28988ff1bda08944098c0907ca07bc99e80f301d649440e38fb501aa1bc425c8d630ba614d2075cabf1576) (q (ReplayFast.packedGroup 6 0x49b4011808903360b5c3898551079e20d41e58a5519ca06ac1a493d52d9a09bc7ff91b526c633a4be38e85287e1e7c3a587cb19c11546389819b05ae0d0424689650d46008c2f0858b0112507c67491f5198a338438f834919b1131e89c8257078620a4b5087370e5662a42638363236a02440e944c7904617ccc54933506c65a7a16bc3410046178404482d70fa232d4b948ce485af02240cd85ad0112008c5078341098e12320e4c713033607241a0848d12ca49444b1926d0046022400d83ef2d4215440d583490b720f3cc6b93d52d9a0dfc1e5826f04e23ffc2ac91b5004a4d8c67483f11d0a50fc35a86310de21c7488f82d72ff916e61a0848d12ca1a8c01185e10b1602240cd941f0b721e1c662432f865e0aa415a823b2cc91e1e1a483c32b26609c8fa81ab2d42095c191871f0a6e4e545348a670e4916e60448ce88ab30cbc157823b03b507d61e096dc839301fc044819b0e261fb40d5834903920f3c9ea980104aa5b341e591fb2c7e33140ec83c10ab2064c0fa8ce887ef066c1a4840f0e1e008c1a0848d12c649b442a871d284e16e40d596a112de24844b3891512ca22ec2f0858b011254441fb8795061228bc1b8836f02f2063c12381f701aa52dc18185c105a61c9400c841300121e1caf741c980460d04246896f124202240e483f28fdb1c4c1a0848d12de24840118089106a283c1f947138112066c2a885ada42633aa2a8c08919b1130e26181e1091a258c08b8203034606844b288bb0bc20fd40fd8f15005e02d4c77448f8a1626940b19771295901be2cd806f26550ee60ec81990af6526ca7343418682006c6af437d878617cc386848912225eec880848f28b50d062a883b906fa0d04bca87ec8683022400d83ef04765df400d83ef0681154601185510712006c692455187720df43f6802307a207843e8801b24b60fccb57976f12f216b440d8819122e24642a881a1034605e43ca94eb2d5222eca6781fb0c9219cc01780b529c61c4a3f6c16b00363782389cad313d50df600d808919c50d0611d8023166a338a044c19b06fa02241a043f196fa008a044c82d0046022441d83f1034e0f3ca1c83cb30020e24246896524a21784301884106924f541bf80630fd609e438987ed10265aac3e58d5c908336a440997c72d561e542178da09077008c0448389283e1c4c416c253078a3552389c3cb1aca2b0c69587ed1b510226011848d12ce24542c595110fa21ffc324896524a2258c9368713105a0f3c10d89e913ca2dfc1298349171e427ca1f8e850f2e0d0c33986d101111c4e41d8023091a259c48a858b2a221e541888713004612344b389150b1654443e887ff12ca49444b1926d214e0f045408a85108235922a6c54d1b512106a1f8e850f2e3d7241dd349091920b693b848c86830d040cd47e38012042475d8b06869706241a593e88683008c3f183890682006c0e283cb156234943f6c1a72d420d241e083e52d9a0dec1d78fff2d811f8eba381c48e570f34290972106c62122357cfeb27950f5e3d180c122a60af21bec3b903360df498f933d07ca12344b280230bc2162c0d3860304a60d24b66825527aa47ec8c18d6706921a8cb868cf10e3e1e540bc819311ba39621bec3b9033636ac1eb83ef3156006c70280230bc21abca3887cd03de20a41f498b7315627b46d28b712e522b645b182d305aa0df2357c01b07de51c42b48a4b0e3a62ac70280f3034e12344b4899f12de2284490802301b2369418884f72e265ee43b0817903261fd44d586ea87af0f5cc558b7e8c4f0c8cb5243d7ad4207bc41483e9316e408c0ff8d5507962b641e082d307ae0c241858d1b2afa5a921ebc48d12de248401185e10b16256c3d383f907ae346c489832304ae455c436905914ae40e2280c257057d10be2cd957887730d0498f801b1bc50df641483e92d42069c43194710ad21f9c7ff8dff0e790d0600d8da283372fbc5fe842f00460d043e883b9033612344b286a30bc25ca42c580d90a022f94b4c834906f910be1a083b9033612344b1842f17fa4cf407981091802153e3918f508773006c1f783b90472008cb828bda8a032f6c0b58c0a877307bc1a0884d03361784246896524a210bc5fe83e524be4cf40848145028e301c1a49363181663c41dc442f80360fbc11e925f17f90df638f8c0286835d0c60641bf865203b4b9b419b8036301208ac37328e2292c56c81090fce0b5439e40f59c0a4bc426681b10e6611a200dc01b32a502c634a882c80370f14058819b02d6008c1f780f532420f4400d80d9022a300a07ac0b103360f44011837d0bca05acca980f5071216140df83491a561c7c4a693112d521c740799899068103d6058819b02d62e3c058819b06fa17940df816b00461f44ca9834915822b1407a8627085e33c43ca817926810df600d80b11076066a07ac3d103c2008c90b913b227a0fdc0d081a30f321e8448b891924da4c44b5488bb284e19cc07a820910364f820dfc0b1033605ac6d4419b833606fcb998ce88337066c0df8ce90452497c6d4419b8036036460185e5037e008c05887d106fa2e3c5608c0b02fa0e2c9a08795033610be313970d32a50df60df8da883eb008c670837d03930e2465a41bf816206fc0e493ad0bce008c00d8ce10b0a0df43cf8349071214e465a817919e233120e4c01b0046) (ReplayFast.packedGroup 6 0x1b848644787a3063f0239bc0330aa6457c072473182565742395c14301551c9e225841a8e2741d405b960c8e1f412c11f8295852a429a382c2ab2c3d1bbe33d82b912d5172e22585ca8d2703948b0987c8b97192cae845b98c8e5782246c0b7016a123483a45adab4642f22acc1392025155e0ab90128aa3130464a454d88ce42d229bc29d214d147e14d90a68a370bcc83444c79eda412c78482850cb64ba483444c3967e2f0c03c8c5089230cec1fe996e891f43243ad8fc0859742d435890bc81b702d408e80da859345fc1a2911305920b2c7e080050c461b6413690c92bb241a2246d5cb1f81103e268912687ef567c83443f5850a34621f9cc5f06222d0a1f8d64b18dd0f365978c1f00f62fa21dccb4301ee318a1bec23f20950de6b10906886e30ac48344341a14e412cc5a829b2c423db2197d1672c1909be01d9496831717c40c5425da41e504212dc0d51645080e00d8dae83f7035420b89ac8393268439194f3152e157c4a389d728cd070e0e18b6500fa2e7a0e1c07900ee34da0cdcdb50e4636ba0c2d11f0fb505fe1de8bf482df006c6d8416b803636e20b3c7e506aa4ed207cc01b1b69036600d8db680ff179c9844023803636ea010cbff0037008c00d802103720fbc03f82392ad501fe07c807f01b203ee7818d5481b312344b7892112ce24544b292510bc201fc01080230716359c3e896a71aaa094c6b283f91f6a03643aa8d6081f301fc0e240d9804600841c5848d12de24841fc830912ce24544b2925112c649b43e883f10d1e5a9a044c259203901fe010802307826752010c19b01f2484c6aa8341091a07240cd80f924262a8401087b3078601fc1e589651176095c044809f06420b1c15e86810e0a0c1c18080d505aa3484af8408981b2066c01183410b16178424689650d4603ec03f851f01f20084044801b07de08ec9098da516fe13dc55083c30796131c80840fb81f200841e1979a81f300841e1819b23ea5a8403f83cb068212344b18117039207844b286a3004617842c58089003603640b581ab0692488407c86eb0a3e1bcc2a8824704ba096c1e78a4d01e649b46b08d672a1e53ac6ad871d09fe124207cc1c9004205ac0f08341033601fc0d5848d12c6045c1a4922104de0f0cac9982723ea259435188bb004617842c5808900360fbc6b38a8515022a0c6ae83d1258653acb5486f30406206c40c80f3065e06840d1816f013e123c6ad80f90e4e05fc3ca87a125da059c07d416f839200840f08341033601fc0d5848d12c6045c1a4922104de47d454183c32b260f2c1be8eca82d700841e181c901120fbc1f68dab07a242ba010c07f068212344b18117039207844b288bb00461784044819b00360fbc010816b24262a7c5518da91b4a060c1fa81fb047605e4017811b204e51bc1e78203149a06842614021833601fc1a0848d12c6045c0e481e112ca494445d80230bc2022400d83ef02d6484c4148da903060fd40fd823b02f2035404f83b90b36368401088570a4d05ae0e4816b068207240f0848d02de0d240cd807f12ca1a8c2f080230b160b5c67881931f4105be6d496951b5501fe0c283ef0a36066c0c291f501b2070c375816f06920f0cc1381ab039201fc1a0848d12ca1a8c4b181170bc2008c2c5808907de103c1e687c501e60f3c52641c3830a0fbc0e1851a84e7456c5f841c3830a208c0b783490786066c0d593172d42609c1e581c9068212344b1802301120fbc20785370e1e070c1c48a6f1a5a1c94a7588ad0e3a09ca0e1c07f033605bc0d581850786609c1a4840f0f8a0f3c29b81c903c20d042468963022e488498b96a10796259c48a80230b161fec1fb879515921bbc3928ef0830b066c0b781ab039207841a0848d12c6045c2f08023262e0d249108371071205aca5d81851bce5a546f4416b9ace05ac6b2418580460d040e481e102de066c0d5931706e20e24044801b07de0364b72823b091a258c08b834924420f2c03f8967122a162c1e08329030a070c7d043719a565a5469641c38ffe1fec54d907d0f2a34ac1b882a5039e450a0c2c1ab0a52166c0c993a9106e253cb58836d06e208ec3f287eb02b202840ab82610d9665220b7c341091a07244b7892112ce245401180891a3605bc0c28da52e2e1e542a641859b5235541c483792f1236aa0b7c023068212344b181c91a360e2454f81e112ce24544b29251117617842fa83f503f600bc0b7852315361e7c0108527102e1f4c3e787f90c8e1a6c8d6416f868212344b181c91a361e9c1868da503c25a546d580230b160e24414896f12420fcc1e781c312ca22ec2f081fb07ea05e40b78309005e0354044801b07de060c11d8d5507822a8c54f807f12ce245492885f5033603646d0859b0ab22a7407998550aae157c0d09465102e1ffc0c287970f3a1a4c4394559839a172c82f8281051a40fc85282611d5d15461f78f728a3f1c7c67881930dd50f361e698272d424c5c4118349160e103c29b86f3048e1c94456906d236a4cbcb70416782f2059a0bfc48d12ce24544b286a30046162c92587f72f7a05fc745448f9d761cc4a25848e85af0d2438f426f83360d042468967122a259445d80230b16022400d83ef04ae0c8c70683cd272a0354af881792f260db43ca87f70d1e0b1c1d0809f0a3d07260e4807f068212344b2925112c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ec834464f8eae049c77e8317230a56ea2ddd0850aa3429c140865304a2234446d917f10ee56ec74f4181a19242f47e097c10aa105b68639085209605b47cd830700620604834848f21861d5414c86572b92236436886d7111a432483a80e3016645420c0c031210a194c00382811446234446c88db068a223443b99730301123eca58006830346e4c3f848f20e905b686390852096194c0038ef31dee00ec251814f216a00e431090c30eaa0a645118a2d1e16234446b88db088e45fc454887712be1b84add86fd0df2432434e85e30dae1b4c36a90752d561d6c4e089cb1f8216ec4aa8a992e7e41a40b6818100ba06e40544621a09600e486390850ca6139483482811446234446d917f10ee61fc86486212c0241d2310c75b148e3f02272c05d05661fe205dc027016a611c40080dc810b12fc39e4007800e02ec7b69085010a42f409786211f36009c072888b111a260444088fb09ca430c15284510eb21a8418e99d5010d139605d8007210a3db404286211f36009c85e812f01ca222c4368887068a195427290752b6a188c32787650cf61b7473682ad101e1c4e885873c89cb001c05d90851eda02143108f9b004e42f409780e5110e0d1432a876511220b9ca168fc102c61e1c02980b520d2654c1458b750f4e139407f46559f36432438990c9210a3db485e812f05ce604c7e081632f8213045b946219eda021485e812f095e0bec58090b5089a188423c8c568c4300b413f82ad20d20154041887d10fe45fc493841b0c3a09b2042c4a1095242d47cd802d02520394445888710da45741a2981721860214834805505165dec864887120ea56d4311826c810b1dc42548f9b094242d41238681055a2acc8f5844709f2106c004861f0caa56d486590750dc64a3a003c0bb1eda421486380851f36009c09480e51116221c447888d120226044368881068a21dc47d997320ea224c85e84b70eae19b4add80070c42430c32382a52c2518867cd8027025203944478877110e222c436888d11f60d14cb99075112642f43ab95bb1dea3be4310864fa0d20a2cb0a4621848e19b420886e90cf6191402682ad1d6a608c89786310dea47a44018792800f42f4863908521921dfcc3e977b0dc2188432790692186432c34082ad06d60d8436490a71fba428422382a1000e64ba449c41f219204a443890c30eaa0a9418b48738d0e1ba426881fd263e1d0a438c76b0cf6103c7e080530f0e41a4418c28b04cd1e1e33d866127a20ab488586c8883f61fcbbd86e10ca2193c83490c3216a432c34082ad009a1194c3a87c1298d0e5ec309817127e1f3a042cc53210a3db404290bd025e03b45a14085a18e02ec7b69085094642d43288085072e430c3aa82a530c2260cc0b4397a10a431c05f90c9008a39dc13f82ad20d201548fe9075072e1e1c7e0841f2c311e1e09e8b6e8c7b421448284011aad0e5e08d812329b23f02042c4a3216a194405d8f6d210a0b9483a86d7010a430c3aa8d6d302d021605d82e520ea03b48428f6d017e432425190b5094e2d0c33d876b01763db40168651210a3bd477c812320263f0473684d120d201541458397088e440c20d892f110a02140dc863d046d0e5e84280bb1eda048c7e08e6d20d219ec3b586610dae1b143f790a718c20a2c02a865100f2099c46f88e312e2243437c8311072d1beeb2c841f91da093e4368266817f128c85a865130fe261c4c5917f068a4574bbd981720d2430c34082ad1cee0b9483a96190f0d02ee7b69085209600ac14b80bb017e3e6c09480e52c6a222a05fd08520960a5c25484af217a39cc85a40bb9eda421482582970056431c51188d9111a02ec1278f9a81774214863904b1eda00ac14b8a2311a623dc05d90bd0eae581a05dd085218e412c3298f6d00560a5c51188db10ee61fc86488d9125a23441a284a3216a106cc0b8447218621c405d80bf1f8258648fe9074817f04f426899530a4102ee84290c72096194c01582971446236c43b987f2192236449684a3216a605c861867b10e2106c223841f060203b412586e9081e3f0409180530176289c5a440bb93c6236c43b987f219219ec438853109c63bcc77b86050bba548c2908963097e21cc05f80bb0b76204436995410df620c4865928f286521ce73388d090e31d143b586f90da243223ddc88b22ae1c3a397d07520261cbc4828314883b20bc15b8dc91d0209948ad84470fde1eec02490b5219610747ee486b828a404a431d06910bb0a448534857854e429a42ac4bf0e51212e14790a68ddf1dac3774849828e404a420c06308d120ee15090a6906b193485e8fc121921d3426086d921ee264c4c085370ce628dc34f9069088e0abcc42482d8eb23bfa40dc64d0cea2b1c4be897f22fe234c136800121d92066b06800321d9090e12188d122fe0d14c3b91db20d23f0415996808103220404048179eda42d4c30802d0c962a1ca9c960a8fff430c3fdc2a3214d1fe601d814f2cbd1fb63a990bc8fcb18ac13c47db8cea1a7c4af88e68fa7412c28f8f6c8f9f1d1cb0447a7804e036c4008a868f3b04b401987a701ca187c325888721860d14c4195b520e91cde22386510aa61cdc49687a70f42047c4c690bd016e3f043ce90748f97199c17896668f670b6ca1647a7806604b4a7c80e48f4300ccb56841a8f3b11cc3ad90c30f2f) (q (ReplayFast.packedGroup 6 0x62e424742819eda0e5c85a402fa192431c3688001005e430c33987470dc2261c1a2895d050212c47b6851f20d2153483a91db2c1a1ca47e080b7097e016410b8f9a8a9b0ad416d885d1a31147e01f82b51dea3be48b2805d20ea476c7e0814123065b2c055963d035616948fd44b185024324370898d111a262c8ae898722fe605c85a84b108fe41a2258c001055245948ad907505de3e6c05b802701c50a0686486e1131a22344c59157130e0d148bf800120960d647b6828120ea476c7e0848f1f360fdc834828730ed123e01891bc87ef0abc02c82172f565a02140c6e11316455c82583591eda261c8bf87470da200041409069050e6284b028f9b1f820b7c3d14281a0960d647b68001055e47cc0c08f9b0a6e57220c0c2df2a6d00be86390c9000206045818661056e3e6c1408f6d32ea41d405b960d11e2223407180e1005e00cc08d8fdd216a0dacad4846d0bde4d14057428180022c0c7cd802707ee0adc8b282db20d2212c68c4181a18e4324000904b03023db41218f9b00620a041fbd8bb20e90c5ecdb80e28503412c00090c9218e06047b682431f3600c453882811f8202d4071888b22ae62d4c5042818576050402c80cb2dd211a4bd58ebf015602bca2f87772dc648bc19d42438576412c32986d1048641d414090690cf20c5c7e098b518510c5e32980592d021fe4223846d217a42d4c3e80391252106a140d1d909ca3f0485e91db229a61f2121c14d007644a20c0d04b0ca643241218f9b030241a4825802b000247647e080db1116455c28f98a08487194c8648001000e41d40b69069030301541428679096209b20b6d1d91f82476c47691570a3e27da003c00105be314a000d0850a9a42f414090c30eb20604121816d000e00047cd812d07ee41d405b80e1111a23ec3fd831687ef199c01f82e7285a09947e082ab07ed00068428759095e2c0485a827f0556192c22590690cea1a7c4be897f22fe249c136800108350a060c082430a9a42f40b68007210a598c15c82fb101e3e6c223846d0f3a42d20c0d04b210a060486182990a9a42f4247816c8303412c842800702da090c2d590690502153485e818120ea16ec7cd8031025a0394445888722ae0d14876861f2b6916ee84285ab20d20a043b2867b1dea3be4257803b216a08fc51688d1088e634cb7f8fc1026e45eca3a85a71d662c443ee94ee8303090c2a690bd02da001c84285651f3600c409680e51116455c43681811f8216ac834828113bd16ae33d8a3a8303092c77a8ef900b20604759906910520a0411f90b5082201048da91928487153485e908521921d440b68007048616ec861863d20ea1b642d584af160242d413f82ab0896192c3ed90688c7b153486482430b761e040b690bd210a1d441738c588b77153485e816d000e4214c41966320ea0bec2d5c6d91f3656d409680b70fae23c2121c54d217a05b4842904b0486430c14c848f8b763e6c25783678b5642d2121d04b0a9a42f484290c90ea2090c7e08127091e621c83442438a9a42f484290c90ea205b4003863d20d20a041b38f9b095e159485a9075145a111c1214367806204b41b380e48c7b0604003454d82da1534003803f09523e6c25090b500661294842863d21921d9c37790c30c96195c83a80b701c61e84445844710da1c148348a991f82050c26894750a424dc498d4657800e153431e90c90dde430c0b68667007e12a47cd84a1216a00cc84282e70eb609947e082ab23722a34834463d82da15342548f9b094242d401984a5092a3bd477c832f20ea0b9c31f863c865f02dc19780e28a9b05b425090b5210a1eec2a690c902da12a47cd84a1216a00cc00390852372038c7e080b70eb641d22a6c16d0952412c7cd84a1216a00cc00390850a9a430c14c874f0cae2364469888d11ee46e40718fc1016e1cba2a6c16d0952412c7cd84a1216a00cc00390850e1e234446c917f111a46e40718fc1000a060483482812bf906061598bae82db001c84290c702da1e1c86187550a9a42f43c181811f3604b434990c90e0a41a4acf8fc11696200e09f90128d27191c3708693131a000c3ebc88d01c106062a690bd218e1e1c8618647210a1d540b6800703021c14834828d0cea193c36a8fc120ea0b94a1647938f463f020c0d0c721921b442a687870f0642f484290c30eaa001c0b681810dc204dc4c3887712ba23f43c99069051a1f5c22984e9062d1e4e02c90c9007e1e4a2a6d0c70f0e430c32390850eaa05b400382691f361534864870520d20a3433a86d520ea1d6c7e08737823e567a2a6d0c7000e05b43c382691f36153484290c30eaa1b4433986e1130e263443b917f068a257444688fd0e6e41a41468a9930ee1f5c18b826d1f8241d425f811b00a211a239bc03f00ba0aac39580ab1f82046c05a80e08a9b001c84287370a9909a686390c304d2191c84287550e0a41a414686750daa41d43d3c2e523f909a686390c3210a43243d39069051a1b844c3917f04d11e9e0a7803f218e421402e8793855602ac22387fb08a51cae02c872a8f0f001c0b682b9210a58ec8348289000e05b415c8c4c8ddf11cc37742898512429a2ddc12d00624b2432b416da10a16ec0b68783218e42f43ab8c688dab1b5c52888e68d43084c58846558d0e1ba413e931f0e7516ee863908502da42f43ab904b091e) (ReplayFast.packedGroup 6 0xde63b482bb066d099e17b87a28177004400380011dea3be417095cb0aca226c05d8fc11f3602cc2f984ab02422c4c85a85cb2185033e008800700023bd477c84a10952129485a8f9b017641d42479409047d02ee36e876905c20b64411882913ea1c6a040d04b002201b405d906906f242f4067907504ce3e6c247888b10da0202133c02b095e42d432c844d0836099c49240cf8022001c0008ef51df2092c17095cb0aca226c3768fc11f36007c06783f70cb619eca348b1286f301b48258011094212a485a8f9b0cb20de483a848f2812573a1bcc01109523e6c25280070dba00043b48ef51df20b84ae5889b05b23f04067882332fa0fda05dc06d000e004436e80010ed21a1c554873b091202ecae6931f04f902ee0008011000e1a1c554876909524aec27c8f9b1f8219dc1fb4011800e000400890c30176192c05d827f06f2000400390c70022430c1288f9b004e0a4c83495d922ca3f0483a91bd22ce586205dc3790002001c86380112186094432380bb1eda588415a803f20d219d42dc90bd096e1d4c336997520ea1b5c61486f91f82262c0a08059130202ac223869e8b73588483482b502b61dbc2dc8fc10d2641d4370c6d718511a4e16d83368b731dbc0ad84d103f2636419d83e31d2902ee00890c3017641a40008007218e09447cd80270d263f0405a811d0b720372349c001000e431c00890c304a23e6c01383790f6641d48de85b99116036e436847e8177000400390c70022430c1288f9b004e0de432382a92bb2593c8b28fc120ea02f408e80db0dae16e405d888f216a111c228887711d242f437c90c50d2a568c5b543798022430c003800120961a4c784828706f11a4e0008007218e004486182511f3600c4c5088d111b245fc446848f01c6039483a8005016a3f0432b90bd02563db4b1093d320d1195e3b781f9081e6364341947084a3094442b864b9eda5884431425184a2412c177802f20ea191c3258f6d029a588415a906922b642d419b87450ede42f422595e30f25192e128904b05de0d4c834863d325a42f231ec4a30b77610c85a435380da1a1c15495d904f2456c7e08051216a6184c0b802d125e2214041811b024a0d4c19b4251805e41d436b83171eda588483482872c4241a433a802f20ea1b5c3238c291f82016410b84d1217a1d4c37c898b22ae094218bc64706b2236446d892d10ee605c37c90b50ea6128c85e4011a18e001c000876d0cf6004483485ab1f3616ec3258dc90cae0004003827f0cc218f483a80b7004e0c5a325c5bb00020d0400345bb8002001c00890690b563e6c33d876d218e16ec8258661056e372431e90750c96195e7b686ef08da12da325c055004e18a444591bc8c7b0b6c3748ecc8c53111c8ae88810aa618e485a8465217916ee0008007002241a42d58f9b0cf61db4863803131422364446848f01ca038c83a80b5224e3f042688dbf217a12dc09595a91ed916ae8638b0306822c0c825802f20ea194c33d876d0b563f04c6988d113ee08fc7b690b5057611b431445ab9606412c3b6813b0a9a3db415d803b00b22c440538d190676088ccb7454dab9e2344133d17f01030154133402f8dd20602008c0070cf600043b68ef51df258848ec82b11eda593c13c806900ce42ec316866113ea1cf43f484892b9a442c37a989109fe169c1a084c2800f0004864802f000e1f2c7b680112186020483482930a6e3e6c24680273086588c85a88df0942222485e812b01b914de3398f6d095212bc85e90b530c21d343258afd302d020600890c3000200bc00387cb1eda0bc41548b0122b63e6c85a9861091a192cae88731023642f43ba83368023000401780070f963db48648b031f36123400890750db20204834836791d6237c42596228103001c017800105e2199c15b826500923f743e58f6d16063e6c013848d0ee647649748fc1088e014c1b390a701ba06f4040888a8023001c017800105e2199c15b826500222c0c7cd87730f963db4ae580cd16363f0483485f326ea0d9cc328447214e0a3c05d44b18c9a12a425790bd216a00e439343f7a1863db4784811d01761144c3084a121790e5e32c8039050a0154226981b2bf90d9e3b98ef51df204740908f6d217a404c15d847315664f04b7181d1039a19f49a940f180a6049407f40cda3be1a0415882490cb61dcc37192ab2b7a3ad43db8a2e800f412c017800721861934066907501e241a414383671f36123ca0495c686cf12a42578367217903c601785371eda432436c84b100020e5c25483f70076053441a80f08a6f0d6446c888d125a123cc0b851e819b412c00384b1019a00ba28fd0b506e312bc7cd40cda096430c326856511363e6c059803101c6222c8ab853721d9001e82584b1005e43240008773000e41d436c80cd04fe0dc483482851eda131c1cbcf9b091a0e5a263c14d066d0dc6017865b00021dcc86491d925d23f0422391db11da23c48ae888d091e3e6c25790b50072196420d40cda0ea432468c82bb05623db483482f32c463e6c46f84af11a608fc85a40078002412c258800714e20aec41f4007805e412c25880010ee61b8c95585f32b963f04125865b21923be47b6802b000e3e6c06d888b10da0dc414284c720d25eac3408009019a226a1b8cd192c0a0dc2258c02f2192000417b82e11f3641d424686d9072f))) (q (ReplayFast.packedGroup 6 0x431c323904b06b2346446d830712be1a7c251986080074214863800100360b2c0018f6d07221dac85e864f1f82200c33d9889216a0e4c247803f048e346400096cb0316101c20084d50d420c0a0c5c4610ed642f433d98891df23bd400d8d3d14f22d94276862f031612dc07490131a7234ec8df823b03a21ccc865834b0f1a55da1c9cd1920960c1c51684472d010e468428d190e8a000400d877f219211cc7778fc10e565a0401f8306800734643a2805501ba43243b590bd025e0c7447c88f522ae22041a289f72096123c223862901063e6c00182e52cb241d2165c289210903f68bb847e806b00d486390691f3603f42ab82cb0722412c37683928723000400d80313142346446c8325110634fc69e83911eda05040ad8fc10f7a42f21c8c11b00aa020c27885ac8597155c16580fd006a3e6c83490c706120e4468c82db0d8e41d436b849132de0ff468d8eb706c20dea248cf6d0002006c69f8d3d16ca2fcc27b896f217a22842d581331b2e430a1c8c2cb0fde03f4000801b006a3e6c863904b3142235c4868391214d0b2e07e8001003600d47cd9069218e155c16585b90dda34fc2488f6d0cee056c3f690c28ddb0c948ad901302ba12da248c0270236000400d8d4109220de443f8889124e154c85a915b05b641d405b80de8b733e6c83490c71a320b6c83a86d70d8e3db433b803f218619d46148fc100b202ac2238453219216e485e87531a4d1b1e16d9075016e015437d42cb8aae03f4000801b006a3e6c83490c72096628468c88d911060b2c08d83251a82124442d837980aa0de2248c0010036111cbac8d4a859741a407e80351f36431c8258d19060a6284468917f11b224b42ab82cb1eda0cec248996f214e47348648a471f821d6c02c80cb2b2a043ca89945f15950b2e825865320d2015485391cd21921f549e98a470ce2430c7e086c7081e197c165455781fa09cc1c9c00100363472139c3271a3103f601a90690dda09cc4258f6d316a155c8638f9b10963db401f87ef0002006c85384c705220b6c86190750b5602dc85e90132cb223b4478890b072606e456582371f8207fc09080fc8ddb09cc376485b8aae3db2376c0351f3641a4863884b1eda62d442d86778cc25b8c33b86cd32ea42f4864846d20ea1d2416790b484e700d47cd90c7316a1bb419482728ddb62d4834884b1eda1bb442dc85d21851bb63a28001003641a43bb876d0cc2598c85e90c932ea0c9c33c86d120ea02dc1688b811b6623cc27689608b5700fc37784730a4202ac39596c4898f599cb31866b100d0fd62e191908487170ca3e414d8b8a532201ac243006a00bc16f90c72192053409d81551f8242f437684c10e9213746e5414d85be0cda01ac243006a04ec0aa814d218e41a483a8fc1217a3db4263832507ea412c581915b2186191c149875330c2578a263d0690002006c0a68f6d0b56412c17784c68b570a1468e42cd9c56006c6524035848603541848001218e41a483a86d7006a0cdc177904b09220b3407985ab1a4a2d842f08e6f31c516ae14282871eda430c74a96810b565eaa166d06905de3f0416688ed10da62d452344c7a0d22c0c8ad90c3216a610c2638f6c806b41a400080d506120cf4177904b316a006c69f8d3d16ca178427b98e31cd2634c01a88d11445090e1218b03000241a4861801b10b605341988f6d10ae347242dc2ef22b642d458190c3218e454c12898430ef23db428798848487090c3b690c7107f094486148218936470a317c82124d217cc3178f4f0ba6216a121c243064e20fa121c001218e41a482590c90036347414282871eda090c86148359b66006c633480180ce42ea3fcd31f2c9d1f5e40685a3015d1f2e330918a8f771a1caec964f04f20f843f4806910c2174c37295a48f671b9439d47a189125732387d46131b509d63878275214a0a0c824479d9ed23c8c0908f28842f018c10b47878f0e42cc2288f668f0f112c2268f6a8e6358843b68f0884eb09d4387472f9102264a13ac291050e40fa005c27704ea18ac00582648d4b00fc477805d2ba61a92394c6750c9a1a74aa695c68e4f5a04281986c8e1f419c817829d20bd1c16374948e8d272f5c03c8c8e83a307440e6857c87e70fcc63444b19b7e23a21a9c4b106a519de33091888c97180cc8e45cba7fa087a2e4c6830e8512f698f84bc896304bc0948f96891f19ec33086ca84df09bc163441d807e3b921fbd12f07010ee61dc8c3a81cb17242b3958481c3038400180e486f3009c04143539e4604b47b8426b84ce3c8c08f8f2884cf048c0948f7e81bb45dcbbd40cf8ca645644fb40bb825e263a040c139080d004608d810e800f048c4c740018002001c00887690dba02043e582f10cce3db438d80cf218602ec13f829304ca41a4005961c8177000400380110ed2020417886670dba1c6c06790c30f963db405d8f9b091a009c1a9906900aa099c25090bd0256114406e88010105099e00080070022020417887cb1eda1da433386dd0e36033c86183530b7641a2067c67b083902ee3e58f6d095e2c0c58090b521860aa4c0b9069124a19d4c944081800e00041a0904b0022001c00080811eda033c85e80bb20ea099c7cd8031091e222c8ab90ed047e193485a90c3057611b44074267ac4241a482582f7029a099c7e08379218619d4258984104d5) (q (ReplayFast.packedGroup 6 0x99c000801b218e000c13f82b91eda101c20080dd068e0f6c7e090c902724c6c85e87570c5d00160fc90850002006c83490c7000609fc00290c30eaa03f416587931ed900160fc9075210a41a48638003000a1d5c85e84a3216a0a047e0813d07ad0a0683a827f01ba634c7b688d105720df2002c6d70002006c13f831511f223d447b886d068a25c416880050c5107e61339069218e000c13f831f0656153486181f920ea0a047cd82cd0e8e1d4c86490bd0cae3f042a8904b056a3db408e8b6e8aa3015c33a827f2a8e6282140c64723fa44a4864804700760a020fcd0690cea0c7c196827f059a1d1c3a990c9217a1b847e098d903f235bc6aa42cd863e0cb46b042678002006c00182cd04ce193a06dc00100363db4094831d01b623e2133c2672186431c16690850eaa000400d9069000609fc2a8863d0d420b9423087a302363bfc7e046a1a18e42143aa86470cea1b5483a463d84ce0b3415f80028aa3099c16682c5000503f686390850eaa000400d80fc859b431c13390c320d219d4000801b000609fc2a88f9b0c7a0ad482590a73142355c4688323060a45fc16687470ea6432485e875b2c063f02166d8a111b621dc3238729059a1fd4ae486fd0da648aa31ed06904ce430c33a90c7000609fc7b6863d0d421d143a38753219242f435890750dc23f040fc98d531b11ac686190c70ea642f43a282db2b460ce2350c001003619de6ab8323005118f62a88f9b04ce430c000801b20d2431c001827f209662846ab88db060a21dc4af85ad0f4a3f0485e86570f2d154613390c30002006c86380031aae0c8c12890c90e8e00a2133c0010036431c001827f0aa21afc356854d210a19dc3a58757219242f431e8f9b1aae0c1c18182b9081e3db47e08267004e1a7e18988f71112607a31ed0c70a9a421433b8757217a1d2c86480030aa21b0c35f827f0c7a0ae47b687a701ba3f0409e8bf881bb4214000801b218e41d436b80dc8cef000c2a886bf00511546000801b0a9a1544001864fae4e355a2a8c54d210a431c001827f0aa21d143a58757219242f433d84a3216a194431e82b91eda451c01684470c9e3f0420790750dae106caff89248c9f00b4328984f150d18f625190b50cf64214000801b000609fc825823f1aae234c18088f7081e3f04310c313024618847b645518aa2000400d82571aad18be15c8f6d04fe015484280010036431c18a88f911ee21b44b88629ab7609b22a8d0c720d242142a8904a871f194c000801b00560d1c4c790c9025e42f43b5838e8b7309fc000801b062a23e447b886d12e256ecb0145adb1422364446802b01bd15360019069218e0adc825865305763db413f854c8b57000400d83231aad155e2bd97ae89234664bbd448fb1a6468a230c0c505ca454a06fc0b5023a037a229c81d2a810e4e1779152871f19ec20742e3912221f2146c02b1d5227da0decb8100362d0a0c5cf85023a3e9201ac0351f2e04747de4035825604947bf402981f231a2001c035218e41a484280030052430c3aa828d031606f401f8d1905c63e6c181838f0e6e3f043ad872b2192111c229438fa10a0a347cd90c70eaa42f4096959f16d2200c7e042e3a10a430c1468d190006431c3aa818b037a191c13482e5217a41d41c786d7088e1f6a0ded085051a431c3aa80010036412c68c830710360c5422388f92d0221b454c8fc08317421414690c70eaa29fc000801b1a7e29ec32386751eda062c68c8347219206f47cd83030252009c374959f1df63f042289861217a19b4c6c8241a60a48da0dec28d1a320154863875514fa191c33a824105ca06f483a884321961b5c4738d5312f66492144cf9b1b1239920c5cf6d218e191c84287550002006c825818b017700ac05d90bc805300d48348003210a431c14480291eda0b8c69387570e9642f437790c885c700a47b690c7210a0a2468c904b060e0b8c85e84a30c4242d2171c38f088e11b451690b48053000c00090850512431c00d82e3005242f41a390c90f96111c23290b507263e6c09483792b6e154a1c9c029217a006c144834721921f2c23290b5005a19442238d1905ca41d420d82c91249037609195de80530154144801b0eae04bc6a680dd063a432447c87cb110218a42238083010e00a488888b485c7431c84280010512346400d904b06020b8c4fb844711a22364469917f125a23dcbbd90c90cf6462c32f90b50d6242f42078fc102460c4a1c8d0c9068f1d2c06e42e380aa4214863904b060200ac4fb88d111b245fc441977b01062a1c864812f1f8219ec20790bc80074214863874500061fbc17190c30f061dec33a8647051a634434e8fc112fa45fc1a28391068e1d6c134907532e63e6a1c8c47f1ed90b8e84290c70002006c35e82891a320b8c7b683910ed642f41c996d5060e0c0c01f864f1f82016406580ad01565a849858a7926190e4e85e9085218e0e3eb40864f1f810b8e144874501ba43243b590bd025e0c7447c88f710da25c4add961483a3016c8be40038e8a421400190c30f061dec33a828d03a20d1c1348f9b1a320c0c3ad82e31f810d1e842828d0002006c68c83010eb63f04165d177153107463a28003218642141468f6d00aa000400d81d11f3604a418e88f910da4f4a0e8c7830c7a430a0dec36b06c23f7485390a1037a0d1c1c7418b9eda) (ReplayFast.packedGroup 6 0x412c0028003006a01cc343802f063e0cb425e91f8805f431c0028073005e3e6c0018687055e3db413f85ab23f20d1c2d68fc080e7000c15890c3218e43243688747019d00d600180050002006c01a96212bb20a0401782cb1eda3f041948f9b064e1cc408e8b64806b412c86390c9006a01cc04090c30e8e09cc6934081800600148638ef91dea47645388eb51f823db413982cd0c5a06042d68f9a806b000400d80731a3900168638ef91dea000c01a8745000a02048428755218602fe156813a8103001401a8745218e3be477a80030552020486496212bb23db409d8fc121861d4c85e80bf10ae346419282ef1cc23e6a05fc2a92b460cea040c2a90e8a3be477a87470276430a002c0350e8a000400d90c70006412c002908506021d5c3aa874b1aae42f486190c9010209fc15984011eda03747e091b307c26362040c2951a31001682580350e8a431c001800504fe0ac415790c31eda1d1c3a990c9217a020419582511f3616b47e084d11d0d02068258003000a0abc7b69075218e0ac486186d70002006c6ab831706090016863904b000602fc0398d19060a02048648005107d020601a9075218e02040014073a09601cc00140bf806a1d14000801b1aae0c14076833a81031d1c3a490c3217a13940b68f6c806b41d4000801b000600d4040827f017e0aa415590851eda101c20080dd1f8205547cd80b70252009c0fcd5bf0639055609c8392817f020413f8035218e41d436b80010036000c8258653019e42140aa90c9017e0b1c02e840107b24f9a05fd07504fe431c36b82b3017d055618a88f911ea455c1a28818817709fc000801b05661dac05d8f6c81b723e48ab940e819f09fc15780bf819e3db2040c08120ea4214000801b017e430c06d8315059223d206dc7fb210902fe00180bf01b63be477a813a81b7020484280bf20ea000400d90c70006036c18181552bb23f04b0c834511ea0c640938123217a3db43b5826882ab0c0c842877b0efe1a0427290a71eda460c15080dd1f81036e86386d722b642d432880db2bb23f048a7961881b7456c85a90c70ef639dc1678f9a8103000c8639075006a02fc0408d271df23bd485380db064a04ec86182a71eda58f4127963e8277198407ec2cd1d69036e8538e7521860a9c7b69667098e19acc588d9281031b5c193833122b639d40fc8081216a430c7b68f9b303219446b640bf8006412c05f90850602346414b82991eda652c86140bf806a412c00180bf00e6349a05fc3271a3201ce853829b053a036a01ac0010036000c01a827f017e0aa415682ab210a3db46ab80dd06063f0407e80730f0642f40978559174903f63bd8028817f00d486390750dae000400d80032096355c182830105620abc86183171ed900d683a80010036431c001813b006a42146ab8303017e57647e09619068a23d418c8123024e3db485e86ef04d102fe09d80350002006c6ab8303214e000400d9085000602fc69f82a30542036e861963b1ed902fe8649085218e000c3bd877f09ca02fc7b640358276000c01a86872c42576413c82771f8201a403390a71eda000400d8ef91dea055469f80fd01b505567b6800100361db43b790c3217a0a9c092845116ca34dc1949388806b04ec83a8001003600d46da40db854e430a01ad0a72192431c36b800302aa036c3f786a51eda00d486186470ce60a9ca21869c806b47643bb96391f8242f401a805107ad036e000801b1aae0ca48538ef91dea000c19990c30ef2036c7b682a71a390cce864800100361a048ec87770cc21b2c7e090bd221213046d7415596060bbc3bc8155066504ee86390750dae000400d80032096355c180813b2c423db41a080ce8277000400d9075218e412c6ab8301060a194c36b80030df243244c3898b068a455c8ed8fc10276476419d90c30ef21c9c1ac8f6c87af1304c3d439380c6084cb6d4391abb21fe40b1850b2bcd0e3e27e95e686fb084c88e427b855a1a0433086cb04f60564584927d06d639c201fc2ad08e600fcb5a4347a63e07f20c5c18b1e7500d601a879c859b1a04b1c806910010b2e34387f923f10a06343982484cf18ac31685c704f1093e01f805d083a623c05541f98552599c315963e81b7017420e803f01b602aa07ec6612175036eb1f963d035611c48fd40818726399400987e480af4bcc51a827c800b0ac48ec876d2c9e60344fa873f2216462a001c00304fe000486390690036099c0fc9085000a02047cd805721861d541658fc109aa036a02bd0c7210a3e6c000801b04fe015c7e080fd05723db420083470252432433d86e907ba47e43a187450d821dac18e90bd096223e485a915d089a154a07ed0c7210a3e6c000801b20960c1cc50942d11a6432447b874b0629015e000801b04fe015c8d5824f11f102068428001003641a4863827f0102430c3aa80fd1f820afc23082e5026e50b41c88f6c81fb000400d82ca81034214863827f01021d143a58757219242f433d840f1f821e9c84284a3216a000400d904b047e234c47b86208103421413f85b91f820204825838f09aa3db2040c08108c100160fc90850002006c863800304fe41d436b80051f3602dcada8d692b860d14825812911ea3db418a82b90a6900160fc9075210a41a4863800304fe001486186750c8e1d5436a400583f200141809069210a)))) (q (q (ReplayFast.packedGroup 6 0xa0633d8aa8848341a47b68001003642141458241219219e413d90bd051a4212120d069000e09047b6908505160154000801b0502430c33a828d217a04bc3ac829588a20c74af28082851b0a2c02a80010036000c13681290b6509b68d2826c8503421414580550002006c0018281101e42f4223812f15e2020e001863901063e6c0158b01209509067b690850516000400d8fc1024609048618035051909068428f6d02460a2c000801b234a2a6201ac0030dba203c33d8712805b111c1458465051242d443e887f005a45fc49396030c3a106a003d0691eda000c13f8007006a572c83a824121860a5486482c585463e6c159c48d0c850a8e29b800284cb099400142959eda001c01a82412186000c18f832b04fe41a414a90bd0543114402a800308fe610c47290b5110612bc31c8f9a852b636498d84d130de24c455442418006572c83a831f065609fc8348055056e429c82582412192588c17988e51f36220c0609459095e12a47ee90b5217a1134c974241962662bc759403584fe3db483480550002006c00190850d1a0a5485e812f04f6432412090c305821d642288035063a3e6c17a88f884f704bc13d4241a10a04bc00186dd1d66421413f80550002006c1e5831311f2455c436826d0c3a573c825824704810a5600390691eda0b14842827f0002006c001828121925dec8bf88f509523e6c094831285031b74268948e800f3db40018fc1000e0cac14082a1217a0494151829521860aae2288b8917162e0c275910b17090a8e85e8fc1219213045c48b8b170a13c48848b8285433db4834800705020a84861829900050a8613f8003056e412c01582952192588c25088df216a234c32c90ec852b196c33d97b715510a06003832b1f823db414a90bd024a0a04861870f28c211445d98bb109d64eec5d6428186560c2400080030de21a3c3618280852b000c0038fc120d23db414a90c3053312842dd429586560c2400080030de21a3c36184a91f360474140cb8917162e0c2f09690800f3f0413f90691eda000400d8003210a1a340918007217a09ec86486dd105a430c33d8eb30e7a48e4bdb427b8ea21242003cfc120d242147b6812300061a3413f8001003609ec0038281051b43248d2977a8513111c2328a87005a42d2140c6dd0cf61c4c3624007a0d242141e5827b1eda048c13f80030d5a0af4c2d800d0dc6001a13dd069210a3db4091827f0006430c16080351f36099616e84a130c1001e0038b1a801b000400d848f20e9002e15491830d1618d433382f104ca0034aec806300161c6c1988775260e044a005c2a905e2002c3338265001a2c048ad80630e1a0cdc0a2836507920462139cbf52ddd09ae36e86870e760f840fe40f98f0e03e2134c2e73025094636e91e280af58fc344805d2c72015c3eb424f8dc60b9c3338ecc83971a1c36e873b155213fc3dd4007800e1edc4a241ad9c62006c6544181ab72605a09bc13730d905b636e867b101e1cf426b8e7c8277180431f40f9a16e3da422790b081bb1934015898e819f06b4c3540bb882610541ca40818dc6092c982981c807f1b8c01f407388da01043648a630396152201fc82305b100d61628b00805f0d4c7ad8f8f02564202003c7ab236100163db94228007000c00090c7003600140039165210a00bc13f82ad0556430c7b68755006a1e9c7cd8129063a23dc4448073007e3f02039c34710e61e0caab403f804e4214094981e806b431c0038003005e0ab48618647000a4594842875505563db413f8001003643243bd8035080e100401f8fc106fa046c0a3831d217a23e422889810f9d00fe1e781231bba2e2c1ed822d0102339201ac007000600bc15690c3218e00148b2877b210a1d5407c8000805f000c002800722ca00d40178bf52c9d00be0018007000a459484290c721921d2c0178d27000600140039165210a00fc7e08baf0ffd00fe00380050006431c01a90c9007e0b947cd802f22ca42143a58001023e01cc1e783db1bba2e2c67289e101034e4c6034073800600140039165080200d201fd165210a000400d8aeb22b63f0485a82890ca21d2c08f987f230a0c62017d0c722ca4214864874b0002006c3bd877f175e00bc7e08f6d02460c6447c88f710da25c420f4035a2ca4214000801b006a1a1caec82cb11de1e9c1358391170100d68b290850002006c86390c90e9636d48639165210a43243a5800100361dec3bf8baf1f82355c1728f9b023e0c6447c88f710da25c4017841f1ed900be01f847304f5001e0028003005e00d403980810d0e001cb5c91f8800f001c8254081806a09fc82590c7005e421400090c90e96194c00d831511ee25c4c3f4073806a09fc82590c7005e4214002800300e61a1c00391f90caa0d1c1b9805100ba3f047b68123051a06e44b9400784fe431c84286530002006c3a280bb0f0621cc7e080070d0e017413e931f071d01ce01780010036431c84290c90e9636d4863802f210a43243a5803504fe412c000801b00061dec1598f6d237627da01ad04b218e00bc0028003010234641838035210a194c03990c90e96349a01ad0c7210a194c03990c90e96000400d8034800f001c7b64081a0960a5484240738002006c34395d905963f04b1f87451eda0a5c003c02b000d00d63bd877f175e128c2728fc1216a3db40918d8e805f) (q (ReplayFast.packedGroup 6 0x577c189861f01b5002e00190850002006c005802da7a2159425f82408017412c84280010036630c2518313216a64cc47c40058cf6000c36e865b210a3db47e0812300a609fc77c8ef5000a02ec005824b001a1914589881f0be60b62005d0850002006c83a826d0c46577a002d0850cf6000c36e865b1eda048c029827f000e000400d802d0d8a002c125800d162617cc25484a1000a00241b289f0801b000400d800305d60b9c13683131f36412c30e97cf11f1002e842827f0019001e0178007065a0c9c68c802f0006001c3b990c310ae3db2003c02f000e3db477c8ef50006021c01f9075017a57648ec800b2192430c8258f090db2033419b82f702a903361928d18817b3db40018fc101be000c77a8ef9000e00bc043803f20ea02f47b680cd10ae430a066c087000e3be477a80030cb603f201fc6e305c2099c38d85f3007d02f67b68007005e021c7e0810f21921ee405e90c300a6033485e84510f621cbc04140cd810e00bc7b680071f82043c86487b9017a430c00184a91f36009c06e40bd80a6000c32d92e9088e033483a80bd030242f4260808305c603c20c0c0bd088e000c2548f9b308e060443f40cd85c203320c0c6d911d5043e043802f000e092400186dd0d0e09440e5873d04f2593c19b801905e229cc5b0865b1e11021e01780071eda000c13f82b10552430c82580872b9641d408790c905461b640aacf9b091a471c1ac410f800607f4128826b3015021e7b680031f82021c06fc125023a043a06ecf6d1f82014c00184a1216a61840c040879f8200bc00382b121860aa4825864d065609fc7b68087055642f2043c02b000612a47cd95c711b2223406f402f9eda000400d8003210a021c3a280dd02aa0a5c152904b21862c043b287711f36432485e802f03f23f0413490750db23324ada41f98e8a006c02980b5098203fc44888f5063105b622386ca82ab03740439085000e3db400181551f8204f420395d9175e1e040a38b6082ab03740438745210a3db4000801b02460554864831b11f223d4440889102da430cbff881682db014c0018771217a130404180ff089a02d428f41558246014c3a280010036000c3b38765217a0a5486140dda10a3db400180dd027b04a4097810f9f3612a485e40dd82aa4324003810f00c609fc0438745210a3db4000801b0006099486187810ce60374000801b0db2571418d8f9b11ea030409e895d10aa044a0aac10f04fe021c3a29085000e3db4000801b00061d9c3b290bd2a5e04bc163840704d2055483a8f9b004e02dc0fc410f84fe021c84280071eda000c7e08123021e430c0b690c90f020856250881682db3f048428123021e430c13f87450002006c0018767217a11440b690750aca3e6cc23888311f60c6a0b6cfc1210a048c001805304fe1d14000801b017a0c6c47a889101fe12fcb5c913e821f09fc001876502da4322043d0851eda043c86180070002000c13982892192085485e8451025e1d3c152801b063637746e088f908f22604440960b010e1924204842109910856001800704e60a2486490851eda043c86182a5042a4214001828921921d3c14640dda0ea09a406e904a851b21245c5428984d61002139d0851eda043c86182a50002006c7e0812304e64324339874f102e0c6c47c88f51302257414490bd08a2130476f960a8513128400142739eda3f040878273000d09ee0b184af08f109ce34380030dba4214091805321860a94000801b0e7a12fc0a4856504833e6c05a8ee1235505268428001003641d405e80ff1122468a087d0851eda20ec0038681210a3db40a4810f217a04bc120918304cb001c15682728483421486490bd0ea2000c32d86811f8213040b68d4922121b22087c149219209047e08063210a000400d84070802051c109837d02aa043c83a8f9b016604a4afc424182924324001865b0d024214000801b024605b43648af1051105b684280010036000c156904b02da15947cd9637235505b68428001003657dc83a4149800610041ee8eb2800f3db40019069000e052419887690eea0cb43b990c9217a430c149816d1f82572c83a826505963e6a0b6c12516c10526003874520d23db4000801b000642141458149218605b4864977b22fe23d418d821582520a320b6d0691eda001c8428149218619d414580550002006c0018767217a04bc13641498516000400d80030eca1dc4864827b2179001e8348f6d0006001c120816d21860a4c0a490c9042a3f04ae582c520e90a3629b8f9a84cb0a4c1598002842b0a4c02a96050592239485e8883024a114404141499eda0a4c10a8149217a0a4c15041498006052426883370a4212841788447216a28b482542159eda0a4c02a8fc1042a42f40928451010664ac43e4215800612a47cd8f6d023a0a4c132416d8482001c7b6906900060a34ae5907502da432436c8215217a0b2c7cd848d06cd0b2e0018b0105ee479c8258047072e42d210ac0032b9641d40a484a91f360bcc82582f1066d05b6001865b1eda56241408eb3109613440b68411042a29bca8d428d8482001c8348f6d1f820a3486482cb217a212c260812500aa000cb1188e51106225404180ff089a123428f42cb90960b2600184a91f36047424680552c4623944418895308e03fc22384bf20260574290428d80060904003880f2216) (ReplayFast.packedGroup 6 0x21e21a84e90bee164c0ce80f725f610dca1587f30ac100be1dd83c30bd600bc05b8087005e17ac98f80b9046a559430b80850ad251bc1e78c7117fe5ed40cf8cfa817300bc414931f0172021c2f591030bfa51c40f78373149615a42b787cd0fce17640798613081e1204271815f18e20d6c04281c71846309460f8c2718425eb44a0941c838f37dc0cfc02d1bf1021e01785eb010e02de27d9585016e1862066c4f52e2626e434a8c151235021e00d802f263e31e4017931f0172006c1448d07168a4c7c00d8bc9263e0a2400d80cd010e311a066c38b003617ac8818373149651c4079871d0ad21f343f38613081e057c066835b054103361c5859300361e7c54d819f135e0c449bb8c950996322a05cc02f19aa497405bc2350ad251c2017d76d0bd6440c2fe801b019a00bc07284fb0912561430c916b0ac6159c11a912b021a56541f989f509a61b9c299873b017209442838eb3073e19c413682f905fa41c47c9905d28f2261405b984c805f0334881829909c600bc00d8c8f17ae32c45a88c99195a33341c5893b12425c4a017c02f2aca08d400483c1038e133c0e5402fa206006c066829718d61f441e0801b005e2f1400d82a2853317ac30c9343046a15a414c42a3923e0e2c150cc9d1372322214cc3c1073a072a14bccab195e32cc6468bd5169e342464b40cd99aa49742b382a1046a44ac0869595019a144ca268489052e45acce2801b0bd6440c14c8a4519622d4465190ff2e221e7c34986691ef10a6614c80cc85430a5c289801b22060a846478bd716a23fec64c42a1a206006c289829705420a6666a82350a2645ac92e829907ca5d7a150cc8d17aa2d3c7fd8c96852f49742b4856719aa08d4289916b0bd6440c14b848922560164a3a947928690a5e00d8297073a31f414cc299003631d214cc01b18f2247c5e44297803632bc6468bd5169e325c1c584e921510a569fd8df6815302a402d805f2261043e409801b052a043c5e0429587a2625c01a415580360552146d4750b950a2600d8c7a8503081c64b427b8b0e528c0be929c8163312c62080b1187d09ce2f498e684db12cc17e84b484d72d6c00d8b3c84d3163c99d42678b42535a132c1b9131237da120c1e1149a08041e79528843b549c37f42158e7e3cfa0fec19b1b7507e6a16821c835b06740f085e502fa4a7c9ab4087905e006c1f78d07010e2cf4188801b07de06e41c582351a0e0fe48cd891b187e4e7496381ac810f006c1f7808717a5078e00d83111681072e00d8c54835b0e2c34a807909ea116208cc4d3023106066dc814902fa317a0aac91f18c905262c2879f0bc614e209ec01b18dd043e00d8813017a625a06fc38b003632cc06f8c4881fb049c0968f1e81e304ac7bd40df833a525206ec98908b9036e00d8c6a819b006c63640bd87a230ea043c01b17aa341c5e04085980617ea041c5e32d5500be00d8b51169e00bc59340558036317201ac01b178d003600d8b5100360032017c91f170d00b63cf81e2805700ac03b807b185500ae5da807d166d00365a799191679001600d8c4c8007006c6304001800a0004005800710d60cea000c00b000a001c19a8f6d000242f401590c308a200147e0800d00a6002c00182f120963c241ac8e6b010500ae01590c91eda00140058007066a000c17b802d1f3500ae005803480033db4002800300023f04006800b000e006c01595a3000900b6001865b1df23bd417082f120ea03f428d904a80570cf45b282f10fa5002e0038f6d0002006c001800b005600b485e8e1f02560dc423c402d8056430c00280031eda001c000801b1aae0bc4825835911b224b4c0b84a1216900ae7b68005001600347e0811b000e000400d8003005642f470f812b20263e6c11e823b04220bdc0609459223500ae15b904b1eda00347e091d920d2000cae5907509523e6c17990c909a20a02006c0df0005002e00280070002006c6ab8321037900160029085000e3db4000801b0016430c1528d1c80170014001865b00163bd477c80fc80173db484290690516001c000801b1a3a00168428f6d000604f4002800b217a42148618759000e000400d8f6d08a2388423c84171c56000c38781ad08421bac6ab85270e3238ca002c00b217a001413f90850002006c001865b001a092434082ad00561b8c8d9931f04a2432476e87510c8a0c743c2835511f2428448083428057412c84280070002006cc6191e5000608fc25790b4801b09fc84280071eda000400d906900aa355c015800d20e900ae02a80010036000c189826d11f223d430e862322ae0d14a0795b520960bec7cd400b800a001c42481bc800b42140038f6d0002006c0018fc102460014861800b217a1d642288ba504f63882005c005218642147e0827f0006002c10a90c88017002c8428f6d1f82048c029827f0002006c001802d0d0e000c36e90850246014c13f80850291002e00290c3210a3db47e0812304fe000400d800320d220b414c90bc800b3f0413f9085000e3db4000801b000a432400582ad005642f43a88db48057000c254904b00564214091800100361a7c7cd400ba10a3f048648f6d0246014c000801b20d219e41364005a10a3db47e0812300a609fc00380010036000c0029069055a002c85e802f27a215940b18ba322165f22017d04b210a048c000801b20ea))) (q (ReplayFast.packedGroup 6 0x3d61948af701be1c44076988d0a2e1e0c76396d506d261d421183e91d11015e2cc8529054a079c57f85ef05f21b9caf540218042094c1c0402180ae037c302813931aa0454010823d01e90086302813900ae045474d98f7055a037cc6a82d505a614141a888291e0607bc1f490230036057c01085e108de2bdc2d48df71a5e22c46f897d914221d0412f813f0b95045609c80570c0a2e6415681150273181402b837d00ae06043f182c9004207bc156805701be180c1f281b3267a497c1a497750202041409f8139264e0ecc2e7882b070e300c99f93ef004a097c1ac804f0f9214ec0ee4387916a2594351801b1b6e4c8c6dc438180ae06021bec23d06ef037c809436981be5d821a6c7e313e10ab602b818107ca0ab2164c05728e60602162c2531b35008602b8020855b07bc06f9446844f0b5c17984c883f30f2c99f40fb869a2d9a02bc05703f20f6c07d41f980ae0b1415681b1864e35520b9c2b3297d03ee19681b680af03ec02b81ef06b6369207dc05707c605cc07d8f031b51067ea1b8cca81f707e407d819f0236015c1f1817301be0b24bba81ef15b220a42828f0303620b5416981e906a20f2ca86822715b20b5406f850506a2543412b835306361f243d6836885930b240cf81f900ae09ec27b980312ce4b1c2f083771eb2346a1bbc27b1b4d0b2602b8f0317f907e61bb8056833f03ec02b81f9033d0a363ca835283f30f8ca7f419f80ae07e407d85b107c605cc06f828d1e062e34bba8ad90a0a0b4c1a788b512ce24544b286a30bc22d8c4f68b9b2f6665ec42c94f726461f340bc8b950f2a1bac2cb819f0a5226449fe8280851b0f8c3ee8beb0566202443086e5100e4d842d185c30ba6175c407867b2316087c39e865f09a212ca07dc0fb00ad089e01e828c83f307e41648b2a83f3015c06f953f07c607e41138b2c83f313340fc98d486ef0f8cc8340578c0a015a0fec74503f90dd600690c286e302ecaac41e78652079a132c38704c90dbe06f8ec486db037c2a0436781be281a1b2c0df25150d7606f8ec086b7037c292435981be0dd21a9c0df06ed0d0606f836e867b037c1b6433981be5ac219ac0df1df10cce125872486570f043e2431d8ade16da18dc0df0ab90c6606f88ac862f037c203431581be1bca17ec52f0a390be62b9899a85eb037ca9842f381be60d2175c0df2df10b8e06f914485bb037cb4342cf86523f4a154c01b156906ee45a8967258e4e7448a89650d46258c2c685f509e21a5497781bb05510b261e38bfc80af0b2402b8c070a96369406f83df1ac253fc6f28f2f1a4d0ab60d984552679015e16c82ad00ae0b3c1ed8dab05ba53fc6aa42dd8bc2369c7e18d1a85b30f7c79b42cf856651cc1ed9361287203cc45a896f1142037c5bf84f7026601b40004057855a015c06f83db17de2cac60494ff09ee2f9434b8001217a5b8c8614057855a0f6c5f794ff17fa0f6c06f81b30fc20e0c02b800083630f6c12b831f19965bbc0d89438859703bc14042c986120b1606f8d8a85671e543e0840909910ac606f9084855b037c9cb42ab8b0216345e742a98a4605f437f895908920702152c71101da145c0a6414982fa0522151cc4b003633fa150c5c5266507fe71c801b1965037e0ff801b01bd0a6611c9014852f4c7c02a42898b1a2f1a0afc24d0496057a140c24b17ee26ca13dc3e71d2109b629485990de909ae1e58f0c84bb1f046ac42078f5e51520ffc3bb2ed9079e28b996a830732040c18c4483c707fcc8741c78f2a1e7c0e341cb82f2064c5bd92290991071e21784c8833f165c21441818036366a087d16b099103de0f0825c816302c4261807b1795037e1e08c5280e301c479240b1837201dc261402f8fc206ac1c0402d80362e02006c0f7005a656c62f85eb005a656cc3881bd021e4c7c01685a12b0a31cc087802f001a17ac01685a10c26138c92e80b101be245c188931f18f2637cc83410f805a656c62f802d0bd661c45a1802f005a1684ac2925d32b6318c014820718dd03de016995b01ed0036016995b01ee0034016995b18bd037e9f681e7129502c698f8da4801b0f0400685eb005a61c49b895d532b660c462a402f805a17ac9b88c3a801b0f0c2f5802d0b42184c271958524ba4dc4cad987122060f040178c5b07a231640f1800d318e0a02017c26b188e0c44058402d805e5274119802d00422f1a016c3c3005e2b5c2cf851522d600b406f8c03193d037e56b859f293a08a411980df190633ecbda83cf2ebe37da06fcad70b3e036a016c10f01be00bc56b859f0a2a45ac98f802d18063192016c02d18b9043e06f802f15ae167ca4e8229046614548b58181010a300c0878ca283031e7c0cf994f038e060464241c7821e04f20cfc02d187a043c62540df805e2b5c2cf949d0466037c657801b1c69037e017949d046608a456b859f0a2a45ac0cf80df039615a40e341cb99fa006c62441c7a8de0f3cbda8c6c833f300c65040df81be060471c40cd80f216441c580cc81734a4421b402f877617ac017859f0c2e08d4c7b80b901ef006cbb640b9805e33442cf95850bd6185c11a8613017203dc02a8c7081ef167c2fe81b3101a20241ae838108be5fd41f98ed2817300bc668859f2b0a17ac30b82350ade1f7c3f08da50bd617f40f783c122460fcc19c83f1213902de0f0819d04f5) (q (ReplayFast.packedGroup 6 0x7c18a96d713e656640248279032e06bc8fd4203863607a20e5d24702e100b601684c9037716042f090ef12ca1a8c5bf817181be0d241ec817081b3093c47794b706d6253a016c1bb01b200b20dac22d03c2080a06cc0df045a05cc6d583dd036900de1ee8e18805b05cc6d28023037605cc0e58205099243bc4b286a312ce0364c578bfd264600dc56d8add005903668778967183a2b8457280d8840b008c0dd81cb099205cc877896511765e5c60c4171a7aa05c41b2401f86920c541ec836505ae116c00f8ebc8397060426480090bc239ec10281cb04f6344a102c3490b02182c4b286a3062a1c7c22d953f14d9072e004827b198634545f1817d32f506ee01184c90b0205cc0c781e121de258c08b81bb045a072c101d9112b5e05e41e794dd04b608120e5d0ef12c608b493693770406072cc2942039b4a369c68d86971b3a1b34278943d203213fc6cf41bb82e613240dd8da48383037c76d41bb9b4e2a7c5518bfd005a1f440dd418f82e606020bdc00919e905ce06f84c90b0217841a483d927aa0d9487789650d4605c618a91650801008e26480230bc2160487789650d46066c3028b7f07964a0a011c02301be48e426483311aea4c2c0db83cf07b216042f0860b12c6045c936817103c24e4c60e839b183505c60048cf7001233a42c085e10c16259c963800917b64bd40be817305661f342af81c1196e4f0c03e8cee804713240bd80230bc21604877817116fd05ee0bd84c9031e17842c090ef02e25fbc6d4418f82f6063c264858101be43bc4b1822d0bc205c410185e1099216048778171247236aa101d26d022e07841cd83cf036b10146aa418f899205ec87785810bc205c426490ef12ca22ecbcb8bfc82e32594351819b12c6045c91c80df06920f64a8a93d50fc20ebc120831524c603cc7d381b5160e116c13c863502e23b320bdc17b0303002466c417b81be13242c080090bc20d241ec98d7075e498c798860b12ca1a8c18a817b07b20d2412a835d0fc24f54a8a80bf0e4105ee5028bd902e30b4c7e5415f846e0dda085cea304f1036601b802c80a3055c000402da1de259c96389650d4622ec4b1811703c216040be8409033a5044c7d86ff32f600b201bc695081206ec3f892d0805b1e640e0990b016a611c019887d116e21a41a18170804700245ab402199ce002601681ef004247d40118829027209b4016802123ea008c30298ab1c0a037cc6a80cb01e6069c41496a103de006c0af8603001200dc06c899512c64ddc0288203021605ec2948d37043663e2085c02d004247d4011826d01b2265401b820312ce4e749099369021605ee010976b0059042e00d8df080a3166c4b68fff2af500de136802d004247d4011860531563814079882903de006c0c08603174e2e844ca896326ee0a54bb58b9e805b042c011802d058a09b400d8db104da181401080233156381406f98d508d2016406c8841034e00b400d80370c4e3a842b48db93212076201bc26d0c0a008401198ab1c0a016402882f5034e03644ca8967122a258c9bb89650b16037c282833f24260b2c079882907d2060400d8df313ce0d646a18d3b14ee29d4293998d069a1fdc01b841902f61a440c74359932a259c9ce801b04da00840d393691bf20d36cc68179223637c217ac0210046484c165826d003613b46f940d983020362165c26d0042008cc55801b24262e4a162c7332f4a15dc95b418fab6216d42418485090d00b6016816f105207bc06f98d502723a72016c16f00421adc00d826d02de181401098ab1c0a06046ab815f01be5a8456c802d058a10e408685a505aa20a41f481a728e2292c26896f50b5e0a04982842b08ed013e1b18e8e805b05bc00d826d0c0a0084c558e05034e00b427b81810dd616042f086091aae484c56c96a112ce245417a804f031e04341f481ef0be61c64cce82cb0c49063ea3887cd1be25eb46fc404f84da05bc3028021315638140c086eb05ea043406f850506a2006c07981a7005a13dc2c085e10c1225bc4508d5715b220a4b5083e903de2be43ec8e23050204c4099807b031e097c06a806d1a8262540fa804f32c64eba17ac01b04da05bc6ab82c59d3a2b6214ac5292b62086e240975c805b00840b798ab005905be0b78380833709341238314804709b400d8aa7004505be136801b154e2134011810b803609b4162408381f60bd2011c26d004609b400d8db90106086c0c0810b2ed60082085c0d902de09b4302811b283e0f3c532810b021a0084b5083cb0be200920b7c26d00365d044b1926d287e066c38e80210b36064c08d801b06b25d044b3939d122a36bc6d693691a3a17bca6985450d1e0df46ab4083830209b400d8db904da204c06c974112ca4944041816e8437006c136834d0042086c5c081a70442445210dc26d030200840d3801b069a086c5d581ef044249eca1096a1261a373c012421b84da006c6dc801b04da008410d952b0e29086e5c0821b1f460f3c14a4387879656aa101c26d04050e061368022830351cc0c0437d86465ffa1b4c17906365aca1acd7cb1c39036613680d8805b09b4016434b87d61fa41a5917085f3093412383408593181c27886992efd06061368180855b1b342d2979c854b1d1c847426dad1e00820eecf41200e04a47c340c780ee0c3c06341398a5239fa08ac26d0705) (ReplayFast.packedGroup 6 0x65bc01b811505eb167c3f082ab10190bce1418f4c8557498ca9d93d484372f1c1c68c6a822b08c45e38b4318d601dc118838d1eca013e88180ae806f65bc62e804f046e0bcc1ef96bd006d031e0bc82dc806f319c636823707be180c0d98b430436045426488130fc20e0c15590ef12c6259c4b7926d273a22845e38c6900ee031c27b80f3043e17442ea86f50b4602bc6308f71006e148210dc2f517aa329c6558caf071a086a17acc670bbe2f1c6348fc318d5013e62e804f05af0f64b5e404fb2de0b2c62e822303562fd41fe82d70b4e1f84b9d92f31ce21c2c1c192e9009e58e216bc1af18ce31b42ef8c6b2e82162c4b286a305ad0bce1658c6e85af0f640d18019069205ec18a84c88597603462e42c5a0a242ac14d8f74852b378c0af8cea832b065414a42b3801a101a14ad41f19ed0a361fd840684bb3eec7d882831f59096eb688340848306b45af421b8fa2162c34b921b2fa1035e2ca80d6840b08146d242098e220c02102c7d10c21080e2ea85c5096a0bec25941f189b6137421f91f883d331a41878b42838f440c28987110bd61c0a0ddc4a11e3506d6982946e8297002c6d440bb827e052c0ac830701761c220d8c30f16fd06be4e88b0683470d54b6b41a1877a0f74ac6418f864a05fa08ac7e10229057e01080070016355402bd59d03260ce42cd8349115e25d44a7833d1cc60bccb30400b8042001c0c9800b00ae0c9c06f96b903c2063c1e7815e831f3d4c005405787b20d2467880188017001c01081a10016015c6aa400b8042001c0d081931486002c1e7818e80170084ace860501be064c2008403045a0cdc00582b5051a17846d28d730b165d044b1896512ce49b4928891529f635da0d0c007034206c418f8309004220a41ee96a10326166c06f81a32e8225a44cf81af28de5afc2bd871d03b20f2c69385af2746347a0d7c1a3064a5d044b4899f12ce24540108057035e36920d8c021000e068402b882907ba5674b2b81930b36037c2948407036201240fa825703d243cc3e481cd2de106c6116802103465d044b4899f12ce245402b8da51a36008402b81af8d2e162c1ee8b7f061e13dc3b0871d10ca1f340e387f68347008402b80212b3a369a0d0c021000e56740c98a4313c236ac2f08da516fe369c5f9858b12c625944b3926d24a224540e394fa831f07840afc5e12c4e36aa003c6050012001c0af40fbaeea294a003c0fb03c2001c1e7818e833b0e346d3419583c2063e9678bfc83031ed4342401986920dec0c080192dd906061b282d505a60d240f8817b067a0d040ca818d0f922b3a0bdc36505a60d7406f977504be0984897832a82e70f641a480df108e0d94bba88af0a2e1b7c76b817305e6456c1b641738966159425a40fb801218140b880fb046d05c61ec89dc81f70f64003c60501be001a05fc3d906920dec1ae85290f82097405f834080af064c2cd894f035614a430099c70fd20f84592924901f647ec13c88ef2d120d4c3e4860106720f843f49219164a253c924868b2eae1112028c51701be03b4b2b96d514d61c44c46967b00ae095c3c18ec7084261d2010c02d1aea13242c085e10c16259435181711b4a00b42f984c90b0218142f080210236182c4b286a302e2063c4b184f703c222ec6aa98a90e321e54bde8417162a03542aa84b7097613e424094511b3d012612b831f1d1e2a4a016c02d02e636a2016c02d01be0124028921303625ae2028c5e10992012402881e102e61604305896324da045c6aa8f53079e0e6c6d54051805a132400485e10302160430589650d460d241ec8f61003e5b5c4f981792e7e339a024c02d0092484c6d28021099201440f084f72a46259445d820912c600b40249213247220a41ee884d2d42037c00d819d1aaa369ccc6852702f2102c20b85a507962a7c2d7817b295a11dc27c8d9e833b1324010923910520f746aa8da7331a05e4101879f09ee548c4b3939d122a36749728d1a80a30124016921303010126024805082f7045caba945129e612141ea81a303426602028c5e10992160430589650d4605c46d54049831e132401081e1102617842c0860b12ca1a8c0b88da50a4617d4451848112c6045c9bb8a9724da0e6c6aa8d9f00a23674bd5910b0e3a03cc024884e80a3008427b83cf1026178426485810c1625bc4508967273a258c936803729fe346a01bc07b291900b601680210c0a002408d823732de13242c0802121de00dc5f740498abe503201bc967258e259445d8963022e07840be819d282262f4c7d402d805a00240108605023608dccb7402d80123312003c4030802055c0034023877e18146cc80513289008626481bb005a008c19880df2d72132401090ef12ce24544b1811703c235d419880df0b0200dc024822d1cf606d41ff83cf29ce06642af931502f634d470d8e030f3e1a6c3fb417b822e49b41cd8da8809300dc6ba84c90bc2012487789650d4636a49918bfc806f132401090ef12c649b408b81e11aea0cc406f817b045a39ec1ff83cf006e0e6c70b417b9aea17846d3804987b20122010c33101be5ae46ba833101be0024010817b045a39ec1ff83cf19ee0024a0f8ce882f700842648009035e0f3c1ec817b0f3e1024a0f8be2835f008426480090bc201240bd879f08122f6a024c4c90b020d24a8a93d506ba095430589650d46))))) (q (q (q (ReplayFast.packedGroup 6 0x1b22012c3cb0aea15c403091b5228200920b9c5a7101500de01b89ff051e0bca0b8c7e9049209341f581b30709057e00d8a2882a31dd406b414badaa002a096c3010015048e315840c822b0f2c1258bf681d73d54831829b20650366181800a81af0c14005c1c518a6006c6ab800b1aa902eeb87914913aa1e5496397bf23a1008618480210045015e57a801b1479013e1258d6a807f612c84e90e70eb24382002c0051a3900b6016908b21261d2484a402d805a1d4c3a69098805b0a948464023a1ae1d443ab90e280431d3c3ac90dc803f007c08f81271f29007e7dc812d1ef9002e005801f1aea008a005c00b01ae007a005c02d003e002c1988c6d007e008200fc3d9000e181406f938f06920d949ea804f003e08dca3583ff0f2a1f1c8b284c92fe60cf200fc3d906920954457835d27aa0d94a8a91f5035613248fd85810bba43bc4b286a3003e036418a404f87b2037c003938f0c0a536c003802d00ae013a044c813301100b601684c90b02177c0e5402d85b200b4417800700ae05cc044402d800e4e3c01680bb01af0f641b340bb805a00fe06f852907b24f541b2835d02e20d244578847080205440ae803f097100b601680898c0a08dc0b8402d905e001c02b400b87b206da003c00b031e022400580071aea0c9405d80510059001e1e28006817f3c1cb1e8ee6800f0ef4005943b000d01de0f094932a0d001e005832502fe0a34003800b0466368a003c0bb000e00b405f80771b5102ee005832502fe3172054c2892e6901de0af8cd8800f001c005832502fe369a003c0bb00160c9420083d900160c940038401079e02a400589e101ae306c03b8de081af0a54a0f8da2815331ac00580a901ae002c192840107b231da06bc00700160c9420083cf07b231b4a0f8c7c800f001c1f095870015001e00380898176368a003c0bb011233640058325080e08b40038da88177002c054c23326f102266358c6718da162c00583250bbe317418b974112c6259408b86a307c2635c005832504f60d6c98b93d506ca5c8c00f82572e1a089c0ef85d5033209c489384c90f6a289410080bb01e63c5a005c3c5001501c6b928071024604a47c14037a0ca3d5c14d90348017002c18f817f006e36a203bd39319d1013e0108c6c806f013c01b800d00160c7cb5c80770566167c115840104ae025431981af0b3e02540449342812b1ab46a340898bd600342fe96b30d72022418382ff0a56125431f40898bd600342fe84a9092e0c0412582d5074e4baa03bc03700160c7c03b8257012a022488191e1022a0b7204ac00b04ae0c7c88180950b2a17a406b8ad101d619f434080a9057902560058257063e052ca8c809504de50dc17596ce8297095c18d8115ab32067a063d11f236a00941d98357030901de01b800d00160c7c11884068093024451f4037809e368c1de803700ee002c18f8021001214a4b2b82572b3a1f0411b91ed07fe0e841d183a50346096a01bc00b063e00dc005831f02fe045406f807700160c7c024823707fe0f3c6d181951b4d01260058077029606c4708800b00ee04540a581a103620f3c12b80df063e012404480c703260cf41d08208818f031c0bd40498016095cb2b831f033a14a42cd819303ea01243e490f301220734aad96f10a0106760058257063e06740bd862b06d106c612b965701be0c7c010852903260cf41d083a3074a0c040d1c49d05fd068600580df2dcd067616e81791c2205ee26492431bc5052ea7f800a822b0684005410b86a605d41a0407798ba013e005831f02fd00de1de8d8a801700dc695811500160c9c0bf400b822a013c3f0800b0b3e20341ec82aa809f00dccb781150016042c8fb822b046206bc5f28b6107b201dc65e8cbf19864cc4027407787b2068c03b4115806e346a005c037001606e4cb78237021609b4692400b806e65bc005823117c9002e01b996f0216045401b800b19690456111826d17d9002e01b800b1a49042e6268037877a00da03bc349003205ec2649959068100de0a5803707b20bd40a5803732de08c48fb83d90456068c2008327035e0d2400c93d502f6290cacc810b0681013e00c84c8806f65bc0a5822b046200dc03b9239009e0c9c5bf8da51b5236ac66c81e103922f9c6cf404f8b3e334408a85fd20fa3b4cb6c99bb009e3d7a03bd96f029608ac1188037033a0c9c0d88bfd16fe01dc6d28dab040a369c1c6869726623d9485584c92dc645aa0d8d96f02960674193822b04622ff46d38b7f1b4a48dc3e6861119b10676115823117fa07a45bf81b100ee06747b280af31025ba428c8fbb024e42a2102ce17040a33d20f4c23117fa04540d8cda7071a41f20a5c1b1029624f401b814b04da368a0a5c1b132de08dc7b0814a836300dc0d881e904da377a0f4c037036265bc797826d044630120d8c1e91bbe65bc0d883fd0296068c193825f035e07a411b81ab006e595c1a4951514860cac00c817b06fe4ce40bc81cf09920d043e685e50f2a4d7c3348a9508f61a6c34b8e4684bf052ccb781b1064e08dc59297a72c4200020f4c14b006e0f6400c802083632fd40a5cda3006e052c66c41158362369201bcc5d05ae65bc01b822b046217f462e82cb035e07a408a87e10b3e360c862880d0e160dbc17d83fd1da641f416699bb1dd63d7c81e988104be0d841fb42fb98ba) (q (ReplayFast.packedGroup 6 0x3344289800d017602c45d38b4d2606043c1158b5d2f6a02dc1e7802b2a5e2daa058c0bb00fe02bc0588b4724ba54545a240b1815e02ec289803500fe02c409e8149021e2e0209ec0bb00fe02bc50a8ba924ba54545cd40bb8bd64c4c50a807f1b7202ec058807f006a06e466891e1010a05242f5931300fe317a05dc5eb262601fc6688db6816301fc05781bf0bd6334405d80b1177a4c4c71b40bb815e06fc2f58a15177e4c4c0ff40b180fe00d40dc81bf0bd6334405880bb262632146a285e7071a04f467f86cf134e38943fe8084827b0e346428593037217accd181ad02f2021490085950a86389205dc0b100fe00d405781bf0a262eac5a88b6d021e08ac1c68240816301fc01a80af037e144c00680b117562d44087822b065a1e7c2de8b5e816300d403f81b9037e17ac6689313190a02c415181e1263a478404240b18bd649d203fc1bf027a334406d8a1519a206fc05780bb142a006c636807f134e055401a407f803602bc5a1403580fe00d4058407f815e06fc2f58cd10a2628540068c9b30ce4974981810f16762c9c59c8b370afe2cc42f1879f10261f449d5807f0d360f3ca978b28816302bc5ff95b3037902be0e39103052e08acb99811b001a0bd405780b081bb03743e1826508b9071e92e81bf0b2a071a058c0b11ed904961c692408163046c092801b016109961328c24845708ac66a4297823617ac28986130b4233540e1c007046900d692e85a1006906fe92e8513037e15a42f5923728e20c820dfc5eb26260a5c62f8a150bd649742b485a1262649d4289916b052e334404281c3037e309c67e93652f6906fe5ff879f329e06fa0e1ccd1052e17ac9898db6824b070c1e6401f803e3e347d9812120f103f602c811480a301447b880fd02490c8630988450c310c7e2d086128177006c05d8b432b662f1a092c1251e4d02f600d80bd18dd02ee00d8c3b18de31b463580bb003631ac6368c6f18ca60a461d40f18f9214fa028c05101e10c1e16284b6859f03040318838854b068c1db40fd81fa3aac7b840fd9d5603f213ec67b0549002e1a4800a84b70d2419e422d9bea002463840738cbe01ca0f6c81d063d079e00d91aa837f4c7c67641b38c021b9ca58418d831a1d443ab90ea831b437c3a590e0815b111c056412faba64afa093c19d3039049609381211e410146092805081e33e0409780f082df58bc87641438f4209f2073c4a525ed02a600d8c7c80a33aac7c0811d1f21008e0288023015213fc08484891c9a5524919843f03e21cec07386dd0dca08b42f788e901da12da054c02300a21cfa011c007339601440148023003605bc71780a901eb037c86440a98e3a1c8c7278e268047014401480230e3a393c1f8402398de0634028824703de008c0d98c5c804700a40f385df03da258c30380a90442508410c927b01e6042439f81bf004603d464490e10286096a011c511251a008c87040a9805207b44b180a883db204c9368853079e087c07981090a9e318a0f3d9cb18cd06fe4e299df190d0636ce581bf000e063463641bf81be0b14076831d1086174c2f9883d0f8e12ecc9d88e88323037c77a40f589e213ac643402d8ec61d7c307402389d63242010c02d00421d54011405185f60c1c07a805111d103d607682fb060e03d428b816308420b3a073c0e703da5f5a07ac2f301e9063600d80091c5903d60808105048e0c1c0268839031a17bc474866d01da0bec08480df065203640c880f505f6145c0f38ec71db106469e183210dd2088a0c6c32b064e174c0e081910426063416781be8657091c082810110720134183432986d60d849f4422d8c06547c1238839045a013425a41b186ca0b2c0d84029800e00a2005ccf10015013e027800a818f031c00542038406002a14ac2950015071e0e3800a864f1b7c005405180a2002a0ddc1bb001503ee07d800a8033006400540f581ea002a0f3c1e700150c96229800a837f06fc00541f583ea002a11bc23700150c8eb86800a846708cc005432190a2002a18fce8300150c76aa0800a859f0b3c005431b902a002a18bc31b00150c56b52800a860f62340054305a972002a181c3c500150c06b7b800a85ff1c1c00542f185e2002a172c2e500150bbe177800a85ef0bdc00540ef81de002a173c2e700150b6e16d800a85c30b8400542df85be002a16ac2d5001503a6074800a84af095c00542fb8652002a17ac32300150bce388800a85b30c1c00542d78e2e002a12cc2590015098e131800a84c3098400542d385fe002a166c32100150b2e169800a858b1c64005421d8d460872076c0ed00150acec5988388557088c40542a58dd20612027c3cb009d031e1e580c685370f2c1a542958796540a146c3cb2ae106d61e581b481f70f2c07d428187960a02040c3cb01010a261e5957284f70f2c325426f8796172a136c3cb10cd097e1e5879a84b70f2c357425587961bda11bc3cb066508ce1e5887484630f2c18e422d8796151a113c3cb0e01088e1e592c484130f2c31842058796546a0f4c3cb2981072e1e593fc81870f2c06141c5879653320dbc3cb25d506c61e5912e835f0f2c78041a3879646d20d0c3cb29d1067e1e58936833b0f2c98241998796447a0cac3cb1365063e1e59120830b0f2c3224007800e002a0bfc2c502fe0a7414f8f6482ff4dfc822417b888e) (ReplayFast.packedGroup 6 0xa063d801018d0b061608f6e857f401c80d8759204106fe15f839a80430084014409b813606fa145c5dd280d009e01380e1111622041459055065e41ba145c28b06f107f6631801b074d01fe03f801b03f90f8e23d800287870f0c00d8c9287c3440c00143df8a1e000a1aaccd304d90c9e1938355066507a60f481bc819f069c0674355889e0d52159c3310666112c1aa402388f2008a067c0cf05650f768b1800287b70bc425b43d98872000a1c7c389071d0f5e00680da87ab167400141e7b0e6000a0b7c0590082031a08fc11f047e1964469816f11ee079a0a4c605129e05e40c9998d1fc102e605c92950cc64bf40a493e281bf00a4aaa80da8047037c0014007800e008a116c007045905ae003816a81bb001c06e40bd800e02f214cc0070531060e003818283c7001c0f141fd800e07f21e8c00710dd01be003806e85d3001c17443cd800e2b321b3c00706cd0c6600383188477001c11d43cb800e2a9a19dc007067508e600382388793001c50943c7800e37ea1e2c00718410f0e0038e268783001c71443bf800e36ca1dec00717fd0eee0038cda8773001c1f643b7800e36ea1dacb5509b50b06866844d219d0a7e4c282c10009015e79e829f00ad0ece17a83af82fe00121d3c0071b5d02860508002874b11e400140a5814a000a06dc0db04650e8e74e836c873f466c001434383de0f941a48342873b1224a6a80028737284400243999b2200121cbc69509ce0cfa11bc0430009015698f805528e21fa41c84233800e36da103c4f52da506ce00381b2837b001c0de41b183620d241d48207046608da0d8c1b124c5000e00180071b59099635f825704c908f6003823c800b001c0024231800e08c21cac00707310e4e03d81c683bb001c08d823d03b904a6158812903fd0dfe003837e8723001c6cd438f800e313c00d8d2e871b001c6dc4385854645e4be04383800e20d21c0c00718bd091652583e9048a0db207cc1df056e1d1c07a40df81be03e20a8c0df02a10dfe06f8972830f037c0c3406981be01a213ac0df04e9055606f8154806b037c01a42a581be0a92182c0df06090c0606f83008297037c0a540c781be031a0ddc0df037503ee06f80fa8317037c0c5432581be0c92119c0df04650df606f88468637037c18d40d981be03621bdc0df0a090db606f98d486d3037c85c42d981be0b621b3c0df1d4d0d8e06f88d486bb037caae42d381be0b4a0c7c0df031d0d6e06f8f9886b3037c833435781be41221aac0df20fd0d3606f90b281af037c06b412d81be04b21a5c0df07690d0e06f83b2867f037c85b433781be3daa199c0df21050cc606f9080865b037c7cb432b81be411a194c0df1f5d0c9e06f8f5a8643037c7df431d81be3eaa186c0df1efd0bf606f83b6859f037c83942b781be430a155c0df1f810a9e06f908532e23e6a151c4892fc90a7606f82d3095204b214bc6eb0bca2a5214ad7fd03090a4e23695a931fa1b32116c2a9045909be1f4826e8523037c16a80b10a0906feb5081be850b1dbcc6c40b18cba02c213ec0df217909b606f8f3a84d706a40e881d8838f037c7b640438086071a132c2f5058d071e54881c71e223d1a0e3c29f143d06ce0d98c4c8183072c9fb403b807603040e3425f84be439c872874b212d05be018816e804708e4011823c848b1ba40da41a1848a06849e8425fb0ba426c3a38755213909362f5861884830d3c41c404395220a740214235800e19dc68e42319b66002462f422b850a3d8a102c6eb18e907fe06f8f9a83bf037c863418d831a426c84e8749212102562d3809483371e540fa4069863a0b14121406780d2019cca696d8830f091c125812c82931b740ce41319f3a3e241438f8a80d7067442f405785263f9a022c5a704bd010e14882a71e85003691c859f2b0a010c3ee802b1c8a011419d859f00ae0524a5881230c6e1c74184800d31ee4c7c4068095056e02dc55280d701aa3ab40de8c3b2e0e31ca021c7dd00563914022833b0b3e015c0a494b1024618dc0cd800d0c02006cc7b8235314a203404a82fd056e02dc55280d7008606a414a4043801a167c02b8e45008a00ac19d8149296263dc11a8095154a1f7440682b70c6e048c05b80d701aa5fd4b2393550f161c741e780c306122a3ca5483630086063c01a82a503be184c03584e3086606f40988187112e50bc67c419b8b3e186ca7a8a1882931f74412882704d62032061c2bb101901162f5819b0b3e00343098191008a04b416c8601320e125c31f40458b3e1f744068a8f00ae19ac3d7800d0b3e391491c819b225a184c0c8836b008a3a340c24045840a18d4413814904da083c37780b701b2011411a80c303b102e600680b883372f9c414859f0fba203401594b1245a2a9205cc5ed2d85015e88198f71c8200ac3ee859f000e015c0ff815f14622ba42f38e4513de13d4ac280b903365674577419b95d2160c4f78a610fba2bb4bd8894d033507fe520801b15f502e64f78aed14c2284c05c8ae8838f016441c41bf812220e2000c0df000106ce634830d18bd04f631a862b0b3204f20d6d7d7107105460a882d282ab1ddc3b882d88293209c0d9413d85f20aaa087c11b077102f605e8c5e8177092416740b7849609f2058c24d0f1e0612057c573046101fe1f88028806b170c776402b80fe00d40dc80af0bd6))) (q (ReplayFast.packedGroup 6 0x58dc19540f7801201dc01581ad0052139c21484bf0e7e01fc87040b98e7e008203bc009046608bc00d83bd049e02e4078800900360eec0fe8c43084a17940be807701e603da03bc0090056006c07883bb072207c41e785eb091201da0f8c34906ca0df40f840b9801208cc117800d01b602e40b5823503c2093c98e8c02849f00240fe842522d508d6078828e81730024119822f01e2006c40e91c90776002400685ed06021bac94a8795161e253408b9507079e0dbc05c4233801210a40788009229600ac2f586150b3e1bac06d856700521144222801b07760ef480d84e703fa122489582ed01e605aca089235264507ee0af883883ef0a3421741ad87c200220a4c0090bd612cc0fd84b881e303c400d83908127024c41c40f1a8e603c2097c745047903c60a485e701b604bc00d83bd0b2600240788c4302fa4c8c3cf894d12ae1a8c4a8925f1e060d0c936887b1362271c11483b7102250fc91f94fb10661f4438e823500521bc478e8a9481e3036c00480f1003600242f48595025e0ef40d6832303db150c00241ad801259e4200853e8293094c0b5412fa75a002204bc07f120d020e0508446803306a421c400980360efc00c801b071a006c1c8801b077e08c41dd808321de259445d8009077a025c06a83950f1257c204bc14900360efc118808321de25943518009077a025c11d922702f226acb9f87951ce2036a04bc0a1013e022c04b812f06ee025c045809f02be05640e7813f096e096c101824f2c9a06b2097c531082e1084ad485270cd204ba0a4c01b077e08c41dd81e1010614c400483bd02d60b140a4817903da0e44913823b02b2055c0508097060e11ac16c41ed80360efc11883bb03c243bc4b288bb0bc24aa20a4d0ef12ca22ec2f081f701aa0c12041c01b046200241de81490476020ca6b83908107006c118814904760efc00483bd0b4e020c119976503d9052600d8149071b15ac04193170721020e00d83bf00120ef42d382330ad614c41db83910692020c181816a829311a400d83bf071a00241de844b046605241c8444b80360efc2c082310776537c004801b077a05e4225446980360efc00483bd01da11a4182446b8cda1082234c179129e0e42225c01b08960e42233c23b06ed006600c8c4280130e0c00481b906fd111e204844688cb00a4218c4e309ea10c427781fc88c713cc1e1446189ea09f222fc67b02f5117615d823c88b705ec33f867b260d1166166841e880f04b425782d280e701cc1494125880e00a2042c0db0702021409283bc834b06240d281d6825f04bc06d445581da0bec215823902d11016202802887f30fe420e441587b21054a90445385e60fd20f3c3ed03cd11461ea83ed0c2910be244842e860f03b4183444fa3de24e422c405d80ba02aa226c02b005107b60f689aa84cb099401441e9884e07a40b1444b8b4e253a223c0ed02d1111611784290f510bb607682ec887b0bcc0144101820220e221dc669084110e61e4857c860b26ac1458795082e0c1221bc2f5005110761e3841c88630f6426f442f87b2136a08dc11b324502ae08d80aa8847046c21140a78236029a088c11b0221044e08d81128677046c55b423b823608ea11ec11b0675070e08d823c837b046c0e1416982d206f20b0c161037905960b281bc881310240de40a3814606f2047c08f0379028605081bc81db03b40de442b8a2e06f2214c5150379109e27f81bc884b14240de4147828e06f20a9c153037905760ae81bc828b05140de415782ae06f20acc1590379056e0ad81bc829f053c0de4099813206f2114c22903790b3616681bc811b02340de4105820a06f2083c1070379042608481bc820304040de408b811606f2110c2210379025e04b81bc8207040c0de413f827e06f20a0c14103790bee17d81bc80af01b402b426f83de09ba148c29106d90a2e2c0828a8343092c0d041b5b00206d200cc00900310bb616282ec8157111c0554423888e1482210c4470861107e22386cc800711f4001441d88ea000a20dc4770005106627c8002882b140c001441388ca000a208c4670005103621080028817109400144098a22000a203c6c10005101635e80028147028c00144038d4e000a200c42700050ffe211800287fb1acc00143fb8d76000a1fcc6ab00050fde236800287e711cc00143f188c6000a1e5c46b0005023e04780028127024c001409d813a000a1e4c43d00050f1e21d8002878b168c001429b878a006c5e640a981520f1a0f1c3c9003627f20afc15f079502fe13f80be82e3583c9f2406f82e20a6a00cc01b0722431406d828f0c0a078c147969902d6078430285e10036484c03783b700320f3cb13428380fe0a0a147c01b0775020e3f7882f331a507c0bc83cf010507960f2821d106d09c60d18271031d0a0e39f80f484571b0c00140eb81d608ac7a5828f208508ae141822a80cf019c13c43efa20643842738002813f027c0de41ed8f2a1e7c0f6816a87db143400140218efa0082028c05102c7058c0de407f80fe00a21f5c6010fce15f21f3c05d04e9083e02681a32325082e105820e877323a42509162841f083410781948737139c0fe43798f0600a210ec3490771067e3ee819f298a3b4450582471dd2001203bc17d0bca541c03b88c701aa0872037c19300dd05ae0b58c6c845f08bc0de432f8b4a) (q (ReplayFast.packedGroup 6 0x1c114831880c30134336836d015d002602d80ed00ea0cd4026866d0322091c04780f72d4202e4068814503d201842e281a3029a009403191d705ce0bfc0ce85c900fe088c12b8335055a037c004406180ea016c05c80d1028a5a84336804d01ee03b419a8191048e464c06c82d5022a01840ce91d681a303b40b482f105b6053417e835f03a502e6b50866d009a03dc1238409093e051c210802503260752047c08f028e0dda047c05b01da0134336808f0b8a07bc0a682f102d202be11c81ab0c25023e02d8075066a01340c882472326023c03080af06960a941a78101043902be07682db059604540b481c1000e084c08c406184ae0cd4026866d0322091c0828061020e0c6416d82d5017215240e2408f80b603b403a8335009a19b40c88247011e04140308065015e0b6c16a8169033a08e40d5857c815f0cd40c89193015d023e19a819100ea464c02d80ed009a023c057c0d9028a0dda047c0ed05b60b2c08a8169069e07041bd811907a1016e06e8149015e05dc02d808b81da01d419a804d0cda064412380a12d42022c21080fb1072017c2f780d10c7d016e03a80af04ae03b40a48177009a19b4123805b015a017ccba82cb02ca09bc1f0823880bf0a94beb824080b70cd40c8804d0cda091c009808f00b6017c13784210bde060412a83eb03560dfa0bbc0ed009a19b412381ef03460534047805b00be022c17882ff084205940ce9131047102be057814982b20dda057c149009a091c05781a300b2022c0d740af84ae03b419a8073048e06440268075029217bc0bb9193015e02e20d7c0ed029a0bc40b2916b000d05de213933509124a6c0d1414980ea0cd4026866d0322091c21095a90812023c0d1820f015e02e421780dd827e0dda057c0ed048e055c0a082db06325f5c06040758b8601d40f38075015e102407683f505e208bc173866d048e06641e3882b1052174c06e81af0d020fdc26c807f001342747bb80091f3d037641480af045e01d420480ed07ea0bc4014866d048e06641e3840d01ba0ee40a440dd8812028400382be815f19b4123819900ea037405782f30806114c1778782815f01d42e181e700ea19b40bb80af079600020bbc02901ba19b4123819900ea0f1c41585d3035e136413e813d89ee13bc1e140af8052095c057800501b61a5c15b40dd80ea0f7c1f68411000102be2eb85c3048e02bc406407584ae00140bb8075072608ba03ac17704ae19b40268421048e066403a867d240a107a03ac257000a00a434c80dd048e066412b80051eea428c03d807500fa03b47ce80e11116229c0f28fe306d6064c855813d03e103762e1836106be0d249a292b301ba107c855417784ae19b40268421000a091c0cc85c30322086c014869902ee0d841af8349268a4acc14980dd215505de12b85d70cda01342108005032220a41238199043600a434c833503f265d416583a9036605dc02d8059043e152405e90868437095c10d822f81da10ac229421b800a0cd419d80ab2b3a166c0d480db03a24b4c34d821a83f3095c336804d084200141238199066a0644014869903f20cec055959d0b36107c0e8821ba1561fac154839083f303b40fc815b094203620fcc0ed04ae00140148699066a0fd403982f10366425a0bbc0ad107207e40bb42018616027201fc09301d9009e01f80288013002401341f18012086a0f6c009317506ce00481b2821f002408740bd801202f20c1c00903050796004986281c7002407140e1801203820f1c00918b907860048bc683930024632412b9f2604ac7af41b985ea096416c41b18cc205520d6c061002106ae1ea85950841066e13e84e908c5024e004809282fb13c41e14149800e111a08bc23d05b103de197859b084103c620483df04790276004838081270c441c040878056021203bc07701b502160e1837680ef1a5415b402f885e07f2005c09d01250026004800b07c1006e00182230559002e042801b005e01dc1de819300160e4203bc077001200bc07880f706ee06f4139808681ef0024015823d00ed021e06d80050d3600240158029083e2312017c0f100360eec004802f01b6021c002869b01ee107c1ba40f780560022043c00900560c0c017807702d603dc0bc86eb04ae0bac04340f781b61bac3cf80290d2a13d42f381e12e7e0a5c4a6895312ae157c2ad8117226a230c100926b04d1021e06d802902d60784043807703c2006c0fe81c9076e4c7c1c840878bca002401580290d2a01dc27a858f09f612249d98149082e05e40cd93dc805f03dc04280870012167c00d83bd072206ac3f08fff0f7e5a841a481b1005e0ec413840f7810a0024006859f00ee03c42fe801b077a0e440d587e103ca00ac0028029047a0c3c769408780360f340f1408580ee03c40dc81bd00120e7c004844d010a036c03b8235010e03c40dc81bd001213d480d84fb03f9021603b80f1037206f4004801b0b3e0214015955f005207f41dd800900ee03c40dc81bd24aa05ac006801b03c20f4c0e4817902fa65741e0408580ee03c40dc81bd073e002203bc085000a0b3403b4085835a002407b832502d60034119822f003602120d6c00901ee003406d81ad0bd608cc117801b0b2a01dc16681ed077901de00480f7001a036c015802900ee06b427380ed0852006c198832d072e107c13f82570626) (ReplayFast.packedGroup 6 0x3f405782f30505028e0b1821302d1028603f909c800703b407e80af05e602842f583d50006037c25a85d5091205c406e841c800703b407e80af05e60024203800301ba4f440df400381da03f40578499081602841ea839f0bd60bccb0782d705fe052c21783d9020e04fc00181a30cf606da050c0ed01fa02bc17982d70296028c217848907b2041c084810306fe0cbc05080e300060024203840b095619ec5578eb30276031a051c0fd01da037406080a3074a0024b188406818303b406e802901fa06cc0028101001212dc55280c121fa036a080c0ed01ba03f416993d1142103f607e815706ed03f61f0800a81f700241ed40dd824618dc33d80b7154a037425b40f785620adc3ac827c81c70cbc050841a81bf16fc2e684b4815f02bc25b40dd8012035a069c4e702f9034633d82b902f50326179877e81830f141fc40b9816a047a059c441020e136a057c00905b102b602c80aa814f0e741e1408fa09a41ac14390da8117100c01440278f02009a043d0d121121d4486740218cca197c0104031855604740ff40138062004c1f64031802600c40438383011e08ec0d3841107e2076420b808a811f0e0c208841703a6022e0bc828b081a0722043c085006101f60e581ac80bf0e840964047819200540f580108063004c0188413082200241d74031802610440048413059a0b1a009c00906ee004c0a9815d09420b62009c0310012004c03e80470842017c32f83b30001011e00481bb008e004c018800102aa0eca03ec01300620ddc0e1823b034e166c03e804b03b101f6250805f00260ddc01880090946127c249842d01ae14a40e1823b034e01f4041c6030c7e50e203ec24b0386166c294823b034e180c065820d0bb20b541d581b7105217e48fd92d3050a20e403e82f5046d004e1bb80310476070c0048041039e128419c8353087614f4251852901ae124c04180fd00b24fa41d6801281070104004803106ee070c0e783530926128425180d7087614f402f823b010614a40e783390082069c301823d012218fc0ca40838012010402f82f50eee00141f380aa80fb108c08696c480eb01fc075405780ae09b2032c00504f2010a030c15b0001017e00481ba80b73e747e2811d1ee900c6018844c80a3032c026c059022500c604e8031085100d63a282d9025a097c0a793d1053d00c63a28009037608f400484a10946035c0dd84fb0e8a00c40f080cd01b6003414140318496168400f80492272069408a88390316033c05982bb055e043c1908329061a0c7480f8031004b5024071401f844a043cb0882aa803701e40f040199e0a3b543a88f18802708ec301820b0bb1002e17d80008013095c026866d0322091c03a8009002603dc00c82ef05b6006c2e085c5006a17bc1ae835f0692108411e96a1066a5b6400f80d300be002c2ab826a803f1e2c0eb81a706321054b08401b80320b6c00996a10cda013407b800900ea0cd40c88247270a20e401281a9003600ac11d81ef05fa0d841af934503b21084005401b84ae006411e80088033004c123804d2d42064419a807500c220e40d48257004a19b407b8009000a007c014830f00a2006c16a806500b6006411180db055a43f2032c00500520c3c12381cf00160a4c6c84051ad420094026866d01ee0cd40c884a3095a20840f786130475006e00f8257000a004c123804d2d42064419a807500c220e40d4866d01ee002406c82ff094201f4028805b23ae019400d407d80520c3c19a800b00e613d434c908a80c307cc07482cb2326036200fc0132d420bcc00f802501d20b2c06c40258cda013407b8247107206a40ed800b2652108200fc02b04ae013417980132d4219b407b800900ea0cd40c88247047607bc41080d905aa0b2c41c801f093e5cf200fc3432d420cd4123802503a203f4111822d003d0096012821300a100960d381ef1b2a0762009c009010e0094009800900ea095c19a804d0cda0644123805b00c202142f5839f03564e140de81ef03964cd42ec848b0936014408991d700ca088cbce800280c3128c1f681dc80b700a4002830f25a9009600482570049004e004825700260096043823c8027095c004833b082201340538059085e004c123802500520014187805b04de01fc39f8465211d016e02d81bd073d016eb19937b00090096123802b004a58cc1bb402583860302004c05b01ba0094076804d00b6002417982fb01b20b2c215802b00ea091c0b4806110720f440e04061804a016c004802b020a1152012c25700ea03b402d800900560bec215804d05e6036401282d5029a0cd43368191048e028407b96a101060454110806523ae000c0ce8403041206143c88366804b01343368247084217bc03080f72d42064c07e802503b10186030816907a208e40e08211020a0a02030c0590159016e03a8257066a01343368191048e001402d8409093e124c2148149084217640f781a300c208e4136807d03c10186026866d01ee06a4886405b81da0134123806102ca058c02d82f30056053406c808b059608e4137800680c303b403a8257066a0134336824705f60bc416d805b029a0d2c17e805f02c20d2403085eb0bde10841e4808f04720fa4003408f809a19b40c8808e80c3053417e834906a2091c026805f066a19b40c8825508860184047c0f72d3901860a6816100c2)))) (q (q (ReplayFast.packedGroup 6 0xc03680070de2003c002833b0d320c3c9b887631346227c0878132801f001c16282ff0de201b4015802909f60fb42f5801309c6000c0498021001e008c06d858f0d2a24d43b183a70536268c1c5844e804300a404995d526e2073c087961133220ce47db802305e20b72003c003005600a40108005061e0fb434c80250b4217ac00984bb0b9a17f4aea81cd000e08f484b4021804a004c2f594e1005613ec1f68003004e02449b88111021e0082012c3ed00060cec01385eb002612ec245802b09f60092013c2b905760b62012c00f067600a40498077004700342cf822300fe1cfc061909c804300a47e280210d2a0f5c39f40219f8e3f143a38fc8801f005c007811a803302d4012400b8062071a003d2d302f5000e00380030856109c04b802100061024215800b000e00642138029059a0a7401a84a106aa092c30088290596000c0468099034620e429780e68043002c001842b005210240028699056d00660058003085600a420482570366001434c80ed00260ccc1ad834d05e20b6c01981df03da0b3a003c00b000610ac0148429084e1024271815302b205740a580130032008434a869901b6001412c830302d6008c37882ff05ce088c013874f000e07f41c18435234e177c4b1896526ee49441b684c5047216d49498172800f00640018409085600a40108699000a096434a80db02a605740a5842900160564009802305fe088c7688006804f000c204800b02b20574009832680470c9c014875503bd008600c80030026054c0ae814702b2002c21584270812138c0148327066e0d6c190834d0892038405a80531116221c43683451122008406c82cf0de2476c07f82d10db65002010c05300520b9c12f93d110620d6200cc003002605740a3815902a6002c2158029084e102414f829d27a200641938ee306b60c841ab80b906990066193874f319d002e3478003085610a4213840909c6002c162816b03fa0e0ca538967273a4e9403680008017000c215842900c2000c00980ed0486109c215840905b2036438282570366107ca5880a08007000c00c82fb0052008400584f109ce009c1e1400b80320bec014800b058a05ac011868f0de20c24001876313464a8ca538383004f008c005865b00320bec00182cd02f61a0400280ed0042037401382f10bd6003430c807f02ae03aa013c2fb08b1008e010801905f600a4001839b00320bec00182cd0052001434c833e8017000c00c82fb0042002c1668029000a1a6407e400b80320b3407684b70cbe008400c82fb0006001420f845f02f603ec340833500e6002c00680748017002c00c40218042006417d800301da009c25b865f0045009e010801905f6000c32d8023859a116a010c027004603b42448027096a1714010801902ae050426d857904320dfc0768489004e12d400c81412f821c7417d85db004200a41848003013e012a013c02109120bb40b5801905f600a4184800301da009c0ab814100825f0426d871d0ace15e42bb82cd000a015c0a693c51b7e08642ed843b0592060c40580da80af000c00c82fb0052009c16680050d3212240a097c109b610cc38e806d082e008418486f10eba268c49c84570b120e0a013c0270012006424480b300ca0b34002961d00ad019607681610bfe006498385670af215b416680051fca015a025c00505920e0a013c019028a0a8c24480b300120b340324021891200642f5824d028a0ed200cc0ed00d6034404380190bd6186405780210e7e09447598385001204fc14f4021810e03b400c80af0cca04049a1916b01ca009c0d595a901810066043806b01da0344014814b0006028c0c680210032034c071802709561264be080b3260e040c1bf80090af215b421f82d30c7e05bc7f980c7009652a2051c0d100d6021c07680af00120412043c06b01da034400184b705fe028c06f80870e7e3acc39d82a3056604240d980bd0532027c160408781a201ac06f80a30052038c05e808681bf028c03580ed01a217ac08084b5017a122439f807f21a1028e07680df00d6034401480a305a603dc2fe85eb0c7e122439f807f07de07f207bc0ed014612dc16b806b01a2000c07b837f020a009c0699307087e05ec04f8000820b094475981be81ef034403580ed01c61cfc18d81090545038e068806b0006034c08497c081a700a403f80d321c1028e07684b705ae03447eb806b00060b9c10180f71d660c6405182b9036605ec84e867f260e01fa035c06b07d203b4071410184520932071c0af05ae0bfc0da406b81da034403580e305a600241018fd70695038e06880ed015e0b9c0a582d705fe0674035828910c2209405b81a1037d0346076808185e602ba035c00301da00a405780e300d60b9c1bf8081004e034404f81b3073103460b18347053d02061bf80ed015e01ac173814b05ae0bfc0ce80030202027c06880808203117cc0e40d182c60d1c15e406b81da02bc16b82ff0296000c16980091fae01ac07b80d1000103de07b802881c703b405782d705fe00a40a58003268600342b180db0d2a038c169800904063f5c269810100d5038e0018029001a036c34a93430ac603b42f580e302761224080c0dd01fb0e6c86d40e381da052c05782d705fe049a060cea502c5000e0608829018203b407e80af00060b5c17f814b00d50306001839d01da) (q (ReplayFast.packedGroup 6 0xcc3a140098006003c27a84ef000e00bc009800900060074aed836d2c2100760018013003a002400784f7003e000c2e2800f09ea13dc0f38382803b19ec00b801d0c820be400882910045007eaee867b003e008c012803383221b9a012c5eb0705007e244800306da20a439a801f0bd6119a00fc67b000e17640db8aaf12ed004e007800309ea13dc277800700250026001800f09ea13bc27b80070012004e1f080a68013007c009800700120b9c25b40138006003c27a867b006a0f6424482d50046007c165824b000e00940f7829100265fac1a9840b0bd600f425b841b05c20cbc0ee40258006024c181816b09ea001c21784f70022016401282e1025e3fdc115823b0306036a012c12b0005007e16582d50496000c00784f5000e03bc16f856505ca007c012867b004600d421780130022018c15e8031806e0012009c003001e13d4003801303ed0096003818c803f000c00784f5000e007c1ce81370861007e17282d50496000c00784f5000e19ec0118035085e00ec588801386f60a440ba8352801f09f4003c003001e001400382010561001e00382ef001e001407780030026007c02e8025006209d2012c00f025e000a00fc00f01e1004e00382ef001e000c002812f006205fa007c003001e0fb42268013003e036c04e80cd03c1007e007844d09f60034aed806101e9004e007801309f6007c0014013800e003c2d080ef01d2069402481fa801f0ddc0098025001e073c0004013801e001c181816b0952129c06a80ef01d2004c271800306ee070c11d9991034e00cca54806d0706177c306896f1142024c09a403381b665b40b5825703ea1e5418b82dd00660e0c2ef860d12c625944b3926d24a22454a7d83b700de0e42019c03300de011407c403381b665b41c1831101b6177cac580f300a602241b980a8804b0214001400f8006021421b80070952061c074809b000e03bc2548437030e03a400180330476072c253801321b2095c14e8303092e0b1c18a8265001e009417181890176013c2968082806710dc00384a9030e00cc07780e9000601a4b08956d000e03a42548437030e026a034c43700d204dc0898063062901a606780912ad900a6040802880cf032401440659d7200a2030c74500fd016e1fe802880af1d143d940538e8a0812000c7450001012e1138028808b1d144fa4041870e00a201cd535005100d63a29126806713f401440318eee00a2016c76d005100ae3b28028804f1cb401440258d5200a2011c7450e7500863bf802880331de4014400f8d6a00a2005c7730051001e001800f07be001c16b81b9000a01ec0d884fd001618ac8c1801904c602b40e3401981ae0144021400f800e008432e800b05ae003c12c80d70c56103c00c4021800e002c16b800f04b2035c16c862b081e004c001866f08ba0fec1bb878b220a008427d80008043138c0108422801f00a400382d70c5a18ac0018005022e198433582b70d321a5c20c80db078a20143ee873901f1002e009800705ae30b4150800300460b64012800f0bd613ec315817100321174005401981f200a2007c00705ae008c16c80250006012c00382d700460b640128003001e070c009823d04fe090c00c8419014a0cbc09180412e8a0f8a00cc0130046001c16b82d9004a000c00781c3047a09fc014842309120064a308ed109c21f744fa401981b61a548288f9d1f8a434caeb803900310096007800705ae008c16c8013185a000c01583df036206e40e1823b0c060094002862b0062036c2d3806704e9003e00382d700260a84001800f09fa0f7c0d881b906aa3ea419d9807021d003e003801300460b5c16c8003047a09fc80b800f1f0d008e1308006801f00cc7f68fa9003208fa003c3770046001c001802901260ac2003c003004600a4049800f000e138c11e827f006a009c02086f1092a0bfc20c804501b6163c34a802d0705011611e80350386025418d80450097117400040459da2518411184e105d26002013c0130542090c0118003047a09fc0348029001e001c0e180350082000409c81cf004e0b7404a831b01f10106009800300fe108c39f90d5145a414a01ac2b50001008e00380030386004c27e83df05e6090c61680250046054406c824705ea1dbc00297fd0062011406d402380460bd4153812900a2071a011c23b0c06070c00280230eee0b6c01880db0b4e4bccb6c827480631ddc34d838921550096118823a80470c2c158400f8006001c11d800f05d26004122400f8006001c0e1800f0d1e008c01283df2ce2036c34d800505ea0a9a012c423004a08f415340258386029400040238d1e106427e80290d2a59c406d400f8006003c27e802500460ada012c00f09fa001c000402388ba0a9a007c003000e004c0e1800f07be0bcc12182b70eee48b4038819f004e05b2007c1c30052108c049800f212e016c052823c801f0fcc00040078026138c001802b07da13ec0148007001e008400680db0d2a008c02d8ff30c6a18ec33d8126804700ac1f6800309c6004c27d8007001e00841d19610804300a4049807f0e7e3e7cc678f7721aa0474347807908923f2443c9611044a0a6a007c007001e0fb4001807903c2099c0f1400f800e13ec0078f65013a003406d838b0006062cb08973303c1003e01584fb00fe0852003c02b005213ec1f685eb09c6) (ReplayFast.packedGroup 4 0x7ac410801300aa015c07240138bfa18ac0d591fa8003000421b800505ee0bbc0048007003205fcb1082748003001c0018461000604bc000813d07b202140048007014a0f72000c0072036000c09781c3014a0002007c01b1ee1002e00184f709ea0f841c140098016002422684670005002e00480070006003c009800b005a0e7498380390882476400e8437000a00dca2f80aa803b001c58180fa8027002421e8009000e00840f7800f0026091c004800700ca19840cc8027030a00743d3835105f90076003802880270024003800f00ca07bc001843d030e04b416c8041018a004c01380ef003a197405880b7067a059c0a180bf000a049415e809b2b32046a00ec1870682042c02f828d06e1004e0048012801f0024007844d000e066c001400f83de0024001808b080a016c092800f0b860d8c06d8005003a00b41228ed904020d2c83e83e5071e0e4200ec1ef0b860d8c004805b0116007c025801c803f0024092800503de0d8c045800702ce09dc009800b003e0b6c16f803707ee12da007c009001e002402d808b0046057c0cc40238012049402d808b03de001c1b18013001600740b38277003e0b6c16f84b7081a56a4018401f8012016c04581ef06a2063a00ec04f0529004e0038066801f016c04581ef0c0600b40158187048a))) (q (q (ReplayFast.packedGroup 3 0x422685eb0012001c001800d2bb5003e00780130002113417780e90012000c097804d0585003e00085eb05ee03a4077800700064ecc007862b0c7610fc0d58015260e1854297868304f606f2007c00101de003c2978529002a065c19c400f85ee00049d9844d0bfa03a400480070006003c00a801700220934106882100360da200ac5eb01de001c001828d037a1862007c00100060bdc9d985fd01de001c00a80471042006c1ce811b001d006e22685eb0012001c0018057001b003406d820703cd003e0038001089a000c1ce84f5001d004e000844d0bfa0bdc07480ef0006092410b8063017601f49d980110a5e) (ReplayFast.packedGroup 2 0x972007c00b087a0004003802901f6035c006824b086e12dc00480032bb2032c3c5804302de0194028400d801610f400380090031002e003800b04f9000600380090002003421e8378801b0004003803f00164242000c007000217ac18f80010bd6001c007800d16aa44aa006c0070002113417b800906d2)) (q (ReplayFast.packedGroup 1 0x17402c8010801b001c000800b087a12dc1ff8029001a10dc07d8009000a0ddc00780112c4205fa008c0070002002c01480fb0012000c04781310242) (ReplayFast.packedGroup 0 0xd000e00040058029086e03ec21e8009000600140bf945f0156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40203 : (runProg 6 (evenMask 217) (s40203,get4 s40203 0) p40203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h78 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3078 u64 64),(R Z7339 u16 16),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),Z4053,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z4972 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5678 u27 27),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z163,Z3353,(R Z7654 u30 30),Z163⟩,⟨Z990,(R (R (R Z4313 u22 22) u23 23) u87 87),Z990,Z990⟩,⟨Z1890,(R Z5152 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2605 113),Z6138,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3557,Z328,Z328⟩,⟨Z1143,Z4600,Z1143,Z1143⟩,⟨Z2080,Z5280,Z2080,Z2080⟩,⟨(R u102 Z2763 102),Z6648,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z480 u26 26),Z3795,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1410 u92 92),(R (R Z4816 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2243 43),(R Z5478 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2891 u128 128),Z6895,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3139 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z808,Z4116,Z808,Z808⟩,⟨(R u102 Z1768 102),Z5014,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2492 49),Z5757,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z185,Z3399,(R (R (R Z7704 u30 30) u64 64) u128 128),Z185⟩,⟨Z1006,(R (R (R Z4374 u23 23) u27 27) u87 87),Z1006,Z1006⟩,⟨(R u102 Z1981 102),(R Z5181 u78 78),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2653,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨Z357,Z3619,Z357,Z357⟩,⟨Z1239,Z4716,Z1239,Z1239⟩,⟨Z2100,(R (R Z5333 u23 23) u87 87),Z2100,Z2100⟩,⟨Z2792,Z6719,Z2792,Z2792⟩⟩,⟨⟨(R u43 Z525 43),Z3830,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1503 93),Z4861,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2275 107),(R (R (R Z5526 u23 23) u27 27) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2960,Z7050,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3205 u128 128),(R Z7448 u92 92),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4182 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5066 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z5804,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,(R Z7788 u30 30),(R u65 Z221 65)⟩,⟨Z1038,(R (R Z4413 u23 23) u87 87),Z1038,Z1038⟩,⟨Z2006,Z5206,Z2006,Z2006⟩,⟨Z2673,(R Z6364 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z385,Z3680,Z385,Z385⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z4753 u22 22) u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨Z2201,Z5379,Z2201,Z2201⟩,⟨(R Z2838 u87 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z587 u16 16),Z3873,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R Z4904 u78 78),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 Z2315 109),(R (R Z5555 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2988 90),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3260 u128 128),(R Z7526 u92 92),(R u65 Z125 65)⟩,⟨(R u90 Z927 90),Z4214,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1873,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z5962,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3501,(R (R Z7841 u64 64) u128 128),(R (R Z271 u22 22) u38 38)⟩,⟨Z1125,(R Z4509 u27 27),Z1125,Z1125⟩,⟨Z2048,(R (R Z5229 u23 23) u87 87),Z2048,Z2048⟩,⟨(R u113 Z2713 113),(R Z6542 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z401,Z3756,Z401,Z401⟩,⟨(R u90 Z1342 90),(R (R Z4785 u23 23) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2225 43),(R (R (R Z5427 u22 22) u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2865 u64 64),(R Z6843 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z3976,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1605,Z4935,Z1605,Z1605⟩,⟨(R u45 Z2333 45),(R (R Z5579 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3035 107),Z7285,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3101 u92 92) u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z750,(R (R Z4065 u23 23) u87 87),Z750,Z750⟩,⟨Z1678,(R (R Z4976 u23 23) u87 87),Z1678,Z1678⟩,⟨(R Z2457 u16 16),(R Z5693 u27 27),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z167,Z3373,(R (R Z7666 u64 64) u128 128),Z167⟩,⟨Z994,(R (R Z4321 u22 22) u27 27),Z994,Z994⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5159 u78 78),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2616 113),Z6174,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3582,Z335,Z335⟩,⟨Z1201,Z4676,Z1201,Z1201⟩,⟨Z2084,Z5300,Z2084,Z2084⟩,⟨Z2771,Z6678,Z2771,Z2771⟩⟩,⟨⟨(R u90 Z488 90),Z3811,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1431,(R (R Z4821 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u43 Z2247 43),(R Z5493 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2902 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3147 93) 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z812,(R (R (R Z4134 u23 23) u78 78) u87 87),Z812,Z812⟩,⟨Z1772,Z5023,Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z5778,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3417,(R (R (R Z7758 u64 64) u92 92) u128 128),Z189⟩,⟨Z1016,(R (R Z4384 u23 23) u87 87),Z1016,Z1016⟩,⟨(R u102 Z1985 102),(R Z5187 u78 78),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2661,Z6304,Z2661,Z2661⟩⟩,⟨⟨Z365,Z3635,Z365,Z365⟩,⟨Z1243,Z4735,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5337 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2810 u23 23),(R Z6739 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z547 107),Z3847,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1507 93),Z4866,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2294,(R (R (R Z5530 u23 23) u27 27) u87 87),Z2294,Z2294⟩,⟨(R Z2972 u26 26),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3209,(R Z7456 u30 30),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4189,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1841,(R Z5071 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2524 49),Z5812,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3463,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z4418 u23 23) u87 87),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2020,(R Z5213 u22 22),Z2020,Z2020⟩,⟨Z2677,(R (R Z6446 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z389,Z3686,Z389,Z389⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z4763 u78 78),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2205,Z5399,Z2205,Z2205⟩,⟨Z2843,Z6788,Z2843,Z2843⟩⟩,⟨⟨(R Z591 u16 16),Z3877,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1558 90),(R (R Z4909 u27 27) u78 78),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2320 109),(R (R Z5567 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2992 90),(R (R Z7171 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4232,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1877,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1877,Z1877⟩,⟨(R u113 Z2556 113),(R Z5990 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3517,(R (R Z7848 u64 64) u128 128),(R u102 Z283 102)⟩,⟨Z1130,Z4554,Z1130,Z1130⟩,⟨Z2056,(R (R Z5233 u23 23) u87 87),Z2056,Z2056⟩,⟨(R u113 Z2720 113),(R Z6562 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z405,Z3761,Z405,Z405⟩,⟨(R u90 Z1352 90),Z4795,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2229 107),(R (R Z5445 u22 22) u27 27),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2870,(R Z6850 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z3995 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1614 93),Z4942,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2356 109),(R (R Z5583 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3044 107),(R Z7295 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3105,(R (R Z7364 u16 16) u30 30),(R u65 Z23 65)⟩,⟨Z755,(R Z4076 u27 27),Z755,Z755⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4993 u27 27),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2479,(R Z5699 u27 27),Z2479,Z2479⟩⟩,⟨⟨Z175,Z3382,(R (R Z7677 u64 64) u128 128),Z175⟩,⟨Z998,(R Z4348 u22 22),Z998,Z998⟩,⟨(R u109 Z1931 109),(R Z5172 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2636,Z6206,Z2636,Z2636⟩⟩,⟨⟨Z348,Z3608,Z348,Z348⟩,⟨Z1221,Z4688,Z1221,Z1221⟩,⟨(R u102 Z2088 102),Z5308,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u102 Z2776 102),Z6694,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z500,Z3818,Z500,Z500⟩,⟨(R (R Z1435 u26 26) u27 27),(R (R Z4825 u23 23) u87 87),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u43 Z2251 43),(R Z5502 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2934 113),Z6976,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3163,Z7406,(R u1 Z41 1)⟩,⟨Z822,(R Z4150 u78 78),Z822,Z822⟩,⟨Z1781,Z5043,Z1781,Z1781⟩,⟨(R u113 Z2509 113),Z5783,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z193,Z3434,(R Z7776 u30 30),Z193⟩,⟨Z1022,(R (R Z4402 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u102 Z1989 102),(R Z5191 u78 78),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2665,Z6322,Z2665,Z2665⟩⟩,⟨⟨(R Z377 u16 16),Z3652,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1247,Z4742,Z1247,Z1247⟩,⟨Z2155,(R Z5360 u27 27),Z2155,Z2155⟩,⟨Z2819,Z6761,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z556 107),Z3859,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1514 93),Z4871,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2306 45),(R (R Z5545 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2978,(R (R Z7094 u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z88,(R Z3234 u64 64),(R (R Z7482 u64 64) u128 128),Z88⟩,⟨(R (R Z905 u22 22) u26 26),(R Z4194 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1856,(R Z5079 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z5848,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,(R (R Z7816 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4492 u27 27),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2032,(R Z5218 u22 22),Z2032,Z2032⟩,⟨(R u49 Z2682 49),Z6476,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z393,Z3710,Z393,Z393⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z4767 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2214 43),Z5411,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2850,(R Z6796 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,⟨Z1582,(R Z4916 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2324 109),(R (R Z5571 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3005 43),(R Z7182 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z149,Z3325,(R (R Z7577 u64 64) u128 128),Z149⟩,⟨Z971,(R (R Z4260 u23 23) u87 87),Z971,Z971⟩,⟨Z1881,(R (R Z5128 u27 27) u78 78),Z1881,Z1881⟩,⟨Z2575,Z6010,Z2575,Z2575⟩⟩,⟨⟨(R Z294 u78 78),Z3524,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1134,Z4568,Z1134,Z1134⟩,⟨Z2066,(R Z5252 u27 27),Z2066,Z2066⟩,⟨Z2734,(R Z6582 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z429,Z3765,Z429,Z429⟩,⟨(R (R u90 Z1356 90) u92 92),(R (R Z4801 u22 22) u27 27),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2234 107),(R (R Z5450 u22 22) u27 27),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2878,(R (R Z6873 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4012,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1630,(R (R Z4954 u22 22) u27 27),Z1630,Z1630⟩,⟨(R u109 Z2361 109),(R Z5663 u27 27),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,(R (R Z7310 u16 16) u92 92),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 Z3117 45),(R Z7383 u16 16),(R u65 Z27 65)⟩,⟨Z772,Z4100,Z772,Z772⟩,⟨Z1745,(R Z4999 u27 27),Z1745,Z1745⟩,⟨(R Z2485 u128 128),(R Z5706 u27 27),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z179,Z3393,Z7682,Z179⟩,⟨Z1002,(R Z4360 u22 22),Z1002,Z1002⟩,⟨(R u102 Z1975 102),(R Z5177 u78 78),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2647,(R (R Z6230 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R Z352 u87 87),Z3615,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1225 u22 22) u23 23),Z4699,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2092,(R (R (R Z5313 u22 22) u23 23) u87 87),Z2092,Z2092⟩,⟨(R u102 Z2780 102),(R (R Z6708 u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z4846 u27 27),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2271 107),(R Z5508 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2949,(R Z7004 u30 30),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3182 u30 30) u64 64),(R Z7425 u30 30),(R u1 Z45 1)⟩,⟨(R Z826 u78 78),(R Z4168 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),Z5054,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z5788,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3451,(R Z7783 u30 30),(R u1 Z201 1)⟩,⟨Z1031,(R (R Z4409 u23 23) u87 87),Z1031,Z1031⟩,⟨(R u102 Z1993 102),Z5199,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2669,Z6338,Z2669,Z2669⟩⟩,⟨⟨Z381,Z3658,Z381,Z381⟩,⟨(R Z1251 u87 87),Z4749,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2178,Z5375,Z2178,Z2178⟩,⟨Z2834,(R (R Z6769 u16 16) u92 92),Z2834,Z2834⟩⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨(R u93 Z1518 93),Z4887,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2311 45),(R (R Z5549 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2984,(R Z7131 u92 92),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3248,(R Z7503 u30 30),(R u65 Z115 65)⟩,⟨Z922,(R Z4205 u27 27),Z922,Z922⟩,⟨Z1862,(R (R Z5098 u22 22) u78 78),Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z5862,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z258,Z3495,Z7834,Z258⟩,⟨(R Z1091 u87 87),(R Z4500 u27 27),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2043,(R (R (R Z5223 u23 23) u27 27) u87 87),Z2043,Z2043⟩,⟨(R u49 Z2694 49),Z6518,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z397,Z3716,Z397,Z397⟩,⟨(R u90 Z1338 90),(R Z4772 u27 27),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2221 43),(R (R (R Z5422 u22 22) u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2859,(R Z6819 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R Z615 u92 92),Z3885,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1599 93),(R Z4922 u22 22),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2328 109),(R (R Z5575 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3021 u27 27),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩⟩,⟨⟨⟨Z159,Z3337,(R Z7646 u92 92),Z159⟩,⟨(R Z985 u87 87),Z4276,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1886,(R (R Z5135 u27 27) u78 78),Z1886,Z1886⟩,⟨(R u49 Z2588 49),Z6102,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z315,Z3547,Z315,Z315⟩,⟨Z1139,Z4580,Z1139,Z1139⟩,⟨(R u102 Z2076 102),Z5270,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R (R Z2757 u22 22) u38 38),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨Z1403,(R Z4810 u22 22),Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z5474 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2887 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4046,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z4964 u22 22),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5670 u27 27),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3074 u64 64),(R Z7332 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3092,(R Z7340 u16 16),(R u1 Z4 1)⟩,⟨(R Z747 u16 16),Z4055,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z4973 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5679 u27 27),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z164,Z3357,(R Z7655 u30 30),Z164⟩,⟨Z991,(R (R (R Z4314 u22 22) u23 23) u87 87),Z991,Z991⟩,⟨(R u45 Z1904 45),(R Z5154 u78 78),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2612 113),Z6158,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z330,Z3559,Z330,Z330⟩,⟨Z1145,Z4608,Z1145,Z1145⟩,⟨Z2081,Z5283,Z2081,Z2081⟩,⟨(R u102 Z2768 102),(R (R Z6650 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z482 u26 26),Z3799,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1411 u92 92),(R (R Z4817 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5479 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2892 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3141 93) 109),(R Z7392 u16 16),(R u65 Z32 65)⟩,⟨Z809,Z4120,Z809,Z809⟩,⟨(R u102 Z1769 102),Z5017,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2495 49),Z5758,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3403,(R (R Z7726 u64 64) u128 128),Z186⟩,⟨Z1007,(R (R (R Z4375 u23 23) u27 27) u87 87),Z1007,Z1007⟩,⟨(R u102 Z1982 102),(R Z5182 u78 78),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2654,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨Z359,Z3620,Z359,Z359⟩,⟨Z1240,Z4720,Z1240,Z1240⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5334 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2795,(R Z6722 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u43 Z530 43),Z3831,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1504 93),Z4863,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2276 107),(R (R (R Z5527 u23 23) u27 27) u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2963,(R (R Z7052 u64 64) u128 128),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3206 u128 128),(R Z7450 u92 92),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4184 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1830 107),(R Z5067 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),Z5805,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3458,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R Z1039 u92 92),(R (R Z4414 u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2008,Z5207,Z2008,Z2008⟩,⟨Z2674,(R Z6366 u30 30),Z2674,Z2674⟩⟩,⟨⟨Z386,Z3682,Z386,Z386⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨Z2202,Z5380,Z2202,Z2202⟩,⟨(R Z2839 u87 87),Z6779,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z588 u16 16),Z3874,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R Z4905 u78 78),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 Z2316 109),(R (R Z5556 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z7165,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3261 u128 128),(R Z7528 u92 92),(R u65 Z126 65)⟩,⟨Z928,Z4216,Z928,Z928⟩,⟨Z1874,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1874,Z1874⟩,⟨(R u113 Z2553 113),Z5970,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3503,Z7843,(R (R Z272 u22 22) u38 38)⟩,⟨Z1126,(R Z4510 u27 27),Z1126,Z1126⟩,⟨Z2049,(R (R Z5230 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u113 Z2714 113),(R Z6550 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z402,Z3758,Z402,Z402⟩,⟨(R u90 Z1343 90),(R Z4787 u27 27),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2226 107),(R (R (R Z5428 u22 22) u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2866 u64 64),(R Z6845 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 Z625 45),(R Z3980 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1608,Z4936,Z1608,Z1608⟩,⟨(R u45 Z2335 45),(R (R Z5580 u23 23) u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3037 107),(R (R Z7286 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3102 u92 92),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z19 65)⟩,⟨Z751,(R (R Z4066 u23 23) u87 87),Z751,Z751⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4977 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5695 u27 27),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z3375,Z7673,Z172⟩,⟨Z995,(R (R Z4322 u22 22) u27 27),Z995,Z995⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5161 u78 78),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2617 113),(R Z6194 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z341,Z3583,Z341,Z341⟩,⟨Z1218,Z4677,Z1218,Z1218⟩,⟨Z2085,Z5304,Z2085,Z2085⟩,⟨(R u102 Z2772 102),(R (R Z6686 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z489,Z3813,Z489,Z489⟩,⟨Z1432,(R (R Z4822 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u43 Z2248 43),(R Z5494 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2916,(R (R Z6958 u64 64) u128 128),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 (R u93 Z3150 93) 109),Z7399,(R u1 Z38 1)⟩,⟨Z813,(R (R (R Z4136 u23 23) u78 78) u87 87),Z813,Z813⟩,⟨Z1773,Z5026,Z1773,Z1773⟩,⟨(R u113 Z2506 113),Z5779,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3418,(R (R (R Z7762 u64 64) u92 92) u128 128),Z190⟩,⟨Z1018,(R (R Z4388 u23 23) u87 87),Z1018,Z1018⟩,⟨(R u102 Z1986 102),(R Z5188 u78 78),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2662,(R Z6310 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z366,Z3637,Z366,Z366⟩,⟨Z1244,(R (R Z4737 u23 23) u87 87),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5338 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2815,Z6745,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z548 107),Z3854,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1509 93),Z4867,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2973,(R Z7073 u30 30),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3210 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4190,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R Z5072 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z5816,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3464,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z4420 u23 23) u87 87),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2021,(R Z5215 u22 22),Z2021,Z2021⟩,⟨Z2678,(R (R Z6448 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z390,Z3688,Z390,Z390⟩,⟨(R u90 Z1283 90),(R Z4764 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2206,Z5405,Z2206,Z2206⟩,⟨Z2844,Z6790,Z2844,Z2844⟩⟩,⟨⟨Z593,Z3878,Z593,Z593⟩,⟨Z1560,(R Z4912 u78 78),Z1560,Z1560⟩,⟨(R u109 Z2321 109),(R (R Z5568 u23 23) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,(R (R Z7172 u64 64) u128 128),Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z139,Z3321,(R (R Z7556 u64 64) u128 128),Z139⟩,⟨(R Z959 u23 23),Z4240,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1878,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1878,Z1878⟩,⟨(R u113 Z2557 113),(R Z5992 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3519,(R (R Z7850 u64 64) u128 128),(R u102 Z286 102)⟩,⟨Z1131,Z4556,Z1131,Z1131⟩,⟨Z2057,(R (R Z5234 u23 23) u87 87),Z2057,Z2057⟩,⟨(R u113 Z2725 113),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1353 90),Z4796,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2230 107),(R (R Z5447 u22 22) u27 27),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2872,(R Z6851 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z3996 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1617,Z4946,Z1617,Z1617⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z5584 u23 23) u87 87),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u107 Z3045 107),(R Z7302 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3108 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z758,Z4082,Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4995 u27 27),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2482 u128 128),(R Z5700 u27 27),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z176,Z3385,Z7678,Z176⟩,⟨Z999,(R Z4350 u22 22),Z999,Z999⟩,⟨(R u102 Z1970 102),(R Z5173 u78 78),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2637,Z6214,Z2637,Z2637⟩⟩,⟨⟨(R Z349 u87 87),Z3609,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1222 u22 22) u23 23),Z4692,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u102 Z2089 102),Z5309,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u102 Z2777 102),Z6696,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u90 Z501 90),Z3821,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1436 u26 26) u27 27),(R Z4839 u27 27),(R (R Z1436 u26 26) u27 27),(R (R Z1436 u26 26) u27 27)⟩,⟨(R u43 Z2252 43),(R Z5503 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2942,(R (R Z6981 u64 64) u128 128),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3179 u64 64),Z7408,(R u1 Z42 1)⟩,⟨Z823,(R Z4152 u78 78),Z823,Z823⟩,⟨Z1784,Z5046,Z1784,Z1784⟩,⟨(R u113 Z2510 113),Z5784,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3436,(R Z7777 u30 30),Z194⟩,⟨Z1025,(R (R Z4404 u23 23) u87 87),Z1025,Z1025⟩,⟨(R u102 Z1990 102),(R Z5192 u78 78),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2666,Z6330,Z2666,Z2666⟩⟩,⟨⟨(R Z378 u16 16),Z3653,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1248 u87 87),Z4744,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2175,(R Z5361 u27 27),Z2175,Z2175⟩,⟨Z2821,(R (R Z6763 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z557 107),Z3860,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1515 93),Z4872,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2308 45),(R (R Z5546 u23 23) u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2979 90),(R Z7108 u92 92),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3235 u64 64),(R (R Z7487 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R Z906 u22 22),(R Z4196 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1858,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z5852,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3489,(R (R Z7826 u64 64) u128 128),Z244⟩,⟨(R u93 Z1076 93),(R Z4493 u27 27),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2035,(R Z5219 u22 22),Z2035,Z2035⟩,⟨(R u49 Z2686 49),(R (R Z6490 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z394,Z3712,Z394,Z394⟩,⟨(R u93 Z1292 93),Z4768,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2216 43),Z5413,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2852,Z6801,Z2852,Z2852⟩⟩,⟨⟨(R Z612 u92 92),Z3882,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),(R Z4918 u78 78),(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u109 Z2325 109),(R (R Z5572 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3007 43),(R Z7183 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z152,Z3326,(R Z7600 u30 30),Z152⟩,⟨Z982,(R Z4268 u27 27),Z982,Z982⟩,⟨Z1882,(R (R Z5131 u27 27) u78 78),Z1882,Z1882⟩,⟨(R u49 Z2576 49),Z6018,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3525,Z300,Z300⟩,⟨Z1135,Z4572,Z1135,Z1135⟩,⟨Z2067,(R Z5253 u27 27),Z2067,Z2067⟩,⟨Z2736,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z437 65),Z3767,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z4806 u22 22),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2236 107),(R (R Z5451 u22 22) u27 27),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2879,Z6875,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4016,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z4960 u22 22),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z5665 u27 27),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3061,(R Z7315 u16 16),Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3119 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z773,Z4105,Z773,Z773⟩,⟨(R Z1754 u38 38),(R Z5000 u27 27),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2486 u128 128),(R Z5707 u27 27),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z181,Z3394,(R (R Z7684 u64 64) u128 128),Z181⟩,⟨Z1003,(R Z4362 u22 22),Z1003,Z1003⟩,⟨(R u102 Z1976 102),(R Z5178 u78 78),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2648,(R (R Z6258 u16 16) u30 30),Z2648,Z2648⟩⟩,⟨⟨Z353,Z3616,Z353,Z353⟩,⟨(R Z1226 u23 23),Z4704,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2093,(R (R (R Z5328 u23 23) u27 27) u87 87),Z2093,Z2093⟩,⟨Z2782,(R (R Z6710 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u43 Z516 43),Z3827,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1494 93),(R Z4847 u27 27),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2272 107),(R (R (R Z5522 u23 23) u27 27) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2952,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3184 u30 30) u64 64),Z7429,(R u65 Z62 65)⟩,⟨(R Z827 u78 78),(R Z4172 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1818 107),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z5796,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3452,(R Z7784 u30 30),(R u1 Z205 1)⟩,⟨Z1034,(R (R Z4410 u23 23) u87 87),Z1034,Z1034⟩,⟨(R u102 Z1994 102),Z5203,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2670,(R (R Z6346 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z382,Z3660,Z382,Z382⟩,⟨(R Z1252 u87 87),Z4750,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2195,Z5376,Z2195,Z2195⟩,⟨(R Z2835 u87 87),(R (R Z6770 u16 16) u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z573,Z3864,Z573,Z573⟩,⟨(R u93 (R u90 Z1546 90) 93),Z4899,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 Z2312 45),(R (R Z5550 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2985 90),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3252,Z7507,(R u65 Z116 65)⟩,⟨(R u90 Z923 90),(R Z4206 u27 27),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1863,(R (R Z5101 u22 22) u78 78),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z5866,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3496,(R (R Z7836 u64 64) u128 128),(R Z268 u22 22)⟩,⟨Z1122,(R Z4505 u27 27),Z1122,Z1122⟩,⟨Z2044,(R (R Z5225 u23 23) u87 87),Z2044,Z2044⟩,⟨(R u49 Z2700 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z398,Z3719,Z398,Z398⟩,⟨(R u90 Z1339 90),Z4774,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2222 43),(R (R (R Z5424 u22 22) u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2861 u64 64),(R Z6820 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z616 u92 92),Z3886,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1601 93),(R (R Z4923 u23 23) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2329,(R (R Z5576 u23 23) u87 87),Z2329,Z2329⟩,⟨(R u107 Z3028 107),(R (R Z7237 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z160,Z3339,(R Z7647 u92 92),Z160⟩,⟨Z986,Z4298,Z986,Z986⟩,⟨Z1887,(R (R Z5136 u27 27) u78 78),Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R Z6106 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z318,Z3550,Z318,Z318⟩,⟨Z1140,Z4582,Z1140,Z1140⟩,⟨(R u102 Z2077 102),Z5274,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R (R Z2759 u22 22) u38 38),Z6622,(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨Z466,Z3774,Z466,Z466⟩,⟨(R Z1407 u92 92),(R Z4811 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2240 107),(R Z5475 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2888 u128 128),Z6889,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4048,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1653,(R Z4965 u22 22),Z1653,Z1653⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5671 u27 27),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3075 u64 64),(R (R Z7333 u16 16) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3099 u128 128),(R Z7341 u16 16),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),Z4056,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1675 u128 128),(R (R Z4974 u23 23) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2435,(R Z5687 u27 27),Z2435,Z2435⟩⟩,⟨⟨Z165,Z3359,(R (R (R Z7659 u30 30) u64 64) u128 128),Z165⟩,⟨Z992,(R (R (R Z4315 u22 22) u23 23) u87 87),Z992,Z992⟩,⟨(R u45 Z1905 45),(R Z5156 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2613 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z3560,Z331,Z331⟩,⟨Z1146,Z4616,Z1146,Z1146⟩,⟨Z2082,Z5296,Z2082,Z2082⟩,⟨Z2769,(R (R Z6672 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z483 u26 26),Z3800,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1412,(R (R Z4819 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2245 43),(R Z5480 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2893,(R (R Z6923 u16 16) u30 30),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3143 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z810,(R Z4124 u78 78),Z810,Z810⟩,⟨(R u102 Z1770 102),Z5018,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2496 49),Z5760,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z187,Z3412,(R (R Z7736 u30 30) u92 92),Z187⟩,⟨Z1008,(R (R (R Z4376 u23 23) u27 27) u87 87),Z1008,Z1008⟩,⟨(R u102 Z1983 102),(R Z5183 u78 78),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2659,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z360,Z3632,Z360,Z360⟩,⟨Z1241,Z4732,Z1241,Z1241⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5335 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2801,(R (R Z6730 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z542 107),Z3835,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1505 93),Z4864,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2277 107),(R (R (R Z5528 u23 23) u27 27) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2968 u26 26),(R (R Z7059 u16 16) u30 30),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3207 u128 128),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4186 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z5068 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z5806,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,(R Z7791 u30 30),(R u65 Z226 65)⟩,⟨(R Z1040 u92 92),(R (R Z4415 u23 23) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2017,(R (R (R Z5208 u22 22) u23 23) u87 87),Z2017,Z2017⟩,⟨Z2675,Z6370,Z2675,Z2675⟩⟩,⟨⟨Z387,Z3683,Z387,Z387⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z4756 u27 27) u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2203,Z5381,Z2203,Z2203⟩,⟨Z2840,Z6781,Z2840,Z2840⟩⟩,⟨⟨Z589,Z3875,Z589,Z589⟩,⟨(R u93 Z1554 93),(R (R Z4906 u22 22) u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2317 109),(R (R Z5558 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2990 90),(R (R Z7166 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3262 u128 128),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z127 65)⟩,⟨Z932,Z4220,Z932,Z932⟩,⟨Z1875,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2554 113),Z5972,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3505,(R (R Z7845 u64 64) u128 128),(R (R Z273 u22 22) u38 38)⟩,⟨Z1127,(R Z4511 u27 27),Z1127,Z1127⟩,⟨Z2054,(R (R Z5231 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u113 Z2718 113),(R Z6552 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z403,Z3759,Z403,Z403⟩,⟨(R u90 Z1350 90),Z4789,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2227 107),(R (R (R Z5429 u22 22) u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2867,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z3993 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1610 93),(R (R Z4938 u23 23) u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2336 45),(R (R Z5581 u23 23) u87 87),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3041 107),(R (R Z7291 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3103 u92 92) u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z20 65)⟩,⟨Z752,(R (R Z4067 u23 23) u87 87),Z752,Z752⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4978 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5696 u27 27),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z173,Z3378,Z7674,Z173⟩,⟨Z996,(R (R Z4323 u22 22) u27 27),Z996,Z996⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5163 u78 78),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2626,(R Z6198 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z344,Z3585,Z344,Z344⟩,⟨Z1219,Z4679,Z1219,Z1219⟩,⟨(R u102 Z2086 102),Z5305,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u102 Z2774 102),(R (R Z6688 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u90 Z495 90),Z3816,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1433,(R (R Z4823 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u43 Z2249 43),(R Z5495 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2921 113),(R Z6972 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 (R u93 Z3151 93) 109),(R Z7401 u92 92),(R u1 Z39 1)⟩,⟨Z820,(R (R Z4142 u27 27) u78 78),Z820,Z820⟩,⟨(R u102 Z1774 102),Z5036,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2507 113),Z5781,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z3432,(R (R (R Z7767 u64 64) u92 92) u128 128),Z191⟩,⟨Z1019,(R (R Z4396 u23 23) u87 87),Z1019,Z1019⟩,⟨(R u102 Z1987 102),(R Z5189 u78 78),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2663,(R Z6312 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z369,Z3639,Z369,Z369⟩,⟨Z1245,(R Z4739 u27 27),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5339 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2816,(R (R Z6747 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z551 107),Z3855,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1510 93),Z4869,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2300 45),(R (R Z5542 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2975,(R (R Z7081 u64 64) u128 128),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3211,(R (R Z7478 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4192,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z5839,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R (R Z7802 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4474 u27 27),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2022,(R Z5216 u22 22),Z2022,Z2022⟩,⟨Z2679,(R Z6456 u92 92),Z2679,Z2679⟩⟩,⟨⟨Z391,Z3707,Z391,Z391⟩,⟨(R u90 Z1284 90),(R Z4765 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2212 43),Z5408,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2846,(R (R Z6792 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,⟨(R u90 Z1563 90),(R Z4914 u78 78),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2322 109),(R (R Z5569 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R Z7176 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,Z3322,Z7558,Z141⟩,⟨(R Z960 u27 27),Z4252,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1879,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R Z5994 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3521,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1132,Z4562,Z1132,Z1132⟩,⟨Z2058,(R Z5248 u27 27),Z2058,Z2058⟩,⟨(R u113 Z2726 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 Z1354 90) u92 92),Z4798,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z5448 u22 22) u27 27),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2873,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z659 109),(R Z4004 u27 27),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1623 u87 87),Z4947,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2358 109),(R (R Z5585 u23 23) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3047,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3111 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z764,Z4084,Z764,Z764⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4996 u27 27),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,(R Z5701 u27 27),Z2483,Z2483⟩⟩,⟨⟨Z177,Z3388,Z7679,Z177⟩,⟨Z1000,(R Z4352 u22 22),Z1000,Z1000⟩,⟨(R u102 Z1972 102),(R Z5174 u78 78),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2645,Z6218,Z2645,Z2645⟩⟩,⟨⟨(R Z350 u87 87),Z3613,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4696,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u102 Z2090 102),Z5311,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2778,(R (R Z6698 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u90 Z505 90),Z3823,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z4840 u27 27),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u107 Z2269 107),(R Z5504 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,(R Z6995 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3180 u30 30) u64 64),(R (R Z7410 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z824 u78 78),(R Z4156 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1789 43),Z5049,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z5786,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3437,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1027,(R (R Z4406 u23 23) u87 87),Z1027,Z1027⟩,⟨(R u102 Z1991 102),(R (R Z5194 u23 23) u87 87),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2667,Z6332,Z2667,Z2667⟩⟩,⟨⟨(R Z379 u16 16),Z3654,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1249 u87 87),Z4745,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2176,(R Z5362 u27 27),Z2176,Z2176⟩,⟨Z2827,(R Z6765 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z558 107),Z3861,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1516 93),Z4873,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2309 45),(R (R Z5547 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2982 90),Z7112,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3236 u64 64),(R (R Z7500 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z4198 u23 23) u87 87),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1859,(R (R (R Z5090 u22 22) u27 27) u78 78),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z5857,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3491,(R (R Z7831 u64 64) u128 128),Z247⟩,⟨(R u93 Z1077 93),(R Z4495 u27 27),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2038,(R Z5220 u22 22),Z2038,Z2038⟩,⟨(R u49 Z2687 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z395,Z3713,Z395,Z395⟩,⟨(R u93 Z1293 93),(R Z4769 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2217 43),(R (R (R (R Z5419 u22 22) u23 23) u27 27) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2853,Z6803,Z2853,Z2853⟩⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),(R Z4919 u78 78),(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u109 Z2326 109),(R (R Z5573 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3011 43),(R Z7185 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z157,Z3327,(R (R (R Z7604 u30 30) u64 64) u128 128),Z157⟩,⟨(R Z983 u87 87),Z4273,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1884,(R (R Z5132 u27 27) u78 78),Z1884,Z1884⟩,⟨(R u49 Z2579 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z3545,Z302,Z302⟩,⟨Z1136,Z4574,Z1136,Z1136⟩,⟨Z2068,(R Z5256 u27 27),Z2068,Z2068⟩,⟨Z2745,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z440 65),Z3769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1358 90),(R Z4808 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2237 107),(R (R Z5452 u22 22) u27 27),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2882,(R (R Z6877 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4036,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z4961 u22 22),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5667 u27 27),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3067,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 Z3134 109),(R Z7388 u16 16),(R u65 Z29 65)⟩,⟨Z774,Z4107,Z774,Z774⟩,⟨Z1755,(R Z5001 u27 27),Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z5754,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z182,Z3395,(R (R Z7686 u64 64) u128 128),Z182⟩,⟨Z1004,(R Z4364 u22 22),Z1004,Z1004⟩,⟨(R u102 Z1979 102),(R Z5179 u78 78),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2650,(R Z6270 u16 16),Z2650,Z2650⟩⟩,⟨⟨Z354,Z3617,Z354,Z354⟩,⟨(R Z1227 u22 22),Z4706,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2094,(R (R Z5330 u23 23) u87 87),Z2094,Z2094⟩,⟨Z2787,(R (R Z6712 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),Z3828,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1497 93),(R Z4848 u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2273 107),(R (R (R Z5523 u23 23) u27 27) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2957,(R (R Z7030 u64 64) u128 128),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3189,(R (R Z7433 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z829 u78 78),(R Z4174 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1819 107),(R Z5063 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z5800,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3454,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R Z1036 u92 92),(R (R Z4411 u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1995 102),Z5204,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2671,(R (R Z6348 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z383,Z3661,Z383,Z383⟩,⟨Z1253,(R Z4751 u78 78),Z1253,Z1253⟩,⟨Z2198,Z5377,Z2198,Z2198⟩,⟨(R Z2836 u87 87),(R Z6774 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,⟨(R u93 Z1547 93),Z4902,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2313 109),(R (R Z5553 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,(R Z7139 u30 30),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3255,(R (R Z7511 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u90 Z924 90),(R Z4207 u27 27),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1866,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z5868,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3498,Z7837,(R Z269 u38 38)⟩,⟨Z1123,(R Z4507 u27 27),Z1123,Z1123⟩,⟨Z2046,(R (R Z5226 u23 23) u87 87),Z2046,Z2046⟩,⟨(R u113 Z2708 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z399,Z3733,Z399,Z399⟩,⟨(R u90 Z1340 90),Z4781,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2223 43),(R (R (R Z5425 u22 22) u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2862 u64 64),Z6824,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z617 u92 92),(R Z3926 u27 27),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1602 93),(R Z4925 u27 27),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2330 45),(R (R Z5577 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3031 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z161,Z3351,(R (R (R Z7651 u64 64) u92 92) u128 128),Z161⟩,⟨(R Z988 u87 87),Z4299,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1888,(R (R Z5137 u27 27) u78 78),Z1888,Z1888⟩,⟨(R u113 Z2603 113),Z6110,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3551,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1141,Z4584,Z1141,Z1141⟩,⟨(R u102 Z2078 102),Z5275,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R (R Z2760 u22 22) u38 38),(R (R Z6628 u64 64) u128 128),(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩⟩,⟨⟨Z472,Z3793,Z472,Z472⟩,⟨(R Z1408 u92 92),(R Z4812 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5476 u22 22),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2889,(R Z6891 u92 92),Z2889,Z2889⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4050 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1659,(R (R (R Z4967 u23 23) u27 27) u87 87),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5673 u27 27),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3076,(R (R Z7334 u16 16) u30 30),Z3076,Z3076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3100 u92 92) u128 128),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z749 u16 16),(R Z4062 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z4975 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2456 u64 64),(R Z5692 u27 27),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z166,Z3372,Z7662,Z166⟩,⟨Z993,(R (R (R Z4316 u22 22) u23 23) u87 87),Z993,Z993⟩,⟨(R Z1913 u38 38),(R Z5158 u78 78),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u113 Z2614 113),(R Z6172 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z333,Z3581,Z333,Z333⟩,⟨Z1147,Z4620,Z1147,Z1147⟩,⟨Z2083,Z5299,Z2083,Z2083⟩,⟨(R u102 Z2770 102),Z6674,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3810,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1430,(R (R Z4820 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R Z5491 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u49 Z2898 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3145 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z811,(R (R Z4132 u22 22) u78 78),Z811,Z811⟩,⟨Z1771,Z5019,Z1771,Z1771⟩,⟨(R u49 Z2499 49),Z5769,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z188,Z3415,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z188⟩,⟨Z1009,(R (R Z4382 u23 23) u87 87),Z1009,Z1009⟩,⟨(R u102 Z1984 102),(R Z5185 u78 78),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2660,Z6296,Z2660,Z2660⟩⟩,⟨⟨Z363,Z3633,Z363,Z363⟩,⟨Z1242,(R Z4733 u78 78),Z1242,Z1242⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5336 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2804,Z6736,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z545 107),Z3842,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1506 93),Z4865,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2278 107),(R (R (R Z5529 u23 23) u27 27) u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z2970 u26 26),(R Z7062 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3208 u128 128),(R Z7455 u30 30),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4188 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R Z5069 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z5807,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3462,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R Z1041 u92 92),(R (R Z4416 u23 23) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2018,(R (R Z5210 u22 22) u27 27),Z2018,Z2018⟩,⟨Z2676,(R (R Z6398 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z388,Z3684,Z388,Z388⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4758 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2204,Z5384,Z2204,Z2204⟩,⟨Z2841,(R Z6783 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R Z590 u16 16),Z3876,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1556 90),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2319 109),(R (R Z5566 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2991 90),(R (R Z7169 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3263,(R Z7534 u30 30),(R u65 Z128 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4230,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1876,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1876,Z1876⟩,⟨(R u113 Z2555 113),Z5984,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3506,(R (R Z7847 u64 64) u128 128),(R u102 Z277 102)⟩,⟨Z1128,(R Z4512 u27 27),Z1128,Z1128⟩,⟨Z2055,(R (R Z5232 u23 23) u87 87),Z2055,Z2055⟩,⟨(R u113 Z2719 113),(R Z6554 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z404,Z3760,Z404,Z404⟩,⟨(R u90 Z1351 90),Z4793,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2228 107),(R (R (R Z5430 u22 22) u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2869,(R Z6849 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z3994 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1611 93),(R Z4940 u27 27),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2339 45),(R (R Z5582 u23 23) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u107 Z3042 107),(R Z7293 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3104 u92 92) u128 128),(R (R Z7362 u16 16) u30 30),(R u65 Z22 65)⟩,⟨Z753,(R (R Z4068 u23 23) u87 87),Z753,Z753⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4992 u27 27),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5697 u27 27),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3380,Z7675,Z174⟩,⟨Z997,(R (R Z4324 u22 22) u27 27),Z997,Z997⟩,⟨(R u109 Z1930 109),(R Z5164 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z6202,Z2628,Z2628⟩⟩,⟨⟨(R Z347 u87 87),Z3586,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1220,Z4680,Z1220,Z1220⟩,⟨(R u102 Z2087 102),Z5306,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2775,Z6690,Z2775,Z2775⟩⟩,⟨⟨(R u90 Z499 90),Z3817,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1434 u26 26) u27 27),(R (R Z4824 u23 23) u87 87),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u43 Z2250 43),(R Z5499 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2928 113),(R Z6973 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3158,(R Z7402 u30 30),(R u1 Z40 1)⟩,⟨Z821,(R (R Z4144 u27 27) u78 78),Z821,Z821⟩,⟨(R u102 Z1775 102),Z5042,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2508 113),Z5782,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z192,Z3433,(R (R (R Z7775 u30 30) u64 64) u128 128),Z192⟩,⟨Z1021,(R (R Z4400 u23 23) u87 87),Z1021,Z1021⟩,⟨(R u102 Z1988 102),(R Z5190 u78 78),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2664,(R Z6314 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z372,Z3641,Z372,Z372⟩,⟨Z1246,Z4741,Z1246,Z1246⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5353 u27 27),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2818,(R Z6748 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z554 107),Z3858,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1513 93),Z4870,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2301 45),(R (R Z5544 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2976 90),(R Z7086 u30 30),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨Z87,(R Z3232 u64 64),Z7480,Z87⟩,⟨(R (R Z904 u22 22) u26 26),(R Z4193 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1853,(R (R Z5076 u27 27) u78 78),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z5840,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3467,(R (R Z7807 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4480 u27 27),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2029,(R Z5217 u22 22),Z2029,Z2029⟩,⟨Z2680,(R Z6458 u30 30),Z2680,Z2680⟩⟩,⟨⟨Z392,Z3708,Z392,Z392⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z4766 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u43 Z2213 43),Z5410,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2847,Z6794,Z2847,Z2847⟩⟩,⟨⟨Z602,Z3880,Z602,Z602⟩,⟨Z1572,(R Z4915 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R (R Z5570 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3002 43),(R (R Z7178 u16 16) u92 92),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z146,Z3324,(R (R Z7565 u64 64) u128 128),Z146⟩,⟨Z970,(R (R Z4258 u23 23) u87 87),Z970,Z970⟩,⟨Z1880,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1880,Z1880⟩,⟨Z2574,Z6002,Z2574,Z2574⟩⟩,⟨⟨(R u102 Z292 102),Z3522,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1133,Z4566,Z1133,Z1133⟩,⟨Z2059,(R Z5249 u27 27),Z2059,Z2059⟩,⟨Z2731,(R Z6572 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3764,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1355 90) u92 92),(R (R (R Z4799 u22 22) u23 23) u87 87),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2233 107),(R (R Z5449 u22 22) u27 27),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2876,(R (R Z6862 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4010,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1625,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1625,Z1625⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z5586 u23 23) u87 87),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3052,(R Z7308 u16 16),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3113 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z767,Z4088,Z767,Z767⟩,⟨Z1731,(R Z4997 u27 27),Z1731,Z1731⟩,⟨(R Z2484 u128 128),(R Z5705 u27 27),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z178,Z3392,(R (R Z7681 u64 64) u128 128),Z178⟩,⟨Z1001,(R Z4356 u22 22),Z1001,Z1001⟩,⟨(R u102 Z1973 102),(R Z5176 u78 78),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2646,Z6226,Z2646,Z2646⟩⟩,⟨⟨(R Z351 u87 87),Z3614,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1224 u22 22) u23 23),Z4697,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u102 Z2091 102),Z5312,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u102 Z2779 102),(R (R Z6706 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z507 u78 78),Z3825,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1438 u27 27),(R Z4844 u27 27),(R Z1438 u27 27),(R Z1438 u27 27)⟩,⟨(R u107 Z2270 107),(R Z5507 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2947,(R Z7003 u30 30),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3181 u30 30) u64 64),(R Z7424 u92 92),(R u1 Z44 1)⟩,⟨(R Z825 u78 78),(R Z4166 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u43 Z1801 43),Z5050,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2512 113),Z5787,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3439,(R Z7782 u30 30),(R u1 Z200 1)⟩,⟨Z1028,(R (R Z4408 u23 23) u87 87),Z1028,Z1028⟩,⟨(R u102 Z1992 102),(R Z5196 u27 27),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2668,Z6334,Z2668,Z2668⟩⟩,⟨⟨Z380,Z3656,Z380,Z380⟩,⟨(R Z1250 u87 87),Z4748,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2177,Z5373,Z2177,Z2177⟩,⟨Z2830,(R Z6767 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z559,Z3862,Z559,Z559⟩,⟨(R u93 Z1517 93),Z4874,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2310 45),(R (R Z5548 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2983,(R (R Z7117 u64 64) u128 128),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3237,(R Z7502 u92 92),(R u1 Z100 1)⟩,⟨(R u90 Z920 90),(R (R Z4200 u23 23) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1861,(R (R Z5093 u22 22) u78 78),Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z5859,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z249,Z3493,Z7833,Z249⟩,⟨(R u93 Z1088 93),(R Z4496 u27 27),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2041,(R Z5221 u22 22),Z2041,Z2041⟩,⟨(R u49 Z2688 49),Z6502,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z396,Z3715,Z396,Z396⟩,⟨(R u93 Z1299 93),(R (R Z4770 u23 23) u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2218 43),(R (R (R Z5421 u22 22) u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2856,(R (R Z6805 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z614 u92 92),Z3884,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),(R Z4920 u78 78),(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨(R u109 Z2327 109),(R (R Z5574 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3016 43),(R Z7186 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z158,Z3328,(R (R Z7642 u64 64) u128 128),Z158⟩,⟨(R Z984 u87 87),Z4275,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1885,(R (R Z5133 u27 27) u78 78),Z1885,Z1885⟩,⟨(R u49 Z2586 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z309,Z3546,Z309,Z309⟩,⟨Z1137,Z4576,Z1137,Z1137⟩,⟨Z2069,(R Z5257 u27 27),Z2069,Z2069⟩,⟨(R Z2756 u22 22),(R (R (R Z6599 u30 30) u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z455,Z3771,Z455,Z455⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z4809 u22 22),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u107 Z2238 107),(R (R Z5453 u22 22) u27 27),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2885,(R (R Z6882 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z693 u16 16),Z4044,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4963 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5669 u27 27),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 Z3137 109),(R Z7389 u16 16),(R u65 Z30 65)⟩,⟨Z776,Z4108,Z776,Z776⟩,⟨(R Z1756 u38 38),Z5012,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2491 49),Z5756,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z184,Z3397,(R (R (R Z7696 u64 64) u92 92) u128 128),Z184⟩,⟨Z1005,(R (R (R Z4373 u23 23) u27 27) u87 87),Z1005,Z1005⟩,⟨(R u102 Z1980 102),(R Z5180 u78 78),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2651,(R Z6272 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z356,Z3618,Z356,Z356⟩,⟨Z1238,Z4708,Z1238,Z1238⟩,⟨Z2095,(R (R Z5331 u23 23) u87 87),Z2095,Z2095⟩,⟨Z2789,Z6713,Z2789,Z2789⟩⟩,⟨⟨(R u43 Z521 43),Z3829,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1501 93),Z4859,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2274 107),(R (R (R Z5525 u23 23) u27 27) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2958,(R (R Z7035 u64 64) u128 128),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3202,(R (R Z7444 u30 30) u92 92),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4176 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R Z5064 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z5803,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3455,(R Z7787 u30 30),(R u1 Z207 1)⟩,⟨(R Z1037 u92 92),(R (R Z4412 u23 23) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1996,Z5205,Z1996,Z1996⟩,⟨Z2672,Z6356,Z2672,Z2672⟩⟩,⟨⟨Z384,Z3670,Z384,Z384⟩,⟨Z1254,(R Z4752 u78 78),Z1254,Z1254⟩,⟨Z2200,Z5378,Z2200,Z2200⟩,⟨(R Z2837 u87 87),(R Z6776 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z586 u16 16),Z3868,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1549 93),Z4903,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2314 109),(R (R Z5554 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2987 90),(R Z7140 u30 30),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3258 u128 128),(R (R Z7522 u30 30) u92 92),(R u65 Z118 65)⟩,⟨(R u90 Z926 90),(R Z4208 u27 27),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1869,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z5871,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3500,(R (R Z7839 u64 64) u128 128),(R (R Z270 u22 22) u38 38)⟩,⟨Z1124,(R Z4508 u27 27),Z1124,Z1124⟩,⟨Z2047,(R (R Z5228 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u113 Z2712 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z400,Z3735,Z400,Z400⟩,⟨(R u90 Z1341 90),Z4783,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2224 43),(R (R (R Z5426 u22 22) u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2864 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z618,Z3970,Z618,Z618⟩,⟨Z1604,Z4932,Z1604,Z1604⟩,⟨(R u45 Z2332 45),(R (R Z5578 u23 23) u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3033 107),Z7276,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z162,Z3352,(R Z7653 u30 30),Z162⟩,⟨Z989,Z4300,Z989,Z989⟩,⟨Z1889,(R Z5151 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z6136 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3553,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1142,Z4588,Z1142,Z1142⟩,⟨(R u102 Z2079 102),Z5276,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2762,Z6638,Z2762,Z2762⟩⟩,⟨⟨Z477,Z3794,Z477,Z477⟩,⟨(R Z1409 u92 92),(R (R (R Z4814 u23 23) u27 27) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2242,(R Z5477 u22 22),Z2242,Z2242⟩,⟨(R Z2890 u128 128),(R Z6892 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z724,(R Z4052 u78 78),Z724,Z724⟩,⟨(R Z1672 u92 92),(R (R Z4969 u23 23) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5674 u27 27),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3077 u64 64),(R Z7338 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40203 ok40203)
