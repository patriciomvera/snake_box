import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s41067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1085498367650955440) (lf 7010510420318724866056) (lf 57349)) (node (lf 3959676955) (lf 3473791) (lf 3959676955) (lf 3959676955)) (node (lf 35737953542185) (lf 14227767324) (lf 35737953542185) (lf 35737953542185)) (node (lf 8855446076609906933904) (lf 131956428636256) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 40134926016521) (lf 16980599029) (lf 8781478918390379118604) (lf 40134926016521)) (node (lf 22542605918217) (lf 927853686511222860) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956087) (lf 1008908577555300392) (lf 69823350956087) (lf 69823350956087)) (node (lf 761931) (lf 1098994316951322636) (lf 761931) (lf 761931))) (node (node (lf 2080497675) (lf 3490077) (lf 828752498637864996) (lf 2080497675)) (node (lf 7449485327) (lf 7600959357463881646096) (lf 7449485327) (lf 7449485327)) (node (lf 40136939708425) (lf 138550008840236) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 950356289538883622) (lf 1925349) (lf 1925349))) (node (node (lf 46731190509587) (lf 3359055) (lf 9002839868166017318962) (lf 46731190509587)) (node (lf 3825639445) (lf 4295295004) (lf 3825639445) (lf 3825639445)) (node (lf 61028331806735) (lf 131953878499386) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960523) (lf 950373882933149752) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 1204363) (lf 13724936101522781798452) (lf 7674647250169005228040) (lf 1204363)) (node (lf 12819095707) (lf 286748) (lf 12819095707) (lf 12819095707)) (node (lf 4228341803) (lf 954849988058611742) (lf 4228341803) (lf 4228341803)) (node (lf 119311307415701) (lf 1004393985495842824) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 900799099506311300) (lf 17114833121) (lf 6789194530728616263694) (lf 900799099506311300)) (node (lf 57727649128457) (lf 1135039060579942512) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551833759) (lf 13422362664) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 1004407180038225934) (lf 1728715) (lf 1728715))) (node (node (lf 1187857) (lf 3227943) (lf 8560081975002093977638) (lf 1187857)) (node (lf 3288702993) (lf 139647641436176) (lf 3288702993) (lf 3288702993)) (node (lf 119310502109321) (lf 12080119860) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852597349) (lf 950356289807319082) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136316053) (lf 3440987) (lf 7674728344649111994430) (lf 117110136316053)) (node (lf 134702591025317) (lf 1008900880973791260) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092566125297806) (lf 1144027563506122816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630434348) (lf 1071979319612260414) (lf 110016824881924623630434348) (lf 110016824881924623630434348)))) (node (node (node (lf 4630814725) (lf 1135041811574325428) (lf 8781587002582412951560) (lf 4630814725)) (node (lf 303139) (lf 139651063988264) (lf 303139) (lf 303139)) (node (lf 9224227823600260169882) (lf 927828389891932190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 581655) (lf 1044957718224109576) (lf 581655) (lf 581655))) (node (node (lf 13624500363) (lf 3293443) (lf 6494019607249497178132) (lf 13624500363)) (node (lf 26941055131661) (lf 927820693310242832) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 1144037459110920232) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 1004399483859370004) (lf 8389369885) (lf 8389369885))) (node (node (lf 79724190736521) (lf 3424567) (lf 6567833617236861780010) (lf 79724190736521)) (node (lf 16107577516) (lf 10200875032) (lf 16107577516) (lf 16107577516)) (node (lf 15772278987) (lf 7527109351664846848054) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 1099000916034355242) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268893319) (lf 3211625) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855654) (lf 1008906378532012060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535388905489) (lf 8855355999663247949896) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485263) (lf 1099005866588143720) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 2617368583) (lf 8523833403) (lf 6789149493632830849036) (lf 2617368583)) (node (lf 810742502000967812) (lf 12482723875) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8389140509) (lf 98960341893160) (lf 8389140509) (lf 8389140509)) (node (lf 2023575) (lf 950357387305697292) (lf 2023575) (lf 2023575))) (node (node (lf 95117487743109) (lf 3408145) (lf 6494019616045590200356) (lf 95117487743109)) (node (lf 97318390243469) (lf 8855211853688846254096) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670172896167502018) (lf 11543248940) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 1004399484933111844) (lf 1843297) (lf 1843297))) (node (node (lf 14026940553) (lf 3440961) (lf 6789203556619568693296) (lf 14026940553)) (node (lf 133603213598867) (lf 112160387203096) (lf 133603213598867) (lf 133603213598867)) (node (lf 100344237589254090412032012) (lf 139650191573046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040680) (lf 1098994319367241776) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 84122774184073) (lf 3539313) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418983) (lf 123151745286172) (lf 135801968418983) (lf 135801968418983)) (node (lf 114912858284177) (lf 131955086458956) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722499121) (lf 7010402333927667777544) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 155655) (lf 8255332403) (lf 6494019600652427411464) (lf 155655)) (node (lf 12550627475) (lf 10939924496) (lf 12550627475) (lf 12550627475)) (node (lf 94298575369917379513745432) (lf 1135030259721961500) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1745107) (lf 139654083887216) (lf 1745107) (lf 1745107))) (node (node (lf 79791760605869319544422404) (lf 14093884496544902398014) (lf 9002947933666353479692) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 13826023502) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228341815) (lf 1144016568389681192) (lf 4228341815) (lf 4228341815)) (node (lf 1007691) (lf 1004392886386851854) (lf 1007691) (lf 1007691))) (node (node (lf 113809185431691) (lf 3440927) (lf 855774096402137124) (lf 113809185431691)) (node (lf 4228210703) (lf 7600977371862391160848) (lf 4228210703) (lf 4228210703)) (node (lf 57729259970569) (lf 837768491032854580) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 950360687585460262) (lf 1925351) (lf 1925351))) (node (node (lf 46731190509573) (lf 3539279) (lf 8560145035292481929272) (lf 46731190509573)) (node (lf 64325255864341) (lf 116553870016540) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929432590) (lf 927851479636181056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 116010825646136) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1597587) (lf 139104664576213) (lf 828737105475076104) (lf 1597587)) (node (lf 105014031999119) (lf 138546787147804) (lf 105014031999119) (lf 105014031999119)) (node (lf 8254873643) (lf 1134993975837786142) (lf 8254873643) (lf 8254873643)) (node (lf 8117540287063797563540) (lf 950357387037261832) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1138699) (lf 17047716080) (lf 7010591488410552565774) (lf 1138699)) (node (lf 102815948431499) (lf 16913031292) (lf 102815948431499) (lf 102815948431499)) (node (lf 139650796044446) (lf 1008919572671741992) (lf 139650796044446) (lf 139650796044446)) (node (lf 1663131) (lf 1004417075643023374) (lf 1663131) (lf 1663131))) (node (node (lf 26939175854089) (lf 3359023) (lf 8560118003799113007142) (lf 26939175854089)) (node (lf 4362477585) (lf 83567178907672) (lf 4362477585) (lf 4362477585)) (node (lf 7969930299079227113608) (lf 9298059832039456702516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 1004403883382341674) (lf 7315693605) (lf 7315693605))) (node (node (lf 954862087250813074) (lf 3408225) (lf 8781587032269226901566) (lf 954862087250813074)) (node (lf 1098979476296319140) (lf 837768490630152220) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 44535523156041) (lf 1080987063388209216) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 116011630952516) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 13221568645) (lf 8523800631) (lf 6051171644292049518604) (lf 13221568645)) (node (lf 1351843) (lf 98966985769012) (lf 1351843) (lf 1351843)) (node (lf 8389140539) (lf 112160789856286) (lf 8389140539) (lf 8389140539)) (node (lf 1827033) (lf 1071979315988381704) (lf 1827033) (lf 1827033))) (node (node (lf 24740957921293) (lf 3547567) (lf 9002812830075578630164) (lf 24740957921293)) (node (lf 59926403964941) (lf 1134986279256293392) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681079912863791333380) (lf 16912449576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 1004407180440879124) (lf 14832804045) (lf 14832804045))) (node (node (lf 9731956873) (lf 3211577) (lf 792727000153718826) (lf 9731956873)) (node (lf 1466419) (lf 98966247473176) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 954863182198341686) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 1004403883784994864) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546503) (lf 3178861) (lf 10671546503) (lf 10671546503)) (node (lf 105015777091763) (lf 102258876825628) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192777) (lf 116561655005256) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374734) (lf 134155384815724) (lf 1144046262788374734) (lf 1144046262788374734)))) (node (node (node (lf 11208302727) (lf 16980598971) (lf 9002776796880513089548) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 113260637044800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8388976669) (lf 837769590141796392) (lf 8388976669) (lf 8388976669)) (node (lf 5973385289) (lf 950363984375562252) (lf 5973385289) (lf 5973385289))) (node (node (lf 774698310208405636) (lf 3522833) (lf 8781415881189735350308) (lf 774698310208405636)) (node (lf 96768634470540) (lf 100065222246416) (lf 96768634470540) (lf 96768634470540)) (node (lf 8412670172895966150788) (lf 7600977387255553949740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 1004403882979688484) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1204243) (lf 3547567) (lf 8560118009296671146032) (lf 1204243)) (node (lf 8929061900174174208146) (lf 131951596797976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912724082829) (lf 954865381221597242) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960214593576) (lf 950363986925699122) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12416393365) (lf 3277173) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 139646432968732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556937) (lf 116562057658446) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 6789068426640514777096) (lf 13577312605488242360368) (lf 13577312605488242360368))))) (node (node (node (node (lf 1138821) (lf 16846348531) (lf 8781415865796572561416) (lf 1138821)) (node (lf 1946329101) (lf 94568939094044) (lf 1946329101) (lf 1946329101)) (node (lf 11511056563710483300376) (lf 16912449564) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1744981) (lf 950336496316022792) (lf 1744981) (lf 1744981))) (node (node (lf 110510650499207) (lf 17114816759) (lf 6125057700878335901710) (lf 110510650499207)) (node (lf 31339370061861) (lf 14228676692) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216705567) (lf 116553870213160) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 1004396184921784334) (lf 1827037) (lf 1827037))) (node (node (lf 113810124955787) (lf 3178789) (lf 8781695104366632828964) (lf 113810124955787)) (node (lf 7449600039) (lf 8855364976076177129488) (lf 7449600039) (lf 7449600039)) (node (lf 99135754527527676485877768) (lf 102266661453876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 950367284655325222) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 3391829) (lf 8560226100085774745656) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 138546786926620) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858267791) (lf 1135017065582231616) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930667) (lf 1098994319904112696) (lf 68727060930667) (lf 68727060930667)))) (node (node (node (lf 1409359877) (lf 139104664461493) (lf 7674701293364533772296) (lf 1409359877)) (node (lf 15100797073) (lf 10939269160) (lf 15100797073) (lf 15100797073)) (node (lf 138001528610987) (lf 98966650126366) (lf 138001528610987) (lf 138001528610987)) (node (lf 729159) (lf 950363984107126792) (lf 729159) (lf 729159))) (node (node (lf 9597722763) (lf 16913400032) (lf 7674701296663068655630) (lf 9597722763)) (node (lf 837764100167843978) (lf 7822104113566684741648) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 4362592305) (lf 1144027563506122792) (lf 4362592305) (lf 4362592305)) (node (lf 6510321749) (lf 122605076840462) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361882121) (lf 3211569) (lf 8560145025396877279270) (lf 44531361882121)) (node (lf 62125695672337) (lf 954846689523630104) (lf 62125695672337) (lf 62125695672337)) (node (lf 8560262142083443753096) (lf 113261777895476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 950373881993625642) (lf 16443580645) (lf 16443580645))) (node (node (lf 1237015) (lf 3514795) (lf 9003083072441500418116) (lf 1237015)) (node (lf 1499191) (lf 927840484519739420) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 16107044928) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 116012436258896) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 11074183301) (lf 17114783927) (lf 8559928838321111941132) (lf 11074183301)) (node (lf 1351717) (lf 12080144436) (lf 1351717) (lf 1351717)) (node (lf 3959791645) (lf 131951999451166) (lf 3959791645) (lf 3959791645)) (node (lf 1728711) (lf 1004384090159480844) (lf 1728711) (lf 1728711))) (node (node (lf 80999653353768227677749252) (lf 3293449) (lf 936830093601931284) (lf 80999653353768227677749252)) (node (lf 7315267629) (lf 79169132494864) (lf 7315267629) (lf 7315267629)) (node (lf 125907840344261) (lf 98967589650476) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 116008409726996) (lf 794719) (lf 794719))) (node (node (lf 114910844559503) (lf 3195197) (lf 828755797172748330) (lf 114910844559503)) (node (lf 92487031319405306755432466) (lf 102264782405656) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 59928551710733) (lf 109963377180726) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 1004410480854859824) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 1008908577555300380) (lf 105015777091751) (lf 105015777091751)) (node (lf 101553901350691461298487368) (lf 138551887888456) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946281) (lf 6789032397843495747592) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13355835527) (lf 16846315707) (lf 8560081960708442816524) (lf 13355835527)) (node (lf 127005875298439) (lf 131952334995520) (lf 127005875298439) (lf 127005875298439)) (node (lf 11658900736126092673052) (lf 1008906378532012072) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 5973286937) (lf 950373879980359692) (lf 5973286937) (lf 5973286937))) (node (node (lf 918828891447050372) (lf 3293461) (lf 8560081973902582349860) (lf 918828891447050372)) (node (lf 4228259883) (lf 900799095143661584) (lf 4228259883) (lf 4228259883)) (node (lf 15503794375) (lf 113261241024556) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 1044951123033391140) (lf 843877) (lf 843877))) (node (node (lf 3422773267) (lf 3260741) (lf 8560145030894435418160) (lf 3422773267)) (node (lf 31339638579237) (lf 774706000279355420) (lf 31339638579237) (lf 31339638579237)) (node (lf 121509793800333) (lf 1144016568389730362) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957033582820) (lf 1044957721042681906) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12416393353) (lf 3187075) (lf 12416393353) (lf 12416393353)) (node (lf 9076653868811560468630) (lf 927853678659469340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085556881) (lf 131955220676686) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 6789140484234552836104) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 1138823) (lf 2007157) (lf 7674638242969750470664) (lf 1138823)) (node (lf 10551960982613777399830) (lf 116559171977244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416630936) (lf 837756396002148382) (lf 12416630936) (lf 12416630936)) (node (lf 102762974726248130400632900) (lf 950340894362599432) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110511187370117) (lf 17114783935) (lf 7674593210272011567118) (lf 110511187370117)) (node (lf 57728185999397) (lf 15033983072) (lf 57728185999397) (lf 57728185999397)) (node (lf 8523341855) (lf 138546787123240) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 1004400582968360974) (lf 1810587) (lf 1810587))) (node (node (lf 927820697673220230) (lf 3309861) (lf 6789167522324991524902) (lf 927820697673220230)) (node (lf 11142328850567661961254) (lf 123154966773776) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 110514274869385) (lf 927840484519837748) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 122606687453222) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 3359063) (lf 8781695115361749106744) (lf 117108257235091)) (node (lf 99517816152213) (lf 837764092583575580) (lf 99517816152213) (lf 99517816152213)) (node (lf 131405532717199) (lf 1135019264605519936) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 1044951124778221630) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 2483134469) (lf 1135041812513980596) (lf 9002866866674037407752) (lf 2483134469)) (node (lf 15033680024) (lf 548904) (lf 15033680024) (lf 15033680024)) (node (lf 1126004372998078634) (lf 9371765731446508404766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 974931) (lf 950373879711924232) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 3227907) (lf 7674584206371291693076) (lf 10403045515)) (node (lf 1053944578863022218) (lf 810727101253779472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 565315) (lf 1144030862041055272) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 950349691261059092) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035389073414974177288) (lf 3227955) (lf 8781587019075087368230) (lf 10035389073414974177288)) (node (lf 62126769446929) (lf 837753097467265048) (lf 62126769446929) (lf 62126769446929)) (node (lf 5167996939) (lf 131953475846196) (lf 5167996939) (lf 5167996939)) (node (lf 16443547813) (lf 122606955888682) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691175955) (lf 3228003) (lf 1099009158747635820) (lf 3691175955)) (node (lf 34638441930791) (lf 1144013269854748700) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412305) (lf 1144052852273938496) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192090831) (lf 127557509677160) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 1105927) (lf 8523849851) (lf 6789140486433576091660) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 12215148598) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362510365) (lf 94562295316520) (lf 4362510365) (lf 4362510365)) (node (lf 2023647) (lf 950352989259120652) (lf 2023647) (lf 2023647))) (node (node (lf 81000834017453136398098436) (lf 3260685) (lf 7010510435711887654948) (lf 81000834017453136398098436)) (node (lf 7315234829) (lf 1008885487810969616) (lf 7315234829) (lf 7315234829)) (node (lf 125908377247941) (lf 100067101294636) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 950350791846445092) (lf 1843423) (lf 1843423))) (node (node (lf 11879456909) (lf 3326269) (lf 9002947950159027896362) (lf 11879456909)) (node (lf 102816485367955) (lf 10201071640) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132458639373) (lf 116560447045686) (lf 51132458639373) (lf 51132458639373)) (node (lf 15503777959) (lf 1044957720908464176) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573028832560988180) (lf 3408241) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642841255) (lf 109955995140124) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595533) (lf 116561923440716) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 6124958618387998687240) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1122313) (lf 8389615733) (lf 7231952416195958210572) (lf 1122313)) (node (lf 1035927981061849222) (lf 1597504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356244511) (lf 102258876825640) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 116007872856076) (lf 15101272265) (lf 15101272265))) (node (node (lf 1140973575) (lf 3522841) (lf 8781451909986754379812) (lf 1140973575)) (node (lf 3288653839) (lf 1080943082922835984) (lf 3288653839) (lf 3288653839)) (node (lf 15503777927) (lf 123156845821996) (lf 15503777927) (lf 15503777927)) (node (lf 942183) (lf 1071972720797663268) (lf 942183) (lf 942183))) (node (node (lf 12013723795) (lf 3424585) (lf 8560226095687728234544) (lf 12013723795)) (node (lf 3557187605) (lf 1144001175226662940) (lf 3557187605) (lf 3557187605)) (node (lf 990906280989769868) (lf 116560715481146) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131957033566408) (lf 1098994319501459506) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 2080612379) (lf 3359103) (lf 2080612379) (lf 2080612379)) (node (lf 31339772813337) (lf 1135019264605519900) (lf 31339772813337) (lf 31339772813337)) (node (lf 132505178546321) (lf 131955623329876) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175145169) (lf 8781388844198808289288) (lf 16175145169) (lf 16175145169)))))) (node (node (node (node (node (lf 90117) (lf 1990771) (lf 7674593206973476683784) (lf 90117)) (node (lf 10671579283) (lf 3506559) (lf 10671579283) (lf 10671579283)) (node (lf 35737953542169) (lf 1135023662652096540) (lf 35737953542169) (lf 35737953542169)) (node (lf 8855446076609772716176) (lf 138553498501216) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 40134926082057) (lf 139105000128732) (lf 7674701295563557027852) (lf 40134926082057)) (node (lf 57727112241189) (lf 13690830883) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592287) (lf 1080966172666970152) (lf 4362592287) (lf 4362592287)) (node (lf 1007709) (lf 1099000914021089292) (lf 1007709) (lf 1007709))) (node (node (lf 2080497671) (lf 3522845) (lf 8781478931584518651940) (lf 2080497671)) (node (lf 4228210727) (lf 7822320286348798918672) (lf 4228210727) (lf 4228210727)) (node (lf 57729796874309) (lf 139649520484396) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 1004399485067329574) (lf 1990885) (lf 1990885))) (node (node (lf 29139004497941) (lf 3408207) (lf 936846586276347954) (lf 29139004497941)) (node (lf 7852204085) (lf 109955994943516) (lf 7852204085) (lf 7852204085)) (node (lf 100949364644900102929465414) (lf 138550948364346) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 1004417078461595704) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1335435) (lf 13724904574675183108148) (lf 7010591485112017682440) (lf 1335435)) (node (lf 10671546511) (lf 1335324) (lf 10671546511) (lf 10671546511)) (node (lf 8254906427) (lf 1008893184392364062) (lf 8254906427) (lf 8254906427)) (node (lf 134704738771093) (lf 950352988990685192) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 900803497552822404) (lf 17114734817) (lf 7010555459613533536270) (lf 900803497552822404)) (node (lf 57728185999369) (lf 16912449571) (lf 57728185999369) (lf 57728185999369)) (node (lf 105015844192414) (lf 1135017065582231592) (lf 105015844192414) (lf 105015844192414)) (node (lf 2056403) (lf 950367283044712462) (lf 2056403) (lf 2056403))) (node (node (lf 9346855575561) (lf 3162411) (lf 792724801130463270) (lf 9346855575561)) (node (lf 4362477609) (lf 83565568294936) (lf 4362477609) (lf 4362477609)) (node (lf 128106595131529) (lf 1135006070465888308) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258149) (lf 1004399485335765034) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136283269) (lf 3539291) (lf 8560172060188781084734) (lf 117110136283269)) (node (lf 134702591025301) (lf 1080958476085461020) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781650092566125265038) (lf 1080980466318344256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824868412175078228012) (lf 1099000917376532542) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 9463472261) (lf 2023543) (lf 9002947931467330224136) (lf 9463472261)) (node (lf 319523) (lf 918828892922937388) (lf 319523) (lf 319523)) (node (lf 4362559541) (lf 10603724830) (lf 4362559541) (lf 4362559541)) (node (lf 974871) (lf 116007604420616) (lf 974871) (lf 974871))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8560081965106489327636) (lf 7453250302387237781643)) (node (lf 3020251173) (lf 1008885487810871312) (lf 3020251173) (lf 3020251173)) (node (lf 1613893) (lf 16107044904) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 950357387842568212) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731956877) (lf 3506487) (lf 6789194546121779052586) (lf 9731956877)) (node (lf 131953275011216) (lf 1134990677302902808) (lf 131953275011216) (lf 131953275011216)) (node (lf 13893197963) (lf 102266795671606) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 950357389721616432) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282175639) (lf 3228009) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 12214255644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192781) (lf 112163608428616) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 130856044576876) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 4764852231) (lf 17114833147) (lf 9002758782482003574796) (lf 4764852231)) (node (lf 1026919682631049378) (lf 12483584058) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 3557138461) (lf 900818886352863272) (lf 3557138461) (lf 3557138461)) (node (lf 9076798002143725928598) (lf 1004400582834143244) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 112709673787525) (lf 3440913) (lf 7010528450110397169700) (lf 112709673787525)) (node (lf 792728653582860428) (lf 94567664025616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7822338331541218279556) (lf 1144008871808335916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 950357388916310052) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114910844559497) (lf 3473729) (lf 7010564485504485965872) (lf 114910844559497)) (node (lf 6863008549520194945170) (lf 113259898847256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100344827885064449117683724) (lf 900822184887844922) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 1099000916437008432) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893321) (lf 3178869) (lf 10268893321) (lf 10268893321)) (node (lf 105015642742935) (lf 131948912050204) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353743) (lf 138552156323916) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 7674485120582419595272) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 155659) (lf 16577896691) (lf 6789167505832317108232) (lf 155659)) (node (lf 12550627467) (lf 13087408144) (lf 12550627467) (lf 12550627467)) (node (lf 11511056563710617616424) (lf 1144037459110920220) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1728707) (lf 139654889193596) (lf 1728707) (lf 1728707))) (node (node (lf 79791760605869320014209030) (lf 14093884496544365527102) (lf 9003056020057410568204) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 14227767331) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216705591) (lf 109955995140136) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 950350790370050062) (lf 614427) (lf 614427))) (node (node (lf 87420906365063) (lf 3473695) (lf 8560226089090658467876) (lf 87420906365063)) (node (lf 7449600043) (lf 8265060158517142978576) (lf 7449600043) (lf 7449600043)) (node (lf 57729796874249) (lf 7379535397975390371892) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 1004403883113906214) (lf 1990887) (lf 1990887))) (node (node (lf 46732801187861) (lf 3211601) (lf 855785091518414904) (lf 46732801187861)) (node (lf 3557072917) (lf 123151745089564) (lf 3557072917) (lf 3557072917)) (node (lf 100949364644899552838074382) (lf 954873077803057216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 122607895412792) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 7158066364012550996100) (lf 139104664576181) (lf 8781478916191355863048) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 10603487262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911276715) (lf 1144001175226744862) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003002018649834406036) (lf 1004400582565707784) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 1006739467) (lf 17047716064) (lf 7674674275065304383502) (lf 1006739467)) (node (lf 129205167038635) (lf 17047249022) (lf 129205167038635) (lf 129205167038635)) (node (lf 139650796011678) (lf 1080977167783411752) (lf 139650796011678) (lf 139650796011678)) (node (lf 2056347) (lf 1044951121556996110) (lf 2056347) (lf 2056347))) (node (node (lf 44531361898505) (lf 3457327) (lf 828753598149492774) (lf 44531361898505)) (node (lf 7583834161) (lf 900803493189877784) (lf 7583834161) (lf 7583834161)) (node (lf 8560226109437932765320) (lf 112162266251316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 950363986388828202) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822230218758660702340) (lf 3440993) (lf 9002947961154144174142) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 98960341893148) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53331750412365) (lf 15033172032) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 122608700719172) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 10000375941) (lf 17114783987) (lf 6493893502061884063756) (lf 10000375941)) (node (lf 1368227) (lf 918841538447507508) (lf 1368227) (lf 1368227)) (node (lf 3959857197) (lf 113260301500446) (lf 3959857197) (lf 3959857197)) (node (lf 1777863) (lf 1098994316682887176) (lf 1777863) (lf 1777863))) (node (node (lf 42333143965709) (lf 3383707) (lf 9002839851673342902292) (lf 42333143965709)) (node (lf 3288703013) (lf 86871082516496) (lf 3288703013) (lf 3288703013)) (node (lf 97926681115941660810297348) (lf 17046683688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353237) (lf 950367283447365652) (lf 16980353237) (lf 16980353237))) (node (node (lf 97316511015049) (lf 3227961) (lf 9002803834970951778346) (lf 97316511015049)) (node (lf 92484965266054652776169490) (lf 100065759117336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388921869) (lf 1008906378532094006) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577798375) (lf 950363986791481392) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282224791) (lf 3195245) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 900822184887795740) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750363153) (lf 9298113886230101524552) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788341966) (lf 1099009165123027054) (lf 1144046262788341966) (lf 1144046262788341966)))) (node (node (node (lf 13355786375) (lf 17114816755) (lf 6789194529629104635916) (lf 13355786375)) (node (lf 1368103) (lf 116553870213155) (lf 1368103) (lf 1368103)) (node (lf 11658630516849915559964) (lf 100059853537320) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 5973385241) (lf 1004407179904008204) (lf 5973385241) (lf 5973385241))) (node (node (lf 918813498284261508) (lf 3178773) (lf 6789194542823244169252) (lf 918813498284261508)) (node (lf 95119165653132) (lf 837748699823554576) (lf 95119165653132) (lf 95119165653132)) (node (lf 1630279) (lf 8855355984270085161004) (lf 1630279) (lf 1630279)) (node (lf 1843421) (lf 950363985986175012) (lf 1843421) (lf 1843421))) (node (node (lf 1543675923) (lf 3178821) (lf 828759095707631664) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 138548666662936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 112713566560397) (lf 1008908577555349562) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 950367285460631602) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14563877013) (lf 3309941) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925142) (lf 918844280247222300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178579145) (lf 9371900865823608832078) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 7674512142180183867400) (lf 13577312604388730732592) (lf 13577312604388730732592))))) (node (node (node (node (lf 1204357) (lf 16577880243) (lf 9002776794681489833992) (lf 1204357)) (node (lf 10478164980977407000588) (lf 98966985670684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107974297) (lf 17046683676) (lf 101717107974297) (lf 101717107974297)) (node (lf 48933972254741) (lf 1004379691844468744) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 110511187370119) (lf 17114816751) (lf 6272631653468280750094) (lf 110511187370119)) (node (lf 26940786647049) (lf 15033172003) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228309023) (lf 123151745286184) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 950356287928270862) (lf 1810643) (lf 1810643))) (node (node (lf 113810124955783) (lf 3195173) (lf 1071946878650515492) (lf 113810124955783)) (node (lf 7449403407) (lf 113259361976336) (lf 7449403407) (lf 7449403407)) (node (lf 99135754527527676485861384) (lf 9297996781644673400884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 1044951123167608870) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840616371454885892) (lf 3424597) (lf 936849884811231288) (lf 83418980840616371454885892)) (node (lf 101716973740197) (lf 139646432772124) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405666967695) (lf 927853678659469376) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 1004410481794383934) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 2483101701) (lf 139104664330421) (lf 8560145008904202862600) (lf 2483101701)) (node (lf 15100747921) (lf 13086752808) (lf 15100747921) (lf 15100747921)) (node (lf 102816351084699) (lf 6863008537417445982238) (lf 102816351084699) (lf 102816351084699)) (node (lf 974937) (lf 1004407179635572744) (lf 974937) (lf 974937))) (node (node (lf 10403029131) (lf 3162371) (lf 8781587005880947834894) (lf 10403029131)) (node (lf 1053944578930204834) (lf 83572547584016) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 35738356228145) (lf 1080980466318344232) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321741) (lf 1071972719321268238) (lf 6510321741) (lf 6510321741))) (node (node (lf 44533509398541) (lf 3244337) (lf 7674728331454972461094) (lf 44533509398541)) (node (lf 35737416572945) (lf 1008889885857382424) (lf 35737416572945) (lf 35737416572945)) (node (lf 1663051) (lf 116560312827956) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 1004417077522071594) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080579607) (lf 3539297) (lf 1044949470007853136) (lf 2080579607)) (node (lf 34638441930803) (lf 954862082686615580) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843434569) (lf 1135039055815114816) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 122609506025552) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 13221666949) (lf 16577781943) (lf 8781289767206029213708) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 13087703092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389091373) (lf 138549069316126) (lf 8389091373) (lf 8389091373)) (node (lf 2023635) (lf 1004392886252634124) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 3178765) (lf 6272640672762163413028) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 918813493921382416) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713432342661) (lf 9297969755648862617644) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 122605479493652) (lf 778319) (lf 778319))) (node (node (lf 9731940489) (lf 3244349) (lf 855777394937020458) (lf 9731940489)) (node (lf 102816619602099) (lf 900803493190172696) (lf 102816619602099) (lf 102816619602099)) (node (lf 59928820162629) (lf 112162400469046) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 950373882396278832) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759285257) (lf 3342701) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505339063) (lf 12482723868) (lf 135802505339063) (lf 135802505339063)) (node (lf 101553901350691461164236816) (lf 139651399532616) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856946257) (lf 7674476113383164837896) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11208417415) (lf 16846250171) (lf 792710507479302156) (lf 11208417415)) (node (lf 100066766635142) (lf 524323) (lf 100066766635142) (lf 100066766635142)) (node (lf 1564735) (lf 12214255656) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 1004417075508805644) (lf 15101272277) (lf 15101272277))) (node (node (lf 918828891648401540) (lf 3375385) (lf 792723701618835492) (lf 918828891648401540)) (node (lf 3288686607) (lf 918813493921579024) (lf 3288686607) (lf 3288686607)) (node (lf 13490512007) (lf 9371873825534146887724) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 1044957720103157796) (lf 876645) (lf 876645))) (node (node (lf 10134659219) (lf 3293509) (lf 855780693471903792) (lf 10134659219)) (node (lf 31339638579221) (lf 927828389891653660) (lf 31339638579221) (lf 31339638579221)) (node (lf 990906280989769924) (lf 109963645616186) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080992019110461640) (lf 116010422992946) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14564139161) (lf 3219847) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 954875276826345500) (lf 1515577) (lf 1515577)) (node (lf 132505178579089) (lf 138552290541646) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194321) (lf 7010501413119470108680) (lf 16175194321) (lf 16175194321))))) (node (node (node (node (lf 1204359) (lf 68727329415253) (lf 8560081958509419560968) (lf 1204359)) (node (lf 10551960982613777399822) (lf 116561319460892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12416614552) (lf 86865713889310) (lf 12416614552) (lf 12416614552)) (node (lf 102762089264516544363790356) (lf 950349690455752712) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110511187435657) (lf 17114718399) (lf 8560036925811680657422) (lf 110511187435657)) (node (lf 57727112224777) (lf 16107724912) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015911309471) (lf 139646432968744) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827019) (lf 950360685974847502) (lf 1827019) (lf 1827019))) (node (node (lf 927828394321764490) (lf 3326245) (lf 6789194543922755797030) (lf 927828394321764490)) (node (lf 11142328850567661961230) (lf 131951059927056) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 128107132035269) (lf 954862082686713908) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 1071972720931880998) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283283) (lf 3424599) (lf 9003056044246666379320) (lf 117110136283283)) (node (lf 134702322573477) (lf 94562295316508) (lf 134702322573477) (lf 134702322573477)) (node (lf 131405532684431) (lf 1008919572671742016) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623630630988) (lf 1044957721847988286) (lf 110016824881924623630630988) (lf 110016824881924623630630988)))) (node (node (node (lf 4630618117) (lf 1135041812513849524) (lf 7674728314962298044424) (lf 4630618117)) (node (lf 15033680016) (lf 1597480) (lf 15033680016) (lf 15033680016)) (node (lf 1126004372998078618) (lf 837756396404949022) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 679959) (lf 936823495659749384) (lf 679959) (lf 679959))) (node (node (lf 11476787339) (lf 3252619) (lf 9002749779680795328532) (lf 11476787339)) (node (lf 1417261) (lf 837748699420655632) (lf 1417261) (lf 1417261)) (node (lf 614467) (lf 1080987063388209192) (lf 614467) (lf 614467)) (node (lf 6241820701) (lf 950350790772703252) (lf 6241820701) (lf 6241820701))) (node (node (lf 10035389090457605750796) (lf 3309875) (lf 1044926380263669798) (lf 10035389090457605750796)) (node (lf 91882494649641645356941328) (lf 83567179005976) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 13893214411) (lf 138550545711156) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 1071972721200316458) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691241495) (lf 3260771) (lf 3691241495) (lf 3691241495)) (node (lf 31339772698647) (lf 837769590141796380) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434513) (lf 7600977402648716738632) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735783) (lf 127558314983528) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1006706695) (lf 8389615675) (lf 7674584201973245181964) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 12214362166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389140533) (lf 918828887084204072) (lf 8389140533) (lf 8389140533)) (node (lf 1826967) (lf 1004396184787566604) (lf 1826967) (lf 1826967))) (node (node (lf 95117487743115) (lf 3293453) (lf 7674593222366639472676) (lf 95117487743115)) (node (lf 97318390292645) (lf 1080943082922639376) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747289221) (lf 9371765739143089799212) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827023) (lf 1004393987374891044) (lf 1827023) (lf 1827023))) (node (node (lf 14026940557) (lf 3350935) (lf 1071950177185398826) (lf 14026940557)) (node (lf 133603213615283) (lf 1134990677303099416) (lf 133603213615283) (lf 133603213615283)) (node (lf 59928551661581) (lf 123157516910646) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 116010288775216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573028832560988168) (lf 3457393) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 112155286831132) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912858316945) (lf 9298113888429124780108) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856716849) (lf 6272532570977943535624) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 40133852209157) (lf 8389615725) (lf 7674674273965792755724) (lf 40133852209157)) (node (lf 1035927981061849222) (lf 918844288233209928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823350956091) (lf 918836583665713192) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272217) (lf 122604942622732) (lf 15101272217) (lf 15101272217))) (node (node (lf 2080514063) (lf 3375389) (lf 9002812838871671652388) (lf 2080514063)) (node (lf 7449485351) (lf 9664200720) (lf 7449485351) (lf 7449485351)) (node (lf 8486430125394151096454) (lf 131952938975276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 1071979317867429924) (lf 942187) (lf 942187))) (node (node (lf 12013756563) (lf 3391821) (lf 8781587024572645507120) (lf 12013756563)) (node (lf 7852171315) (lf 98959536488476) (lf 7852171315) (lf 7852171315)) (node (lf 990904631520952460) (lf 9298113878533520130106) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1925227) (lf 950363987328352312) (lf 1925227) (lf 1925227))) (node (node (lf 1946378259) (lf 3383707) (lf 1946378259) (lf 1946378259)) (node (lf 35737953558569) (lf 1008919572671741980) (lf 35737953558569) (lf 35737953558569)) (node (lf 8265082710607389065360) (lf 9372026969911710318676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175145137) (lf 6272640657369000624136) (lf 16175145137) (lf 16175145137)))))) (node (node (node (node (node (lf 155653) (lf 8255348851) (lf 8560036922513145774088) (lf 155653)) (node (lf 10671579275) (lf 3539327) (lf 10671579275) (lf 10671579275)) (node (lf 31339638497305) (lf 1144030862041055260) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728595) (lf 139653010145376) (lf 1728595) (lf 1728595))) (node (node (lf 79790579942186610048679940) (lf 2089087) (lf 936825695555420172) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 13690830915) (lf 31339370061863) (lf 31339370061863)) (node (lf 8523358271) (lf 12482723880) (lf 8523358271) (lf 8523358271)) (node (lf 761883) (lf 950340894765252622) (lf 761883) (lf 761883))) (node (node (lf 5301854223) (lf 3359007) (lf 9002839860469435924516) (lf 5301854223)) (node (lf 2886000655) (lf 8265042144118633463824) (lf 2886000655) (lf 2886000655)) (node (lf 44535120437257) (lf 819754092523339828) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 950357389050527782) (lf 1876163) (lf 1876163))) (node (node (lf 46731190542357) (lf 3457359) (lf 7231979461982978293816) (lf 46731190542357)) (node (lf 31339638464533) (lf 112155286634524) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 139650460008506) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 1044951124375568440) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 1597579) (lf 112434676543674628493180980) (lf 7674674271766769500168) (lf 1597579)) (node (lf 12819095695) (lf 548892) (lf 12819095695) (lf 12819095695)) (node (lf 3959840811) (lf 1080950779504033822) (lf 3959840811) (lf 3959840811)) (node (lf 134704470204565) (lf 950356287525617672) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 900803498022609030) (lf 16980517089) (lf 7674638246268285353998) (lf 900803498022609030)) (node (lf 1400875) (lf 16912769148) (lf 1400875) (lf 1400875)) (node (lf 139650796044470) (lf 13690830888) (lf 139650796044470) (lf 139650796044470)) (node (lf 1728667) (lf 936826793389326350) (lf 1728667) (lf 1728667))) (node (node (lf 26939175854093) (lf 3244331) (lf 7010591501604692099110) (lf 26939175854093)) (node (lf 3288670225) (lf 810731499300290584) (lf 3288670225) (lf 3288670225)) (node (lf 128107132035209) (lf 1144013269854847028) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852630117) (lf 950357389318963242) (lf 7852630117) (lf 7852630117))) (node (node (lf 810731505810817156) (lf 3318163) (lf 8560226103384309628990) (lf 810731505810817156)) (node (lf 134702322458773) (lf 11543085084) (lf 134702322458773) (lf 134702322458773)) (node (lf 8781650092016033906830) (lf 14227767360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623227781164) (lf 950373883738456132) (lf 110016824881924623227781164) (lf 110016824881924623227781164)))) (node (node (node (lf 10000343173) (lf 8523800691) (lf 1044909887589253128) (lf 10000343173)) (node (lf 352291) (lf 11544059948) (lf 352291) (lf 352291)) (node (lf 4362559533) (lf 1144001175226941470) (lf 4362559533) (lf 4362559533)) (node (lf 103367511432038938879508502) (lf 122604674187272) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 1155085) (lf 3350935) (lf 6789203541226405904404) (lf 1155085)) (node (lf 3020251149) (lf 1080943082922541072) (lf 3020251149) (lf 3020251149)) (node (lf 46734412161093) (lf 1135039055815114792) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 950360686377500692) (lf 15101305037) (lf 15101305037))) (node (node (lf 97316511015053) (lf 3522871) (lf 7010555475006696325162) (lf 97316511015053)) (node (lf 16107577488) (lf 94568200896536) (lf 16107577488) (lf 16107577488)) (node (lf 15772246155) (lf 9297996782744185028662) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 1004400585250062384) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671546515) (lf 3260777) (lf 10671546515) (lf 10671546515)) (node (lf 93696104703966975552176150) (lf 1135007169977434140) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395921) (lf 8265069196502723313736) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788374758) (lf 130856849883244) (lf 1144046262788374758) (lf 1144046262788374758)))) (node (node (node (lf 9597689991) (lf 16980599027) (lf 6494019602851450667020) (lf 9597689991)) (node (lf 1026915284114751620) (lf 12482797626) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8389042221) (lf 12080021544) (lf 8389042221) (lf 8389042221)) (node (lf 1777753) (lf 950360685840629772) (lf 1777753) (lf 1777753))) (node (node (lf 112711552868493) (lf 3457297) (lf 7674611236765148987428) (lf 112711552868493)) (node (lf 96768634470564) (lf 810727102059282448) (lf 96768634470564) (lf 96768634470564)) (node (lf 8412634141899923931268) (lf 7822320301741961707564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 1004400584444756004) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 14027202705) (lf 3506497) (lf 7010591507102250238000) (lf 14027202705)) (node (lf 8929061901273753084066) (lf 116558433779736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100344827939109294114947084) (lf 918836583665762362) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 950360688390766642) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12416393367) (lf 3195253) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322663) (lf 524316) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085573265) (lf 139651667968076) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 8559928836122088685576) (lf 13577312605488510992432) (lf 13577312605488510992432))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846332147) (lf 7010528434717234380808) (lf 77978150488493595035746308)) (node (lf 837756402512576650) (lf 13087473688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511056563710617616408) (lf 16107044892) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1990867) (lf 116007872749580) (lf 1990867) (lf 1990867))) (node (node (lf 79791760605869320014209028) (lf 14093884494345342271550) (lf 9003083041655174840332) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 14228414548) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228341791) (lf 112155286831144) (lf 4228341791) (lf 4228341791)) (node (lf 1007643) (lf 1004393985898496014) (lf 1007643) (lf 1007643))) (node (node (lf 113809185431687) (lf 3490079) (lf 9002947946860493013028) (lf 113809185431687)) (node (lf 7449436175) (lf 8855355968876922372112) (lf 7449436175) (lf 7449436175)) (node (lf 99135754527527676485877828) (lf 7527109350565335220276) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 950363986120392742) (lf 1892547) (lf 1892547))) (node (node (lf 46732801122309) (lf 3293521) (lf 9002866893062316474424) (lf 46732801122309)) (node (lf 7852171301) (lf 131948911853596) (lf 7852171301) (lf 7852171301)) (node (lf 131405666967755) (lf 1008916274136809536) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 1071972722139840568) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1089541) (lf 134706483601589) (lf 9002839845076273135624) (lf 1089541)) (node (lf 10671562897) (lf 10603749406) (lf 10671562897) (lf 10671562897)) (node (lf 138001528610995) (lf 7527046288075924013086) (lf 138001528610995) (lf 138001528610995)) (node (lf 9002984002601856041108) (lf 950360685572194312) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 2885787659) (lf 139654890127584) (lf 8560117990604973473806) (lf 2885787659)) (node (lf 129204227498123) (lf 684626310076760080) (lf 129204227498123) (lf 129204227498123)) (node (lf 1144019321196298398) (lf 13825065000) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9224371956932425629850) (lf 1044957718626762766) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 44533509398543) (lf 3506479) (lf 8781478932684030279718) (lf 44533509398543)) (node (lf 7583703057) (lf 918817891967795224) (lf 7583703057) (lf 7583703057)) (node (lf 8560262138234951729288) (lf 9298077846437966217268) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 1004407181917274154) (lf 7852564517) (lf 7852564517))) (node (node (lf 954862087049461892) (lf 3473761) (lf 9003083069142965534782) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 900818886352863260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62127843434573) (lf 1135030259721961536) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 1071972722945146948) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 11074117765) (lf 16577880247) (lf 6789041407241773760524) (lf 11074117765)) (node (lf 1400995) (lf 12080021539) (lf 1400995) (lf 1400995)) (node (lf 3959857181) (lf 116558836432926) (lf 3959857181) (lf 3959857181)) (node (lf 2023641) (lf 1004380791624548364) (lf 2023641) (lf 2023641))) (node (node (lf 42334217707533) (lf 3178761) (lf 7674701299961603538964) (lf 42334217707533)) (node (lf 26941055082509) (lf 810727101253877776) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943859833552900) (lf 810742495222071340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353229) (lf 950373880517230612) (lf 16980353229) (lf 16980353229))) (node (node (lf 11879456911) (lf 3277113) (lf 7674674290458467172394) (lf 11879456911)) (node (lf 92487031319406406334308386) (lf 9297978751853001097240) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59928551710789) (lf 12214337590) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 1004407182319927344) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282159239) (lf 3244397) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957911) (lf 927843783054671900) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843385361) (lf 8855446071655795523656) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144045712696983758) (lf 5239505895649074839560) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 10134610055) (lf 17114816747) (lf 7010555458514021908492) (lf 10134610055)) (node (lf 3691323431) (lf 116553870237760) (lf 3691323431) (lf 3691323431)) (node (lf 11658900736126495391788) (lf 927841584031383592) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 6510288969) (lf 950367282910494732) (lf 6510288969) (lf 6510288969))) (node (node (lf 7527046280383705464964) (lf 3227925) (lf 7010555471708161441828) (lf 7527046280383705464964)) (node (lf 96768634421388) (lf 7527109330774125920272) (lf 96768634421388) (lf 96768634421388)) (node (lf 5302198343) (lf 112161729380396) (lf 5302198343) (lf 5302198343)) (node (lf 1843417) (lf 1004407181514620964) (lf 1843417) (lf 1843417))) (node (node (lf 1812111379) (lf 3195205) (lf 9002839867066505691184) (lf 1812111379)) (node (lf 1482805) (lf 139648178307096) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 12482773050) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 950373882530496562) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 954873077803057180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 114912724066449) (lf 8855446074954330406990) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194345) (lf 6125057697579801018376) (lf 16175194345) (lf 16175194345))))) (node (node (node (node (lf 1335429) (lf 16846315699) (lf 6789194527430081380360) (lf 1335429)) (node (lf 1302559) (lf 100060054863900) (lf 1302559) (lf 1302559)) (node (lf 12416630964) (lf 810734797835272222) (lf 12416630964) (lf 12416630964)) (node (lf 51132995510293) (lf 950337595827666952) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 84122371432581) (lf 17114816703) (lf 7674584203072756809742) (lf 84122371432581)) (node (lf 57727649128485) (lf 15033720928) (lf 57727649128485) (lf 57727649128485)) (node (lf 8523341879) (lf 131948912050216) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 1004399483456716814) (lf 1810635) (lf 1810635))) (node (node (lf 711647915559436422) (lf 3227941) (lf 1098968476817391652) (lf 711647915559436422)) (node (lf 7449600015) (lf 116557896908816) (lf 7449600015) (lf 7449600015)) (node (lf 114912455614661) (lf 900818886352961588) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 1044957720237375526) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840616371656237060) (lf 3473749) (lf 8781587028970692018232) (lf 83418980840616371656237060)) (node (lf 101716973740181) (lf 810742494416699420) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405532717255) (lf 1008918473160097856) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 950373883335802942) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 4630585349) (lf 134705544077493) (lf 855758703239348232) (lf 4630585349)) (node (lf 10604445840) (lf 131954482479144) (lf 10604445840) (lf 10604445840)) (node (lf 138001260109995) (lf 819741997895434270) (lf 138001260109995) (lf 138001260109995)) (node (lf 729111) (lf 950367282642059272) (lf 729111) (lf 729111))) (node (node (lf 11476770955) (lf 3187075) (lf 6567779561946705330196) (lf 11476770955)) (node (lf 1053936882281627786) (lf 79167521783824) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 4362543153) (lf 14227767336) (lf 4362543153) (lf 4362543153)) (node (lf 8389402717) (lf 1071979316391034894) (lf 8389402717) (lf 8389402717))) (node (node (lf 44533509398537) (lf 3260721) (lf 9002893904764476096550) (lf 44533509398537)) (node (lf 62126769446953) (lf 10200776728) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302231115) (lf 9298113875234985246772) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 1044951123436044330) (lf 15638241445) (lf 15638241445))) (node (node (lf 3691192343) (lf 3162467) (lf 8781695128555888640080) (lf 3691192343)) (node (lf 31339772796967) (lf 12080021532) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523123217) (lf 16912449600) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523735119) (lf 1071979320820219984) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 13221798021) (lf 1144050111280365750) (lf 6272631652368769122316) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 100059853537315) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389091357) (lf 139648580960286) (lf 8389091357) (lf 8389091357)) (node (lf 1728663) (lf 950350790235832332) (lf 1728663) (lf 1728663))) (node (node (lf 81000834017453136398098442) (lf 3195149) (lf 6494001601647080685604) (lf 81000834017453136398098442)) (node (lf 3020201997) (lf 927820693310341136) (lf 3020201997) (lf 3020201997)) (node (lf 125908377215173) (lf 819749694476828716) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 1071972719723921428) (lf 1040479) (lf 1040479))) (node (node (lf 97316510998665) (lf 3277117) (lf 9002866885365735079978) (lf 97316510998665)) (node (lf 100617462112403) (lf 918817891968090136) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388872717) (lf 9298077847537477845046) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 1004417077924724784) (lf 16040911015) (lf 16040911015))) (node (node (lf 10330428896601853558792) (lf 3285391) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107859607) (lf 1135009369000722460) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858317001) (lf 8265069198701746569292) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 9002641686692668473352) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13356032135) (lf 9372081034555501134010) (lf 8781442889593360089100) (lf 13356032135)) (node (lf 126456052375714) (lf 1335360) (lf 126456052375714) (lf 126456052375714)) (node (lf 35738356244535) (lf 1135007169977434152) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 1044951121422778380) (lf 14564368585) (lf 14564368585))) (node (node (lf 1171471) (lf 3408153) (lf 6789203550022498926628) (lf 1171471)) (node (lf 7449485355) (lf 927820693310537744) (lf 7449485355) (lf 7449485355)) (node (lf 15503843527) (lf 116559775957036) (lf 15503843527) (lf 15503843527)) (node (lf 942181) (lf 116009483468836) (lf 942181) (lf 942181))) (node (node (lf 10403094675) (lf 3342661) (lf 9002866888664269963312) (lf 10403094675)) (node (lf 64325255864371) (lf 954849988058529820) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117504253868195217548) (lf 112162668904506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108541542600) (lf 1071972721737187378) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 1008918473160097820) (lf 35737953558581) (lf 35737953558581)) (node (lf 132506252353737) (lf 139651802185806) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194289) (lf 7674584199774221926408) (lf 16175194289) (lf 16175194289))))) (node (node (node (node (lf 1335431) (lf 68727329300565) (lf 792708308456046600) (lf 1335431)) (node (lf 10551960982613777367054) (lf 123156241842204) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1531963) (lf 900806791724859422) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 1004392885984198664) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 684626317392527492) (lf 9408965512754617893054) (lf 7674611224670521081870) (lf 684626317392527492)) (node (lf 31339370061833) (lf 1135039055815114787) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200551866551) (lf 927851479636181032) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056415) (lf 1004403881503293454) (lf 2056415) (lf 2056415))) (node (node (lf 927828394321764486) (lf 3162407) (lf 7010555472807673069606) (lf 927828394321764486)) (node (lf 11142328850567661928462) (lf 9298239956233342550032) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 114912455598217) (lf 1008905279020466228) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 1071979318001647654) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190661) (lf 3359067) (lf 1071957873766793272) (lf 99516071190661)) (node (lf 134702322573461) (lf 918828887084204060) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125297862) (lf 13825065024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630956) (lf 122608298065982) (lf 110016824881924623630630956) (lf 110016824881924623630630956)))) (node (node (node (lf 2483200005) (lf 1103514964915290292) (lf 8560226073697495678984) (lf 2483200005)) (node (lf 123155906756752) (lf 138546786926627) (lf 123155906756752) (lf 123155906756752)) (node (lf 1126004372998013082) (lf 102265185058846) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778263) (lf 1004417075240370184) (lf 778263) (lf 778263))) (node (node (lf 13624270987) (lf 3260675) (lf 6494001592850987663380) (lf 13624270987)) (node (lf 26941055131685) (lf 79169132396560) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 15033172008) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 950352989795991572) (lf 8389369933) (lf 8389369933))) (node (node (lf 10035389090457605750792) (lf 3326259) (lf 8781695105466144456742) (lf 10035389090457605750792)) (node (lf 132503030833297) (lf 918817891967893528) (lf 132503030833297) (lf 132503030833297)) (node (lf 15772262603) (lf 139650057355316) (lf 15772262603) (lf 15772262603)) (node (lf 1099005867796758692) (lf 1071979318270083114) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10268893331) (lf 3309923) (lf 10268893331) (lf 10268893331)) (node (lf 65424767508519) (lf 100059853537308) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 7822338331533634011208) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 1071984268823871592) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 2617319431) (lf 8523833459) (lf 738667311950757900) (lf 2617319431)) (node (lf 99517413499013) (lf 13087719478) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362444829) (lf 11543085096) (lf 4362444829) (lf 4362444829)) (node (lf 2023623) (lf 950356287794053132) (lf 2023623) (lf 2023623))) (node (node (lf 112709673787531) (lf 3326221) (lf 8560036937906308562980) (lf 112709673787531)) (node (lf 97318390292621) (lf 9664004112) (lf 97318390292621) (lf 97318390292621)) (node (lf 125907840311429) (lf 8264979109117012951084) (lf 125907840311429) (lf 125907840311429)) (node (lf 2089183) (lf 950352990869733412) (lf 2089183) (lf 2089183))) (node (node (lf 114910844559501) (lf 3375425) (lf 1098971775352274986) (lf 114910844559501)) (node (lf 102816619585683) (lf 7822320290746845429784) (lf 102816619585683) (lf 102816619585683)) (node (lf 59929625468941) (lf 131953610063926) (lf 59929625468941) (lf 59929625468941)) (node (lf 1908841) (lf 122607358541872) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028832560971784) (lf 3482023) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505322675) (lf 113254932676636) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573321) (lf 8855446073854818779212) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 6493893499862860808200) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 22541666230281) (lf 8389566573) (lf 8560117989505461846028) (lf 22541666230281)) (node (lf 26940786663461) (lf 927851487487967304) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592311) (lf 927843783054671912) (lf 4362592311) (lf 4362592311)) (node (lf 14564270233) (lf 1071972719187050508) (lf 14564270233) (lf 14564270233))) (node (node (lf 43432789811215) (lf 3391773) (lf 7674674287159932289060) (lf 43432789811215)) (node (lf 4228259855) (lf 1134986279256588304) (lf 4228259855) (lf 4228259855)) (node (lf 1646665) (lf 9298239971626505338924) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 950352991003951142) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7748434236364146507923) (lf 3457357) (lf 9003083061446384140336) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 100059182333980) (lf 64324987412501) (lf 64324987412501)) (node (lf 990906280989720716) (lf 123157785346106) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449976939) (lf 1004407182856798264) (lf 7449976939) (lf 7449976939))) (node (node (lf 3959660571) (lf 3408255) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558553) (lf 13825064988) (lf 35737953558553) (lf 35737953558553)) (node (lf 8855378520966094717072) (lf 138552693194836) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506789224625) (lf 6494001586253917896712) (lf 132506789224625) (lf 132506789224625)))))) (node (node (node (node (node (lf 90119) (lf 7852679219) (lf 8781397851398063046664) (lf 90119)) (node (lf 12550660251) (lf 79169333723152) (lf 12550660251) (lf 12550660251)) (node (lf 35737953443865) (lf 15033171996) (lf 35737953443865) (lf 35737953443865)) (node (lf 696403) (lf 138554572243056) (lf 696403) (lf 696403))) (node (node (lf 79791760605864921497911300) (lf 14093884496544902529118) (lf 8781587004781436207116) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 13691805772) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956063) (lf 1135009369000722472) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 950349690858405902) (lf 1007699) (lf 1007699))) (node (node (lf 87420906365067) (lf 3408159) (lf 8560145024297365651492) (lf 87420906365067)) (node (lf 7449436199) (lf 8855337954478412857360) (lf 7449436199) (lf 7449436199)) (node (lf 57730333745221) (lf 100067638165556) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 1004400584578973734) (lf 1876131) (lf 1876131))) (node (node (lf 46730922074117) (lf 3490127) (lf 7674701319752812838968) (lf 46730922074117)) (node (lf 64325255864357) (lf 113254932480028) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 918844280247222336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1044957721445335096) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1335443) (lf 13724936101521842143284) (lf 8560117987306438590472) (lf 1335443)) (node (lf 105014032031887) (lf 1597468) (lf 105014032031887) (lf 105014032031887)) (node (lf 3959775259) (lf 10603528222) (lf 3959775259) (lf 3959775259)) (node (lf 9003002018649834406084) (lf 1004399483054063624) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 900803498022609028) (lf 139654890127584) (lf 8781442890692871716878) (lf 900803498022609028)) (node (lf 90068884532266470469812234) (lf 16912449603) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1144019321196298398) (lf 1135019264605519912) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056395) (lf 950373880114577422) (lf 2056395) (lf 2056395))) (node (node (lf 44531361898509) (lf 3309867) (lf 7674674288259443916838) (lf 44531361898509)) (node (lf 7583703081) (lf 837753097467166744) (lf 7583703081) (lf 7583703081)) (node (lf 8560262142083443769540) (lf 109963242962996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 950360687853895722) (lf 7315693637) (lf 7315693637))) (node (node (lf 954846693886673028) (lf 3375457) (lf 936853183346114622) (lf 954846693886673028)) (node (lf 828761849185206420) (lf 819754091852234780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1712209) (lf 1135023662652096576) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1044951125180874820) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11074084997) (lf 8523800679) (lf 8781695088973470040072) (lf 11074084997)) (node (lf 417827) (lf 13087637548) (lf 417827) (lf 417827)) (node (lf 4362559517) (lf 109961766567966) (lf 4362559517) (lf 4362559517)) (node (lf 1777875) (lf 1071972718918615048) (lf 1777875) (lf 1777875))) (node (node (lf 15944059559941) (lf 3514795) (lf 7674647256766074994708) (lf 15944059559941)) (node (lf 7315234859) (lf 9663905808) (lf 7315234859) (lf 7315234859)) (node (lf 55531042086981) (lf 1144046255204073512) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980386013) (lf 950363984912433172) (lf 16980386013) (lf 16980386013))) (node (node (lf 114908697059469) (lf 3178809) (lf 7674638261661448142890) (lf 114908697059469)) (node (lf 131953275011216) (lf 810731500105793560) (lf 131953275011216) (lf 131953275011216)) (node (lf 8634004080183119200394) (lf 9371783759039157452854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 6912794663) (lf 950360688256548912) (lf 6912794663) (lf 6912794663))) (node (node (lf 12282159251) (lf 3342697) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 1144014369366392860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843418129) (lf 8855365006862502707272) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080995317913796814) (lf 134154579509356) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 10134560903) (lf 16980599019) (lf 765688909715030028) (lf 10134560903)) (node (lf 1026919682161262724) (lf 13087752250) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8389042205) (lf 1135006070465789992) (lf 8389042205) (lf 8389042205)) (node (lf 6510288981) (lf 1004403881369075724) (lf 6510288981) (lf 6510288981))) (node (node (lf 112711552835717) (lf 3490065) (lf 765702103854563364) (lf 112711552835717)) (node (lf 792728653582860428) (lf 98965710602256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348688) (lf 950360687451242532) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7674638247921714299016) (lf 3522881) (lf 7674674293757002055728) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 123155503644696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114897932) (lf 927843783054721082) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960348811304) (lf 1004403883919212594) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10268876937) (lf 3228021) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 138546787123228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178595473) (lf 8855392031758801862734) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 8781289765007005958152) (lf 13577312605488510795824) (lf 13577312605488510795824))))) (node (node (node (node (lf 1106053) (lf 16443662515) (lf 7674611221371986198536) (lf 1106053)) (node (lf 1946378261) (lf 10939072540) (lf 1946378261) (lf 1946378261)) (node (lf 11511025036863824265240) (lf 1135039055815114780) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728659) (lf 116010288668720) (lf 1728659) (lf 1728659))) (node (node (lf 84122371432583) (lf 115457101795695841518534718) (lf 6493920524759159963662) (lf 84122371432583)) (node (lf 57727112241161) (lf 14227767363) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341883) (lf 113254932676648) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608356753915930) (lf 950352989393338382) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113810124972175) (lf 3522847) (lf 1044925280752042020) (lf 113810124972175)) (node (lf 4228177935) (lf 112159850332176) (lf 4228177935) (lf 4228177935)) (node (lf 99135164195684672269221896) (lf 7822257255745224917044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 1004407181648838694) (lf 1892515) (lf 1892515))) (node (node (lf 83417800140907063963435012) (lf 3375445) (lf 7674728341350577111096) (lf 83417800140907063963435012)) (node (lf 7852171285) (lf 327708) (lf 7852171285) (lf 7852171285)) (node (lf 131405666967751) (lf 13422362688) (lf 131405666967751) (lf 131405666967751)) (node (lf 1126030764498567338) (lf 1071979319209607224) (lf 1126030764498567338) (lf 1126030764498567338)))) (node (node (node (lf 872488965) (lf 139104664461525) (lf 7231979435594699227144) (lf 872488965)) (node (lf 15100797081) (lf 13087522846) (lf 15100797081) (lf 15100797081)) (node (lf 105015911211163) (lf 94568603549726) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003002017000365523092) (lf 1004403881100640264) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 2885804043) (lf 17047617760) (lf 828740404009959438) (lf 2885804043)) (node (lf 129205167022219) (lf 684626312492679184) (lf 129205167022219) (lf 129205167022219)) (node (lf 4362592313) (lf 1135020364117164072) (lf 4362592313) (lf 4362592313)) (node (lf 1810525) (lf 116008007073806) (lf 1810525) (lf 1810525))) (node (node (lf 26939175837705) (lf 3522863) (lf 9002839861568947552294) (lf 26939175837705)) (node (lf 35737416605713) (lf 927825091356753944) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262142083443769480) (lf 7822347327737772490804) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 950367284923760682) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087250813060) (lf 3490145) (lf 8781587035567761784900) (lf 954862087250813060)) (node (lf 1098979476296204436) (lf 918833285130780700) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 44535523155985) (lf 1144037459110920256) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735147) (lf 1098994320709419076) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 13221601413) (lf 17114783975) (lf 7674485122781442850828) (lf 13221601413)) (node (lf 1466531) (lf 12080930868) (lf 1466531) (lf 1466531)) (node (lf 8389091381) (lf 123155906297886) (lf 8389091381) (lf 8389091381)) (node (lf 1777815) (lf 950340894631034892) (lf 1777815) (lf 1777815))) (node (node (lf 42334217805837) (lf 3211529) (lf 8781505944386189901844) (lf 42334217805837)) (node (lf 3288702989) (lf 837748699420753936) (lf 3288702989) (lf 3288702989)) (node (lf 117111747322053) (lf 7527082324569524437036) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135030266232471756) (lf 1044951121959649300) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 14026940559) (lf 3178813) (lf 8560118005998136262698) (lf 14026940559)) (node (lf 92487031301390908245950482) (lf 837753097870065688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 42336231399437) (lf 1144014369366474806) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 950367285326413872) (lf 15638257831) (lf 15638257831))) (node (node (lf 6715326495144419672198) (lf 3260781) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 954865381221548060) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192721) (lf 123158724870216) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 6493884492663606050824) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11208351879) (lf 17114816699) (lf 7674638245168773726220) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 123156241842240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11658900732827557789724) (lf 954863182198259752) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6510288921) (lf 1004410478438940684) (lf 6510288921) (lf 6510288921))) (node (node (lf 918828891648401546) (lf 3277077) (lf 7674638258362913259556) (lf 918828891648401546)) (node (lf 3288686631) (lf 102264245534736) (lf 3288686631) (lf 3288686631)) (node (lf 13893181639) (lf 9371864818334892130348) (lf 13893181639) (lf 13893181639)) (node (lf 1843409) (lf 950367284521107492) (lf 1843409) (lf 1843409))) (node (node (lf 3422724115) (lf 3227973) (lf 7674701315354766327856) (lf 3422724115)) (node (lf 3825639475) (lf 86864103194652) (lf 3825639475) (lf 3825639475)) (node (lf 121510062301325) (lf 1135009369000771642) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110461640) (lf 1044951123972915250) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 13422362652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353741) (lf 123159127523406) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 6493992579054663139336) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 1597573) (lf 9224480056519836713138) (lf 7010555456314998652936) (lf 1597573)) (node (lf 10551960965571011592206) (lf 10939269148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717040857240) (lf 819741997224230942) (lf 101717040857240) (lf 101717040857240)) (node (lf 64327135043605) (lf 1004380791356112904) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110510650499205) (lf 17114783983) (lf 6789149494732342476814) (lf 110510650499205)) (node (lf 31338833158153) (lf 15033172035) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216672799) (lf 524328) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 950357387439915022) (lf 2056413) (lf 2056413))) (node (node (lf 7600770206283894702214) (lf 3260709) (lf 6494019617145101828134) (lf 7600770206283894702214)) (node (lf 11142112670088564097038) (lf 8855446040869469945872) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 128106595147973) (lf 918833285130879028) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 116009617686566) (lf 1990851) (lf 1990851))) (node (node (lf 99516071190675) (lf 3539285) (lf 1044936275868319800) (lf 99516071190675)) (node (lf 134702591025331) (lf 819749693805658140) (lf 134702591025331) (lf 134702591025331)) (node (lf 113813078204559) (lf 13690830912) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792429645) (lf 1004417078864248894) (lf 68726792429645) (lf 68726792429645)))) (node (node (node (lf 1409392645) (lf 1135041812513980628) (lf 8781505937789120135176) (lf 1409392645)) (node (lf 123155906756752) (lf 327715) (lf 123155906756752) (lf 123155906756752)) (node (lf 855786745484361882) (lf 100066161770526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680007) (lf 936823494854443016) (lf 680007) (lf 680007))) (node (node (lf 13624254603) (lf 3219847) (lf 6789140490831622602772) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 774698303697944592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1441187619047669808) (lf 1135023662652096552) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321693) (lf 1098994317085540366) (lf 6510321693) (lf 6510321693))) (node (node (lf 10035244958226898321416) (lf 3162419) (lf 8560226090190170095654) (lf 10035244958226898321416)) (node (lf 62125695639569) (lf 86871619387416) (lf 62125695639569) (lf 62125695639569)) (node (lf 7181279307) (lf 123157382692916) (lf 7181279307) (lf 7181279307)) (node (lf 16443547845) (lf 116009886122026) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080563219) (lf 3195235) (lf 9003056057440805912656) (lf 2080563219)) (node (lf 65424767508531) (lf 1135006070465789980) (lf 65424767508531) (lf 65424767508531)) (node (lf 62128917192783) (lf 17046683712) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 1098994321514725456) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 7231862348606289805445) (lf 2056315) (lf 6493992581253686394892) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 12214255651) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362510381) (lf 837764092583575592) (lf 4362510381) (lf 4362510381)) (node (lf 1827015) (lf 1004393985764278284) (lf 1827015) (lf 1827015))) (node (node (lf 81000834017453136196747268) (lf 3244301) (lf 6789149506826970382372) (lf 81000834017453136196747268)) (node (lf 7315234853) (lf 954842291477217296) (lf 7315234853) (lf 7315234853)) (node (lf 117111478853765) (lf 7527091331768779194412) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 1098994317488193556) (lf 778271) (lf 778271))) (node (node (lf 114908697043081) (lf 3309885) (lf 9002893906963499352106) (lf 114908697043081)) (node (lf 133602945179827) (lf 927825091357048856) (lf 133602945179827) (lf 133602945179827)) (node (lf 59928820162573) (lf 113261912113206) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 1044951123838697520) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330573011789929414664) (lf 3375473) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802102669479) (lf 1144016568389681180) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573325) (lf 8855365009061525962828) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 6051171642093026263048) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 7305658333200028598407) (lf 2072701) (lf 7010591487311040937996) (lf 7305658333200028598407)) (node (lf 126455045701766) (lf 548928) (lf 126455045701766) (lf 126455045701766)) (node (lf 4362592315) (lf 1144014369366392872) (lf 4362592315) (lf 4362592315)) (node (lf 14564368537) (lf 1044957718492545036) (lf 14564368537) (lf 14564368537))) (node (node (lf 1140973579) (lf 3424537) (lf 7674647265562168016932) (lf 1140973579)) (node (lf 4228259879) (lf 1008885487811166224) (lf 4228259879) (lf 4228259879)) (node (lf 13893165191) (lf 9298113870836938735660) (lf 13893165191) (lf 13893165191)) (node (lf 876647) (lf 122606553235492) (lf 876647) (lf 876647))) (node (node (lf 12013707411) (lf 3408201) (lf 7674728336952530599984) (lf 12013707411)) (node (lf 3557187621) (lf 10603446300) (lf 3557187621) (lf 3557187621)) (node (lf 936861435992506508) (lf 113262180548666) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957033582792) (lf 1071979318806954034) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 13690830876) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709085524113) (lf 123159530176596) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 8560027915313891016712) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 1597575) (lf 68727329169461) (lf 6789203534629336137736) (lf 1597575)) (node (lf 10671579279) (lf 131952334995484) (lf 10671579279) (lf 10671579279)) (node (lf 4228341811) (lf 927828389891735582) (lf 4228341811) (lf 4228341811)) (node (lf 134704738771141) (lf 950350789967396872) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 7379382255801213173892) (lf 17114833137) (lf 8560054940210190172174) (lf 7379382255801213173892)) (node (lf 57728186064937) (lf 1135039055815114819) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200551866527) (lf 954873077803057192) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826971) (lf 950363984509779982) (lf 1826971) (lf 1826971))) (node (node (lf 927828394254614662) (lf 3211559) (lf 7674638259462424887334) (lf 927828394254614662)) (node (lf 1450033) (lf 138548129792016) (lf 1450033) (lf 1450033)) (node (lf 128107668906181) (lf 1080962874132135988) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 1098994318696153126) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235077) (lf 3391835) (lf 1098979471933669432) (lf 117108257235077)) (node (lf 101716973625493) (lf 954857684640038940) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191291231262545068174) (lf 1135020364117164096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016382146554406048989228) (lf 1071972722542493758) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 4630683653) (lf 9298262528114529304756) (lf 936823496532164616) (lf 4630683653)) (node (lf 15033630864) (lf 138546787147816) (lf 15033630864) (lf 15033630864)) (node (lf 1126002723126591642) (lf 9371783745845017919518) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 974919) (lf 1044951121154342920) (lf 974919) (lf 974919))) (node (node (lf 11476885643) (lf 3285391) (lf 6789149498030877360148) (lf 11476885643)) (node (lf 3288703019) (lf 900799095143366672) (lf 3288703019) (lf 3288703019)) (node (lf 1630403) (lf 1135030259721961512) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 950356288330924052) (lf 6241755165) (lf 6241755165))) (node (node (lf 10035389090457605734408) (lf 3359031) (lf 1098969576329019430) (lf 10035389090457605734408)) (node (lf 11879678096) (lf 954846689523728408) (lf 11879678096) (lf 11879678096)) (node (lf 13758980235) (lf 837769590544482358) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1098994318964588586) (lf 1892455) (lf 1892455))) (node (node (lf 10671562903) (lf 3178857) (lf 10671562903) (lf 10671562903)) (node (lf 93694038668630720082395158) (lf 954863182198259740) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62127843418185) (lf 8265060189303468556360) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 1071984269629177960) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 1543626759) (lf 8523833451) (lf 9002749775282748817420) (lf 1543626759)) (node (lf 125906229502117) (lf 102265520652346) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389140525) (lf 837768490630152232) (lf 8389140525) (lf 8389140525)) (node (lf 1630359) (lf 1004399483322499084) (lf 1630359) (lf 1630359))) (node (node (lf 112711552835723) (lf 3375377) (lf 8781397866791225835556) (lf 112711552835723)) (node (lf 95119232770189) (lf 1134986279256391696) (lf 95119232770189) (lf 95119232770189)) (node (lf 125908377182341) (lf 102266124582956) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826975) (lf 1004396186398179364) (lf 1826975) (lf 1826975))) (node (node (lf 11879456905) (lf 3408193) (lf 9003083058147849257002) (lf 11879456905)) (node (lf 133603213631667) (lf 109961363914776) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827939109294114947140) (lf 138550679928886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 1071979318672736304) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268893333) (lf 3506545) (lf 10268893333) (lf 10268893333)) (node (lf 100617327796375) (lf 116553870213148) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178595529) (lf 123158993305676) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 6789041405042750504968) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 40133852274697) (lf 14020088513050675347548) (lf 828739304498331660) (lf 40133852274697)) (node (lf 31338833174565) (lf 13423370312) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356211743) (lf 954865381221548072) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008925627771322520) (lf 1071979316256817164) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 5301739535) (lf 3440925) (lf 8560118002699601379364) (lf 5301739535)) (node (lf 7449600049) (lf 7527172381168909221904) (lf 7449600049) (lf 7449600049)) (node (lf 57729259987013) (lf 9372026947921477763116) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 1004396186532397094) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 3490125) (lf 8781478939281100046386) (lf 1220629)) (node (lf 3825639461) (lf 102258474024988) (lf 3825639461) (lf 3825639461)) (node (lf 1695823) (lf 9371954898024021098554) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 950367285863284792) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080595987) (lf 3441023) (lf 2080595987) (lf 2080595987)) (node (lf 31339772715033) (lf 1135020364117164060) (lf 31339772715033) (lf 31339772715033)) (node (lf 8855446076609906966672) (lf 139652204838996) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16174948529) (lf 6789149491433807593480) (lf 16174948529) (lf 16174948529)))))))
set_option maxRecDepth 524288 in
private def p41067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ec25c872b007e185c926903d0e860a34927882711e2247445a896b137e13343b08793207d23c6812828d048614c40308fe3029a0cfa461c8c311e1493e146874313ca22dc4e087610f9e0d02926c57d084e30b412487352497099402692479fa63fac1089247207549264f88922a48f40fc2bb855b05b22e72921c2430afa3fac2138c5b204a05bc40383b5069e24dc45a89e3185a40ec3958617104548f60a683428afb40fc028842718b64094124857d1fa6490c1b68399074a4084821887d048e201c39282650dfe1c0439a903d1042278c45a891d126e48f48019245069a1074212900f016a0ada922c3b104e948f6123828d076a48f2921c051084e490612482608afb109c16c8c2d0af948f62988009069d15f606284270af948a613b922180320ad22bed03b0ab633b42bbc57d0d2a15da213c24905c20b6c81f8fd3201e48a4910903b0e76109c133523b8a7e15e291bc01b09e606ac91ac67d0a5d10a61128234884f488481d873b207e0b847e982db201e48a4056877f05760db491a8feb246e40841cd90430e4a410c43e8feb006e0844056877f048a0aec71d8e371c7248ec45a8923054e10a4213923d0f46035c91fc9d111b7269446d523d842212f42a4855d0aa21394274868f0cea267431588cb0d961b0c4d386e7181148ee01b8211097a234c4f180d70a9213a491cc611104d48de01b8211097a02b4122842502de0a9c49188b511a623ac06b81930a921844274523586da1dfc1228399074a408482184250e4a21f440382a7124622d44f18820a4430b847e982db201e02b481f877f048a0aec393855b007648849199021084a0a9c49188b511a6272406b87a3042221f47f583a5208548ce01d84b907320e6c7f590430422185c06b84cd2463235c915c9ed12dd48861708fd3007640fc2ad872709720b6c8079229015a1dfc12282bb0492099c3818739208621f43d189c9139a22d445d892312de0a9c266841d084a185c81092211fd548a6056877f048a0aec1248013005a015412e805120763fac25c87270ab6084406b88d311ae22d445d892312de0a9c266841d084a185c810904319d3203c1b44c5b849230b481d8c5b002200b402680511fa63fac66b826306da0e4c1d090212086091c0b788070c2e08440c988eb116a24dc1a8841d084a0ac48074cd780a23fac0268fd3005a004425c82490e021c7439c903f2086156c30b84cd12de22ec46b82b5201e02b4164821101ad316e616903b04920984132836d073e0e4c1d087010e3a3fac8109043207e05bc30b8247100e21f441289e3116a24dc1a8841d084a0acc8074c2d8492015439d826494870c1c82087f5015a3f4c17080af1fc605141a142af94860c1c189900f1fc60abc05d82b0855f1e24820878d1c7a0abc61692292006487418890192062316c66b849d245633bc03887b50b3a33a262dc26d18b548be4e6922d93da2452915c49b029a0452914c7890f1a30b43848a43244f01bc13b4c2da08238f47f185a1062a33a481887b5020a33bc24f8c2ca44b1ca401e825aa4471e3406082b6a44305dc1b4521f860a3f8a4dcc8bb13721bf290ed00314860c7c90582f905f6486e7f19041243302ec90bc789056948563cf892313e22722909c8df023b27ec482411b8236006408e520f901e0e6c41e4b11872e0f2420b4b099fea0e2c7f54b019602483c58485bf0b522c42580d21316122c1c2d68b00a427484c6e085af1b8d484e2e385bb1b7548465738b15103e2c7a907c5cd0b8216d46eb520d95ce2d2403f8d2696132c2458685b315fd40de62e875f19cd403681b8ffb20120bdc8065037a06e40041788ffca06f0c0c17790169fc303043564fdba06e3f6c80682f31fc13f6e17e82f11fb540de80b8fdd06124022808c0bd0d593f9e81b920d1fce0c24808520d862a0c2c7ed5037a01a3f841869036a417400c80c82ef201d48263fc87798ef21bfc3bb52078ffe0d12902c6d90c1219cc3315203851209f47fb52018db2175c29d859ea3bf1b6c8ef451f816a0b7407445178a3e145c33151ff8f121f1a7a8cf511e9e198a734ce691cd6198a8fec42b06d61c4415c51fb8f160ad28fcc43f23ef21cc438871aa3eb337411591f3840a00aa298c74304dd14ae298864b0a5547c625e86250e6e13a23c3c7870f0a1ab28f7c67d03e947b64d4876993ea26423b3c7690de21d9a8f5c6bb0c36084c47fc99313de23fa8f4c6b704261b8c47e89f51351479e29a8560930f150c2d248918dba198c44886ac918f231c4c351e59136478231ec6430c7a22228f1c6db09de14ec2ea859ea3c31b642ee91df89de168a8eec4ef0db217742cf51db90d2220a8ecc53b0ae5475e7fe9015051a406a3e5c78905711f263e587090f91475648289fb11e5474e36b820110c2086c4c5c88912db24344d88a028ba71e3435644398a0a13242e9896d13e6262a21bc4390d5610da8e8c77f0f3933760e2820304552e8666e8bd1088a2e8266ec44708ba33728e7c3390b8e032c09d51cb8dae07e48e551cd94a6293c38d51cb88fe47128e4c6d10cce1ac437251c7a392471c6a683f91a4147265ac8b4b07ea2d228e3c40307fa341a8e2c1bb0431470e35985c50ac14706820903f0faa406205bc6d10b9e19bc37440b3816602dc35651bf82ee0d9a8dec24104ad46ee393872f2225) (q (ReplayFast.packedGroup 6 0x494603a8662a4371844821887d0e4a3fac108921b08e122fe923921d055e406425a86f5208640fc43e8c5924861c9492c8fd30712497c81083991fd608442388955117e273c928525f855e406425a86f5208640fc43e8c5924861c941c4880724ba273445d89e71041497637a9043207e21f439282af24a24062923c2af203212d437a9043207e21f462c92430e4a49647e9903b097200ec2ad925d099213f492388bf139e1e943e787df238240f43a48772a48f40ec92c8fd3207e1bd48218725055e406425a887d18b2490c1c492471fd6092402882670732408440389e91041497637a9043207e21f439282af203225bc45d89cd24a349443d2525b89721334412897113aa27a2923c55b007612e443e87250422185c23884cd2456254a62cd259185a31640289246a4b3013462c82df104d495e4f8894ea4a71524075524387120abc80c873504be40f414f8c6098b30abc80c84b50492099439a903d053e316246ac8d513e624c237ac827055e406412486f5083a335c801895104ee006403787cb1fc60c048204cd7855e406412482fb05f2274e8208fe301761f2a4a8c2af2032092438487550572410405d83011fc522de139827500321c2415c46f5904e274c16f8fd3055e1ce492983892032092466b8267074a0e841cd8feb204a40841088037096a091c0b7846b129e25444a988b5116e22ec49b89c111da1e6c1a8818f07620ed437a86f907fe400c3b082750e9e40f266bcfd3207e0e2402a825d00a240ec2bb8feb0ab608445d749d3904e1ce41c482af203209241318265074a0e841cd8011009a3fac81290211fa6084425a824713a611ac4a788b519ae24dc80183b50f35274e124841d0561209e80782af2032482c179882700de3f8a413d00f055e4064124920b05ea09dc3aa904087130e2415d882687130db4157901904920984026903f24860e22462c8c513a549564f8891ca4870b4c7e95215815a156c90a82a6a43b092402a873b04cd0e269219043207e0db41579019049230b4131826120761bfc007804d00a23f4c2bb8feb0ab60df41c4921d204240941e5827a904f490c821836d055e4064124838306f60e3c81290211fd601441338703237e0f2c1e48826a48740fc1b682af2032092439c8267002600b4026805500a23f4c81d8feb24a6490c3bf900f07020de48129021101e33a41b3842b0796209e4139030a4a740fc80c92518f9e1f7c8e0903d24971d243b85243a07e1c9c2ad84b90e721e7c4e688bb12de13343088379241e4082490c8bb124148ce25f80710b361d4c27d4c5b91361f12521d00f2032482c17883d9206123c638d802b04e21c6c0158853039a0fba413c2f72005208e01082a906d115f64078838884f21dc41c42af884e316c812857d1fd60e042138249055e48a480788272062208c132800f04e60f648108425084e0abc914900f104e40c4124882304ca003c13b875520821e0c13983d9204201347e980ad076223c42be8feb0f3624e445d82c5124a0a9a413c2af11e2209a411c57d1fd61ce48218427055e30b439a852b24861c7437f9229201e23c481d803f0972092413a827700b201bc7f180af1486108481883d9204205bc403800d1046492c4594a43876215f47f587392086109c1578c2d0e6a14ac921871d11e2209c81883d9148548a61248cd704ca1bfc380922891e323c42138249048a091c807902119ae099437f870104ea0d4c1594cd7801e004413b8709056923c62138c2d207609241318cd704c1209e21382af0492209c008801904ca1bfc13b48278afa109c616903b11e2410c919804d104e40fa925c9f113c5209e7f586170e5600fc25c887d104e27a445f8971099a15240ac80eaa46715f42138c2d248d486e4a98ccf9176279c4134a43a042201c3cd8937116a278c41148f18afa3fac2138c5b204a092439c826504c601341cd8fd3204208440b7841f076612bc1a58937116a253c23588cb85b240fa3cdc16f069513fe181900f06220c3c90d43bba492253a157d003048615f47f5842718b6409481f82af201e0b1c1dd802d009a01547e9903b0aee084405687270ab6333c91980d72042234c0b783b5084a22d449b834a87770eec821903f055e403c163877f0e72400c121857d1fd6109c62d9025049209a41cd902102de0ed4212834b127222ec4928a43054d0abe1dd90430e72400c213824904ca40fc1248011009a015415a8fd3207615dc3c4855b05b20abc82043bba00615f4213824911e20eec81e8735185a492a1ddc3bb077b21f481f43bb884e316c81287210afa3fac14687430f361d9427e9243104e27a445f89710ec20ef41dd881924a2141c27f903a8a0f12f402a873b09c913fe2be8feb09fa490c39088191c7638dc71c84b9098600fc28384ff099a19144cc88cb134e494c2138cf50f2a40fa929c62f0d5e1b2c36186e31c0549462be8feb0a92494481d84b9007e1332928c42718b640941dc90310afa38e425e80550e76139c364862b0ce640fc3e787d12082493e44d88aea487184430b903b13cb12f402a873b09cd1e6e2138c5b204a1c841dc9031248640842be8feb0492270445b89cb13ca209c41086110c2e1bec81d84bd00aa1cec2748549207e1e8c3cd82d9058e1f447e9900f208202d4926c42b0f9523c6801857d1fd6109c62d9025185a) (ReplayFast.packedGroup 6 0x840b58ff504821cb401e825b122a27b44e68e391c7a184430b903b0ae2403c81f887d0efe056492987a28ae30b7493b92230e021e2c27485710d5923262a4903f10fa1dde3bf87a282f30ef40b58ff504820e5c821872d06da0e547f5803d04b624644d28973122e2754477891513da27348f8824f1c7238f47e9821124f6400c3bb8283207a49cc937836b002600a40b481790326184430b903b11921ccc273851724ff1d2c38d48c98e0223242a484e8a4df05ac7fa839720861cb41ca8feb007a38e471e83cd079e1de427e851724dd49ee12783cb06d6006c13947779fa60e547f58211077a05ac7fa8241072e410c396836d007a096c48a89ed11ae273448889f1123a47c41278e3d24f649fc940873f0e861d1481e904124e647fc15c85430176167c2778776a503093c0b58ff504820ae401080bb06d63f8c1d8806104dd49fe7e9900f015a0344090816b250149ee7e983951fd608441de816b1fea09041cb90430e5a0db401e825b122e2754477891513da235c4e6891113e224748f888c90a9249ec068812124fd4a06175833ea4ff1dec0b58ff50e5a40fc43e879d24fb1f3c1a2527b8e261c040b58ff5007a093c1208007001602b40c9900f0c22185c3c4903b208213a43a2801304de0ec41b548c98ef605ac7fa872d119149e627e8764a4ef0b7415b525b8fa2496a938c16b1fea1cb43e787f524e10ef61b683951fd60e5c1de9042a4cb1f44932527589e600aa1dec80302d63fd4120872d007a096c48b89d513d20ef4410527382d63fd439687cf0fe249c6820903f10fa496a937d03b24db12e430b84caa3e3406492691f10796093c936827b0eaa410417a900f08560bfc818526d80de3f8c179900f08560bf481851f1a49a0f2c8f89018a4d7093c384871104f6006c1b55269a0820c2c8185261849e4982933c211248947c612791f124c30064010827b0e160daa8f8c24f24c209ec00d806f06d63f8c38882f323e1498638487550572410417a900ea49b4064127900305f2482c17d82f71fc6410481880bb2499497e120872d071a095292ec0bb0571496e3be879ca48b02ac09280d0a3e30ae480741ef8e66105420d83cd079e07bc8e8c5170cc61d343ba50218cea198a67ec0530c4a06b2667c77f153b1ca43ce427980ea09e2525c05323e1279e1b6824b02d63fd45848377071a408482183cb101e46fa4e1c9ed1385268e1058209005524de7f1875511f301bc13d48c9a07e21f43d148b39166003245fc06f056a1c2413d48bb9fa640fc25e903b0aee156c52548b5841210ea402c80f20851bd60c7855983a2105a114c22902290e263ec8760855f27b44e6426189721cac30b84cc82d705ac157901905a240fa0b5c6f5208622fc1308013005a013402a80511fa640ec7f583bd02d505b64f8893682d7185c3958211204a0e241579019049238ec71b816b08e211bc258841d206205b454f816f20420e4c1e4836282db0924401880720420e4c1e4836682d7185c39584b912a622ec476896f13ce064c0ca84cb099a20940b5816d0ce215642a788050d1e268c0ed8827919223e2130c6f5208640fc43e872524be3fac45f902507120abc80c824904c21bec403902107264874133903b0e6a185c81e87df0f3a333c4e642618dea410c81f887d0e4a497c7f588bf204a0e2415790190492209c8108393243a0984133903b0e6a185c01f925b207a20942ad87df13ce3f4c45d82df139a47448074827904e1bd4821903f10fa1c9492f8feb07120abc80c824702de2a7445a893706a20d3c20e841f076240c467e87350e7640f481d87df097249948e0d0411136129267ec38924be3fac0b78247153a22d449b8351084a403c37a9043207e21f4392824904ca0b7c7e98211006e2a7c3088617207612f427486cd11062a863538578953f20940c989eb918627aa54ec6f5208640fc43e872524be3fac1c489c913c620943088617207612f439d84e90a924972413d25f1fd622fc81286f520860e241579019207e1c9443e8827238240f43ef9261153e33f454e8cc515420e4c12f82892042400c403816f24ca41049228937116a27244f187a5104a490e2a49242a48b1d541c48249248949963be874124c5470641386f5208640fc43e8725117e409415782490e6a099c3b883930e7e1d2481090412382091c403877d153e498e3ce92578dfa27244f889b4904f1bd4821903f10fa1c9492f8feb117e40941c482490f9e209c81e87350fda0994133904107261df4810879d048e201c0b789c9139a22d445d893711da0d441a784250762403c16f8fd30832084401b81d1031d209e37a9043207e21f47f588bf204a0e2415790190eba200493083932042091c403816f104e40c420f84b106a211b466bd257126d209e45f90251136209c931841d094a0f4466b9002a4c705bc37a9043100e091c43e872507120d4449b88b5129e278c23788250422185c7e9903b05be30b2922d245069d49861c48d3aa4bf22fc812839f24b307a420d52478e9e1dc2921c6110c2e486e274903a98b301c43314951897a13a245fd2591fa60abc80c84b50dea410c1c482491c7238f481f872510fa31649219247097a015490e82e9117e152427485070c2219d490d83992042201c41289e71176254c236841d083e335c818900312a222dc13b83e507c6))) (q (ReplayFast.packedGroup 6 0x96c48b89d513d224544f688d7049e1c0c38887171006203c15c9043002202a443e88252486035a003c2dd1fa63fac108816b1fea090415d903f0e5200e40bc902506fe096c48a89ed11ae093c71c8e3d000e004401280a9055a208c06b83af0a92156c81d873709d2139438d861f10a613c429786630e9e1d241ed83cda00641041889030800f0b747e98feb042205e4812816b1fea090415d903f0e5200e41bf825b122227c448e891513da235c1278e3d05721f2c38087090ef61e2c82083cd10ee21f482180072062109c80183df07c22274127883711564814310c07504ed109e127926e800f0ec40b58ff5007205e4812824107b2400c13f874504de0c4c02c80071fc603440909276879b05ac7fa82410e5200e40bc902506fe096c48a89ed12a6273471c8e3d08e21e8c3ce925b095e156c3e7903d206240ec1ed83dd0a2e1dba1dec179204a05ac7fa8241057640fc39482dd1fa600e41bf825b06c624544f689cd049e0ef41ce904310fa0f342134571849e0f641b591fd0e16006413d442790fa05dc0b58ff504821ca401c8179204a0dfc12d891713aa27a491c81a6879b05ac7fa87290022014c81d855b0f461dec15c43bd82ee0aec81f82dd1fa60d8c0b58ff504821ca401c8179204a0dfc12d891713aa27a4127836919d21c44401904310fa209430881ab00220ae21b1c16b1fea0904394803902f240941bf825b123226944b9891513da254c20e842b206212bc236846b10fa08448218feb073a05dc0d281a900a6334a0f7c0bb056905e61b183cb20060f24818817906ba0d7c1e783cd06a60ec48f8824f02d63fd40f783bd0606403c0b58b091fd610742b88911122a27c44f6891d12a6109c82184ff0ab30b7481f8fd310fa084423744279fd610740b58ff5048238e471e8559207a0a0c3a1826f09fe016416e82a91fa622ec015821100ae11bc39b84268ae305ac7fa8feb007a2c241208e391c7a096c2b8872d207a1564821430f860640c20f7c3630796400c1e49031049e13fc0b58ff5049e05e41b18353079a0f241ae83cb200640fc0f786f51fa600e48188303201e24644d289730e520f3c71c8e3d05520c3c7f186230c22205481d84bd00a6188462c802a8c4705ac7fa836307620b5c0f7891113e20f2c80183c920622474181900f02f20aa412791f106a60d7437a8fd3122a27b446b89cd100a188c2a4855b207612f402984e909c600ac39992368c4705ac7fa80390482035c06c80070242188c1378283068a1fec81e462382d63fd439486f724fa1e7a0f7c16b1fea0d8c0bc835d06a607bc01c86f51fa507be0b58ff505ae1ca41b1817906be0d4c8f882411c7238f412d8571071a40f4821873103de1fec41e87710ef2188c3a6852899a740ec30888158972156c26646f5809607a40d245598e62343a1b1c16b1fea40fc16b816b1fea0d8c7e98039207e15648e890430e5a05e420e824f04821bd443e825b122a245c4f689d512a627a42378211100a3fac3088395237e200c4124363a07e05ac7fa855923a2410c3968179083a47c41278241102a0b7480786f510fa1dfc669825b122224544f889ed1246273415387a306c602a4057854920623f8c0a280eb24f7003c93bc2250229334e0b58ff5007a3fac1ca8414902b40fc2ac91d12086093c0b58ff524ee00b4020803d20763fac25e8395237e1c0c40a86f510fa334c44186cd0d9613a293bc5590dea05ac7fa855923a2410c39691f10482096c48a89ed139a49c40ac8346a4b3003c08a51d1849e0e5c407836686c70c2418183631fc601bc80149e7934a25ca402c2111fd60e540f481a88deb093c0b58ff506da0e3440283668ae305ac7fa87230482096c12b89e70a611566464903f02ee05ac5848feb002600840bc841d23e23fd41208729244a24544f689cd12a61564821887d08de08442b88fd28ab305dc0b58b091fd605e41b0835902d2004c01091f10ab205ac7fa8241244a245c4ea88ef122a27b44e68729007a06440c78611042220ec7e988770ae3056428f80eb201e15243bb45318506400a1b1c30304e6400a0bcd1f102d63fd40bc824f0a620d94407904306c605dc7f5839111920904396803d04b6245c4ea88ef02f605a437a8417042207447e98571032114c61e59003079240c40bc824f0a62410c93b8ce89a1f106c41c883d0d964742298c3c920620f3c1e688c902f247c40b58ff5071a14c481e8d0f175211dc5d54d0f82d63fd41c68d0f1a123334210900f05ba3f4c10892591fd5343e0b58ff5071a206471c8e3d088e1fec3bc841b0a2e19f40f4903b0c5a3fac30b8d0e98bf318462f844716f514c60b58ff50796400c1e49031076223240bc91f1049e0a0c92f853106d249de010926ea4e7012c0d2526f86060c4480787cb2081474633b91d10c5149762b586ac8a631c440b58ff5048224444f8891d24de40f4141853100c20c0c7f1925d201d49be38587030ff61dc237ac8c902f2093c0b58ff504820d941b1880f02d205dc8218feb0e5a00f41c8825b122e275447786f4919305ac1de8ff482f305ac7fa8179077b0b5c81f4179872e410c1ca8feb23e2093c1de817911920dac1e483cb2062400c181900f05ba488e05a82b0919305ac7fa82410e5a0db401e825b122a27b44e680210026056428f80eb1192403a2b8c0290026) (q (ReplayFast.packedGroup 6 0x2bc9058a43126d001e0bc902502d63fd41bf816b1fea0ab47e9803903be03cc1208007083a10ac465900f04a602b448889f112460a9c187c77f207d001e003830f201d001e0798007049e0ac4159802101761e242b883db9fc641041899002861f077c4648427122a27b44e6891113e2248c1568fd3000e05ac7fa8241015a0f6c93887f5061e410c82086230f063fac153821108922e6a1edc0f3000e0d0c0a68fe3060a0c34801904107b249ac44d87550f890c3e0b58ff50f9e333c81f4309817e1ab2156c8c9049e001c1849223201e40fc079824f055a0064058830e855b001c15680f307b60c24079830520060c341ec91c0855b1dfc0b58ff50e52077c18482ad084e24544f689cd122227c44918007048215243d1879f0f9e48f47f180af054e112422a8b9a8613077c079800702f240940b58ff504821074215900f06fe0b0c2138911122a27c44f68923139a40fc394877f054e02a40578fe3028a0c242a4879f0f9e0d0a1edc3091fc5077e0798179204a05ac7fa827f0532400c0ef903c861f3f8c18683052082400c3aa83d904f50c260a2927b01d903ce464830881df03bc00880f286130c3c8079031000e0c241858fe3208205343fa8342861f0c3c818800702f24094127816b1fea38f421a837f095e33341a98cd50772400c24a8ce307be410444e83150eae0f6a1efc7550f12488413d430fa0620f7c0bc902502d63fd414c830f20790f7e818800707be403c464842118ad0f7e8188007049e0ac415984ff00321c2413b900287b723e47f1430f82d63fd40038179204a093c13f90030e9e25547f1830f0612403a187c2b1003209da156c179204a05ac7fa8385070e3fac311904283bf093c1ec874f04e9001e15682bb02f24094127816b1fea090471c8e3d06fe0c3c80782dd207e3f4c394803904b624544f689cd12a61044820877d000e410c43e925b0f4640f42a4855b207612f43998559083a0f6c23882111fd605dc02981df07be204c0d0855c87b705e48128e391c7a12bc8188791102606fc1ed84a290271ccc25e851709c2139433b805303e91e463a5881307ba226442a455982d63fd4187900f207e1ca4208904104820aec0bc902506fe0b747e9803904b624544f689cd000e410c43e925b207a1df43d1855b20761ccc25e854912a60ab41278e391c7a15642368feb095e05dc029903107be139421581df0342145c2aec81306d1001e003841d0ab9001e407816b1fea090415d8179204a0dfc187900f207e1ca416e8fd30072096c48b89d511de0ab40e8824f0c463fac00382110f21157640a816b1fea090415d8179204a0dfc187900f207e1ca416e8fd30072096c48a89ed12a6157423784af042240c47f5842b0c452056407816b1fea090415d8179204a0dfc187900f207e1ca416e8fd30072096c48b89d511de0ab40e8824f104615742578461206210ac40a4823901e05ac7fa8241057605e4812837f061e403c81f872905ba3f4c01c825b122e275447782ad03a2093c20e8455102b188c7f580070f23063c0b4836a8c47093c311455d901e10448208179204a0c3c807816b1fea090415d837f207e1ca416e8fd30072096c48a89ed12a6244c4f98949055a0744127846b04223fac0bb839d06ce34241d8842b081240c413f8299062a400c81e89551fc510460bc9025061e403c0b58ff504820aec1bf903f0e520b747e9803904b624544f68953055a074418f87890f221044821880f104610742159031095e2054235887704223fac3fa839d1a3e1e4c68b85770aa31cdc41c441182d63fd41208179204a0dfc394803904b624544f68953139a244c4f9894910fa1e743d1855d0aa21f3c3d38179204a05ac7fa837f1c7638dc71e891d206212bc238846d03fa108c347899f13ea27643f4829908211e46187900f0f1205e4812816b1fea090415d837f207e1ca416e8fd30072096c48b89d513d238f437d87f5123a40c42578791208621f4410479185760c3c807903f05ba3f4c0bc902502d63fd4120837f0e5200e412d891513da254c40a87911046107423582111fd60e7468f4823901e0c3c807824f05720084411836b073a001a48ec789049e10ac44d82b90f8a1f2405d80c10ea6167a40ac80f02f240940b58ff506fe0aec127847108da084420e8feb05720e74411430f82d60c3c80183051fc60a94183881520810c3e0bc902502d63fd4127830f053240f43a7895508523f8c1849030861f05e4812816b1fea0dfc15681d10576109c48989f312920c3c127897304ea01bc3aa9041061a3f8a187c179204a05ac7fa837f07620f6420484af20610ab61879003123a01bc156900f12e7093c13b82730eaa0f6493449558e9e489a48ec30f20060ab48078fe306120c34818904111771d54214442782d63fd412088ba861f0ab4807830f084e487a45dc2550e5240fa40ac4e9028a0baa402c0bd0b2e1bde08a806d0cc51bd64ea89548c4705dc1ce8ce889d31fd41a24429849e0f6413a4427829a10a21dec22509450d8e361862a855b0aec0bc9025049e05ac7fa824105ba40fc7e9837f0e5200e412d8915122e27b44ea89cd11de0d8c1de8feb04220ab4003836b06ca0084009802902d20ebc15c81930e021dec30883df0f4621dc41b43df8a92156c90d42ad842205ac7fa82410e5200e40bc902506fe) (ReplayFast.packedGroup 6 0x4b1490f83f307f62d1466c92c303860d4c4d389fb120a27e438a923687d30fa444f8d0287d31adc45f8ce103f21b5c243845919a2487c5a292c3134e27ec48289f92396086c10c8cd90362190c1a98413111a1e9c1f480fb15c54b1624386d70d6e07e491189aea43f1adc0fc86d7243d0fa607a8a45020a33c436d83e924d14b0e37291c90cca33d4667c833199d485e1269216a58306cc0ec462b8c121b2c31547158dae1c52941c20b238b14fc35647159086190c38a83eaa00f1b5c24b91c49ff3181c0bf861c99ff01441324cdb8dae4a0a584c4ef161122fe45f8cdb185d23a64b488e899df411c7fc8283200d26064fd898099b733841038c5d19b60fec2008cd919a2126c6794cdb845e081c960886919c231741188cdb19e6106c36386d906460cfc5718f4722ca1ab437788a1114a459c2428cee99e721a462b4cef99fe16ec2e38cf30a7633ba66dc41918ba0c8c19f91651142121466d4ae1866a0ccc57052c198ba338411786c710d2126c20c8231044a0c8c19f90a106463d1c36c86ef22ce2b8c093812b20d6405405981dd808603a20eac1dd0c6a075295bc495256d4afe949895ca57b23dc4b052bb8c6a18cc1e34e3d8c1238f295cc0cb0b5e04ea2acc6090ab1276e4ee89da927f06d48fe48bf927e22fc617455d86a61572313c4d50c4d22fe6708869093e081c21d824f243222fc20c8c5d19b20fec191847d2576459245fc869093e081c21d824f2432336421e86dd037e08ac11680bb117e3174571833325714aee44f8340a433214490c903a927f24fc68152b9867e11f495c493f99c224fc61749af8646121425b493f90d2081c4d7843b127e0d4c22c8cd0927f33e449f8c5ca57309b488e493f8d6e33641fd8481127d26be4d78cf8a50b257425b527b8cd64a124d7c49b18ba26bc1fd8cd8999f1824365927a935f1adc2398c5d127f1b5466c8849064609b425b895d12ca27ec4d8893f135e333c1e351d7a2420a8c8eb492f92d224ba66dc47d19b54ade13683c6a56b177c8ef52b3940224ae4ee892aa5631b34441455d88261572957c60924f54ab63e887d7234d4866437849d040e4864953498b8daa262a955d2a9075620b441a871aa553068c0cd802aa54f1b7c0e5820704554a962478888a5471b2c44152a18196084a94fc53b0d594a760cc802aa5031b4435a885925010fa632e84f709ea09dc1f643e787ce19841f4498b9316086294dc6970d3210ea94cc2190c4212da94bd29706a6011c1d3529786a60eac1d3883104c9025604a808f00554a5630384c50c314a4e4fd893e933327ec4cc8644a523212c427871aa51f253c237528d8d1a24da315c6770c55259e4b48966a51728044c2c9dd13094a262f98578a50f032c03f8fd0a50b06140ec51d58dae125c8ea528389264712940c88913261b9290cd219087949ee0d0862aa4ef1b5424c891ca4e30d4c1d5526f8c1a1ab23b9c74f0ee549a62f385a2a49b216449b524380fe075a90dc6d51092486a91ec73504c5475642c91d5238948e633685cb0dc548de3d5888c92471adc491522392ba25944fd89b1120a26bc6678218a4431eac3f443638c120d8a90fc923036626cc10c890f92d2243a90dc4951111482e1e1894193de25028fec6b70cde248c0ec91f1935623de4f788f68f0727ec3c14e3790c238dc8eac96d126d470632288f313f62662821c95d12ca27ec4d88905135e086434286e48ae315c44fc4b098f7e1672521c6d104021b8c4d389fb03661234521486d96122412435c86d10d61c6a81fc60d10d6205a81dc6dd10de127c44e500f821e167a801c6090d9218aa7f5c6090c5538f626786269c7714ec2ba4e37837623f268fc6090c4d343e4d889ae99c747540ec40a7839213cc33140a5814a003c0534cd587fa12da669c6d701f60872667c6350dc9333619584b698b30d4c21b4c5786a610ea5cdc7b70f761c6a4f4c6d513d12c264fd89a68f071b543c14a43920a08624f4c6e5134e27ec3c1c90513f21e0a40ac66b0c0e20524a2c969128927664d789b112c9274e0bf83a69327269c4c8c9fb13f125de36a8849090222224b9c9a7239124de36a8849092e2222491c66f0dc924763d5888a922b13bc29748fd8dae11e4100821891f326444fa8976919727bc4c948c98c0e199c30e8823a3da472240ac61d03b2204e4c889f511e91e0e10c864311111d664c889f5120d1d5e4d8890c8e2b11cc10c462393ea23f2310c9050ae327ec4ae455d838621441f542578082095a2acc6c9099e18a227fc54323b912ce05a9216884f1d643ab866288231e243e2427984961d6413c440b849610541eb86630eb21882187c7110e2a05ec1b442bd8e2a1c240348276855b02d407441df82da24420bcc7370c4a2102079c7310ee1001e003924d01e6093c0bc903107b249ac93081df05723f8c807830d20821d5413a41df80de09ca0bcc007203205e4178900e82f303cc0039019049e0bfc17e89d281e705e4812816b1fea001c80c8291049e03cc81884b306fe0b2c0ef891313e6252417b82ff05fa400c8208fe30eaa01bc13d83b10815077e0bc902502d63fd4003901905220dfc21340f3883a001c80c842b201e03cc17a904081e705e4812816b1fea0dfc0039019201e0af41488427122227c4491830f000e40640b58ff5201e0af41278241054e)))) (q (q (ReplayFast.packedGroup 6 0x2ec90b4937892e4cd449b53438f6a22322ccc7870b32151a9a0c4ef0b3d4cfe43188aea673206499c533d8a7e15d24cec761133a270299dc32d02794ce62618618a66f14f43565043839a410a99aca0326671d5c10e53318932487a997c1b303f2085a8f6d1ed0c314cb635b86e503f24cae4d3811d042d4ca63b489a90dc94c9e262861b0abe25f44ca532581ea161a991c5892516222a990c61b0ed226a437148f98d72131447c861aa63f231c4ef41c5838a00aa98ec85911114c6e3c987e6a63319bc3745317818600aa98ac35502f94c4e39b84e4a62314ec2ce530f8f4e03d4276858890831eb42c4483b90821c0c41d530d8a6a1612985c6e323da1872984c1c502f94c1e3c387c6a60b23044cf5303a5a21d5c50193018f56223297fc73309c94bf63e88582a5f7015439d8268a5f304744d386e8a5e714d42c152b78d6e4bca934c35307cd496e68f923980a61392912c53b0b3d488e3d584951119485642c9276a4071ccc27051fd9172235a8fac4ef0a4d47ae02280490c5147a60e691d380d6198a861c4ef0a51410e0e3802a96133d548614a438e4e485221cc4b9087127ee36891fc93eb1b4482149f38da2488a4f8c6df23e927be30391ea93db1b448f449dd90924ada4eac66f1485232635888c8939712448e949c78bbe2c224dec6db24d126ee368923884af1cbc12b40a78dbe029a45bc24d116d26de38f925a87bf09341ef49b5850e480a3cdc2470f3526c6120922484371b5c10d46e98da21ba21a7c247069d0d36123834c86a3091c1a8434b848e0d2a153c245054d132625c84c8899712e426544cd8972133212ac24104a9096e120825a8b0b1b4c2c2461d8c0e187230cc6070c311b9e36886e691131b5444442178dae085a10ec6d70439222e36a888a910f1b54443488f8daa223a2c5c6d30b15162636985888b071b4c2c145878da6161a12cc24104b1094e120825291cf26c447349019362240245cc9ed117123b64f688ec929727b44a5499d93e62672489c9f3122526964f989ca92fb27744be48e593ba2392322c9ef0c8922f64fa88bc92f727d44bd499b93f6266a494c9fb1251256e4ad89c692eb256c4ba498d934a2632468c9a511a125364ea894c91df275447749a193e22682459c9f111651bf64dd86fc934326d437e499f937a1bf24cec9b70df91a3e4d0868e9337267434748bd933e1a3a322c99b0c89003645e800c917322e400652f78e8609be121826ea5eb06ec10cc6d704314bce33786e38da21b8a978c02106d138f633a86c91c79223636a888c8c4f1b2c3134261807e09820f7c24d03dd489e125922689670934259520f8e72483a674c24f19d14bbe3aa91fea3f709348fd49878db6261a3e5c24d0f9509a6124826884cf092413344e1897a1382273c4bd09cd205e306881682fb183c0be42638492098a132c24904c909ee125827a856309341584277849609da13ac24b04e909ce12582728c5f182431746298c1218a2316c6090c59151e260854689c712f427144e5897a13922cfc6db0b3d13ee25f84fa8573093415c42b3849a0aca15bc24d056d0ad612682b48b431b6c2d0459d8db616722d1c6db0b45169636d85a4913b1b7444e4ff582d63fd21b4c24f06d10dae127836a86cf093c1b34365849e0d928dfc24f237d4a9e24d92a6a07f212c81f495584962552914c2db2451337636f8cdc84571b7c11552ed89e2198a975c4ef0bc214ba974c53b0af14b9e021809ca5cb09b47ff52e38e161dc2313c609105e189a970c74b0ee94b7e36d84ef0cc54b7624d81cb07d54b6e29980c50af125be30b8f60927f1b441ff893e855f0abc4b751d583f247524bfc9b112fd23e647c850c92471b444914cdb8a5614a4398874d0ee124164fd890519b51b9636886e4a5b307e466d52d787d222aa96ac53b0d8a175c2b952d38dc222aa968c6d70366086291ec24924794a962b884b6a533219c432871a92f31a64355888292d327bc4bc490392d2240a1f4cce107d24a5e2238cde93f327ec36a89f9111124e64f68938a3e723dc0ea503790c240da861cf53223e09e613c8662a06f123c48ec6d51239403e43086d5091621244444cf18d6e21840fe849113d327a431a86331315339e10191f2999f1b7c27785e1201d2b8633b8cce921b218436a92a4917f038c015461b8c0e186a1f4c90d117e33841f481f918ba339c4508d0315c2121c67d8335148a06cc5a24ce7914a0fa2570c407168920560c28814921b0fa4450890d1a05291636b9298921b0fa445288bf19c207e436b848704660d1c52286350c66086448689b1140622343d58cfa948b31744528ae1090e1b1c0fc86d715c6339c52289fb120a40dc10d85dd01fa33c2522ca4510d231744ae898f096e11641f983fb19a233640e18883103220cc67a86070d7618740bf929723dd40de36b890513f2086c10c80f501fa190c678888d0f4e477a673ccfb0ef2339c81b85cd0dde45e2838d0c3042241c2967c97913de238a966c4ed0a214b2e4c088dea5431afc95052c987f60cd425b52c784920ea2961c4c50a1948de34c888299ff0ea467f83aa87d333e445f8ce118ba0fa467d833508b2334491b848325854b1649d88c1801a269446052c38d6e07e436b9223243e12dc5a283fb19b2157624e855ca46f33ec22c8cd10d6e07e436b8d03090e) (q (ReplayFast.packedGroup 6 0xe412951758db61b7c8ba4f3d8db61b7c17882fd1e7a3ad48bac0bb00de047a8a5d14b1f0e3d2414a8ee8a297452c7ac82991dc1452e148829f1de50f061e0917522960c2c8be5155a2aa0a6414b9032a2ab441c1518ff287830f048d682f522a90f0617882ff22bd0efe1e08643077d078614a829b2029073e0f081cea98f00cc8de54c580ea01bc2cf54c38e821c8ca2094c1807246f2862d4c1218a0e2c87a54c186f20ddc85b54bf830610144fd54bd8f6a222aa5dc7ad0b6e161aa2fc80f06cd375e021814128bd371e6e38dc10b62375a6ddc5c31b7552e62d685b31b7d36ee2db85c91b75371e2d585bd1b8d52de3de84f50b3952d6364853b0bb252ce26c8572a6d71b349b554b18a461ccc02484e691ff187447f92a0a95f19b42d886e2a95b05d405c802aa9570c04189911ea95319b437452658e3e4992a53c5e7067a2002a52c06f28ad528e31886410dc621b410c54a1a712160aa4fca011406261468785830c621b8aa4ec2b3057202d4176549b85be0134078549984da12548925497830a24faa43ca5d141a2a445438a9b144e521c54c4ff7a92e43fc86e828b1fed525ea4b827f052e4012a4bd027050244a2a4ac9db135951c600a802301d13fbe7f7829505120a847f64fef9fde0a6c1418ffc9fdf51c47f75259a4b203aaa49c739074220f2a48c01301d5523e0da93f8a91b0ebca45c17706d55226a4482c505aa439aa44d06705864172a43c5c3036a4e02a42c14502ba167aa41c00f0036069aa40c6ad28ff087c05c8114a8fb079c04e547b803a007c948530b8cce4c2aa3cc8e9136551de065813e84c71ce41315475809a4902a39c789056551c614790d4a8df09f462e546d809606b2a35c74b10a951a62c386810dc5519e35986e2a8cb1acc2e186e2a8c7044c088802aa8c3013ca2fc0b101d5517605a80eaa8b7014402a8628a8b31c043e3545784f6213c3aa889ca7df4fbc37243c58486091c1e25407a80e26a29c1d383120d515633986c328a6203c8df9454a8a319cc3618d1f28a23faaa2ac8390e6e18a2a29cfeb1a3e05dca28c05303494f6634b86990879401e24b93d9200d513e213827aa89b150c015544b8d5208aa2acc6750ab14b169628350a893084483654478096013c3145445816204629c0d38124f5510e33786e4a8831d8ca1fc95b123550f63538572a877193c32f852ca8734f6c97a543789ee04342cf54358e2220f2a19c84925014f0640f88c8a6531ac49945309a7821322101c203261150c610186aca85f164c2ff542d836a27eaa15c0b52853010c07554278b56509629a8586a84721a421d54218f522232a00c0fb065a04ea993c1b5280107160e481c4a5fb16fc29a92fd264d37ae3d68deaa83f19e42fb852e902b1aec0da8814a83b07e4968541ba8360b2c16182d520c9506ea0d9057058a4382a0dc2bf059e41520e7c173039d5066385883ca82f0144134c73904d15056a098499091e30caa09c4930912125461f4ce38366338c96854118d061b92a07c88d13261b8aa06c1bb036a2cda3a6c74d0e96198aa05c6b10c3950265b2866f1bed501e4bd856493f327e437141d9836a0762a02c4c50c35500e00882b4a80306cc61b53ff85561c6a4a2c9451409482e424920b13fd4ff627785df0a5d4fee2e786e6a7d34fa429343f983060fe29e9c1bb27a527e64fc89a6835f1b342b941a9835e004c0d449ed8b8a032c4f653f9830a27ea9fbd3890b114c0e24c9302a7eb01340745221865a48829f9c0bb00551f9618a87e4920b24144d343f987f207629f8c0b505694fbe9ab89a6a7db17642d053eb80d24b9a9f4c04912a14f9e26086aca7cb1ce441b53e3820a085a9f0c0810279334e24c8cd2a7bf1ac437153dd8f7e16729edc86d23914f664b6888ca7af0cb407d813ca7ab1d24398871aa7a7124c66953d18f1a030415a53cf84024a36246821a9287250c4a0875713fe4a32679c20719e54f36100849110c227a29e5c99f13ce13229e4c353278f21bc21d538581fa4e142c353c58402123496853c384ca003c13b53c192ea246a9dfc7c30f821c6a803c1f9200d4ef60fc8218a77713ec33153b9a0f60e1c82d53b781f6086a9dac70b10714ece29f857a901b203441c53b1816203a29d7c86f11394eb632e852ea75713bc2ce53a9838647ba9d3c6890ac94e9668786e6a74714d44cd53a1809e138a9cfc6a90af14e76027939b8e6e139a9ccc6b10cce16f42629320a72f04340155329a65218729cac0ff0b094dee9bd8882a3b317648ec539390da1b8a9c8d2570f454e3e1af8816a71b212498e484189da21029c5c73b12a14e264c289aca70f16ac97953858d16085a9c1c62304254e068f892b6a6ff13e4902534da69a28029bec9fd0ed218729bdc6a70af54de6377823ea6ef012404f537590a2128444e5373813e4dc600d81a4a6df2614485536d90b224da9b5d2990d593fe640c8ff8a6d301240218576a6cf15cc02784e6a6cb1afc311897b04261a2c2b053638a7a1c6a9b0c53d0ae54d7e4268357102d4d763448886a6b71a34444535989ae14a29abc11d13224a369469006a6ab1c6c9a9c5410f7216720f7c20706a64a9c21d843710e607ba9a8c77d0e3e1d8c3cf934f934a27029a6c9850b0d4d2e103822aa69300840d25347808615d298ac1c726294d164c08588a66b) (ReplayFast.packedGroup 6 0x330411b82bb06da1b6c36c82ed016a3aa4488891b122649540b6895b1262292c7248fc5023e3ad417c82fd1e3a3e847418c410f9e1f7c3f08fbf1f6a14940ab860098831b6c36f833b01f603fc6204e838dba1b7c25a84ab07a23e3a525c0b50db61b7c65f8a4b1c420be460b8e1694971f2c3c486db0dba1f3439f87c90f9e32fc65c811f14963c6478a8e6f8e521d82525c41d06da0be417b8ea108563a64525826f00120d2a525c6dd0dbe505208fc6db0dbe019408f45fb800a330415d836d149639bc74185fb1d193aa6120825704a6095492f803d0e463b4a746c0b506da0bec18082ff1d1a3aa470b8eb100861f54394877d06760954090891b118a494c3cf4ea98db61b7c08d9175028238822fdc36d1cde0aec36d86df05f60c0417f8e8d0bf6046c09081471ec60cea2fdc03304a6246c46286db0db23ac43ea87290efa0cec3cf812118e215242fd85ff09fa1fe47548eac9d1b1b7436f94d71d1a3a8425a84ab07a23a72638c6db0dbe048409a8c709ec71f6c3ea8fb29d0700147418a4a9d531c8c3ec874128820952748c7d90e821d8a741c6db0dbe0bd417d83011dfe3a4403780b1023d39be12082bb126648b47b14a4b800a0c7c11b82e305f60c0472b91751c990016660823705760db432b86590dba1b6432d86df0c924a040028fab1222246c92a88c51d060b7473d8e690e523aa472b8cbf1cfe1df425583d907a20e9c1d488af1cf61a6c34887cf0ffe1e7c73985790aa6292c7374ea985ba1b7436f8ea91c9a01841898e7f197239dc97b9415876212aa754c2dd0db61b7436f80bb0236047c19e805909561f241d88e7f0e8a09ba741c00525021b6c36f8c6f1cd63cb47548fa1061a3a0c7504c6f8dba1b7c63784aa800b08dc17292811cbe330415d836d1eba1ca412a891911a224440b680051e994f7e034802a800b0db436e86d90dbe12ac25483b1083a10ac7a2834b000a002411d82390242054c0e880851c4d4db636e86df09514a0634f869d08e63f2421d83530dba4a049b684990906353a9b6d2810dba1b7c61c848518694a0636e86df092a124c23e8c449f931b747e4928126da120c6b8536d89324a067e486dd0dbe30fc2428c3a9f93123c36e848d0dbe11dc6224fab84820aec7b1c25704a60954019803d0e461cb4769c7291da63eea794cc791832121c6444ed39c8a3b4c7e48fab0c4a52c2754c6db0dba1fd43e44e83828a046a731c4130471396e36d86dd0fda1f22637cc6f0951330611b8cc11ca63b7c36c86df047605640a18ee105e63a22728c6dd0dbe5052660c2371ca60b747708cc122ea3a2465f83011df532fe36d86dd197d330616e86db0dbe330460b8e8899833b6c17c8ee0997f1e24a664cb98db61b743c487490f9932a63f987c8984302ec3e54237846e0b7c34e86d90cb61b7c3488649195e220c1d083a519523082657c6dd0db222aa4e5c6dd0dbe12aa11bc9cb046e32a636d86d90dbe08e411d81f1013605840af8e671ce6397c25a8c93191e16c46454237939608dc1744c7b8cb619240fa94ce96871b7436c8877115508de4e58e5b0d3e1a7436e86d90cb61b7c3248e7b168610fc731842518ea321c43e8e83115a0e841d2833d03ea08da63ac69d0db2196c36f86910c92220c1d08c23874a30860fa8238968739ec709869d0cb61a44324839907360e4c72888831d0607d45a18e6693971a7c34e86d905c23ca44e58c21184631d421f8f45084a3202611c6df0db2308c36d8ca902a62b6407e8e9501625342610c2e113963d7479486db0d3a1b7c3488c2118f60e6c63a88831ec6054c43e8c2915be03f46574c7b8db61a7c34e843f1e8a1094a6d8c7d159e056c0728f550b5631ea63ace271eba1a7432d86910c920e641cd83931d82220c7b18f4903ea2d0e43e8b4298430b844e586db0dbe3a5460bc14302352d0e0e98b429397537c4e58c21182d31be34f869d25013086a698c6f18422b72638c11b1d5131be0728adc9843056c0a18ea90b56329260bc6d91979272ea6f8f290db2305c6108c6f197a0804248821b023a269c36d89cb18ea32b2637c6dd199531b633393de98431b6c34f869d0dba1b643488649184233046588c890b7210fc21e835307320e6c2398c771fd606ec6378cb898431a7c34e86d90d223084640843f06a60e6c638888303764db465f4c2185e21b6c34f869d1842190c424821d023a269c63a8c7d18da4a061a9843e98eb18cc2dc86e89843321436d869f0d3a1a44324843f06a60e641cd88831fd630846578c75196e16e40dd8c6f8cce4f7c436821c9843216494086350cce24dc6374c179e521a7c34e86dd0db21b7c34886491856308ca6e8c19087e10f41a98399073611cc60b88831fd63082a6ec6df0dba30ac43086d918461b6c60f85b916de1adc37389a705e20bd4a6e54df85e63ca2a6ec9911115536e36d86df183203f463e4c21984230a44248667250153363aa87cc9e832e04799cc9908aa31e2794c6db0db21b7ca6694cf04763d040ad80e51e523ccc25a94d99926323c2d58c8ca9af1b6436f81430475535636c86df0475534e36d8cac9e833ce434f869d0dba1b7c34883930742104c21f8f411106129c43e8f2d09623262a68c065022d533e36c86df04715336a658f2305c2396aa65c2db05be397aa64c87d172146b63aa9226a2fb))) (q (ReplayFast.packedGroup 6 0x200c256834d105653347bb416984ee1c343a7802b02d20d2c7b3829f1ee10af632c865b1f6a0fac7e483571efa0a7c14e8f9b1c660af47b149b1936231f632c865b07de0fb4638ccaf18dd26c60ef869d0dba1b6434883a118e1077e002808f063e3ca44d8841303be3f1418f86d90dbe08f40a982ec93630014047831f03be3aa436e86df136209f478e84ab05fe3c3a4d8c005011e077c18f8ea91cdd077e0ef827504e61d3c03489b11de60a8470e49b1852a0a4c76941df863e3ca41e88fb51f923bb414a82932995023e5a182bb06da196432d89b11ae231f46378caf07da32fc0478f491f1e0b6c16e8ee91f16399c394877d0072096c48d88c50f3a1f3c731408f98fa31bc6b8865b0cb226c465783ed197e093436f86dd09520aac154841d16860aec1b681df04ba097c16d8f451ebe3d747158277187e12b41d2808e9c570ec4386874f04e200ac7ac8169136e31fe1a589391399077e0ef8c7d18de35c432d8659136232bc1f68cbf049a1b7c36e84a905560aa420e83b11686001415d836d074e0ea47728efb1dee31fc715870d0e9e09c47d98ef3008a26dc01589c902d205b41a54e2b84ee30fc03487311f6531fe36e86d9105622aa0efcd710cb619644d88c7d18de32bc1f6824d0dbe1b7425482ab055210741d8800505760db41288299052e3ca41d383a905ba077c7d98e451c56384c3a787310e5200e461f825b100631fa0efc069008a09dc386874f00563eec73b8f7102d21ca401c834b03be096aa65cf9b1d6238ca6b8c6dd0dbe12ac63ecc7d13622d0c002869f0d3a1a447948f491e9a35c4a6584af1f9210ec1cd839911063b041088be6936331f45a1800505760db434e86dd0db21a4445788ab0f9e220c7ae83a107463aa47708ec11ebe1ca44d8877d123623143ce54cd8db61b746dccdb90f6a367aa20c75504e950561d08ee0a50311c4068925f91b6255a929c06f04e512b634e86590dba1b7c9af881706b612b2791ce3305423e6a6b8cf4d0d3e1a74791843d0842047c36e86df187612646b8522d9f8a3c0c71382811dc13f167e2827d050e38727e2ce2105263b6a6d0c77d0f3d30e636f8c39090a123c24c849518763ed461a4c398dba1b7c6d08c45023e11f47da8c389b431b6c36e8483020a36827dfcf4d1efa0a1414e829f1da63c3a7dac69f0d3a315a7d9cfb305460a5c7794fb39c820a6470e4fab900205840fa4f638e9e30fa794d14b1f563d8c7a4827f052e3ca27d5d14b1dc23ba4142829d1db63ac470e4f6384fa0a441498f0b1d6238ba794d14b1e063ac47134f1980d209da769c27504e61d3c0348e409d6b01a41394eb180d23ab63a782769d530b9465c8cbf1d333a647548edb052a3c52754c28904fa3bca74ccee11eb20a0c7814e6f9db60bec77d4e49824a0cea71bc7b51955362e091805b0109229e1088b90800b229c00280c518fa0bb2660c4b1095e3d22657c6dd0dbe10ac2544c7d98fa5352654c66d1b15320619e88ae98ff24440b6834c98fb0cf47314c71910622aa047c6d90cb61b7c32482390476023c0fa4b938d3e1a7432c86dd0cb61b7c21d83ed0955229e34e8691114e2e4a61fc277003e1c6a60dc69d0d222e4e4418cae914f2e4c453841d000a0aec1b6869f0d3a196436e865b0dbe0e841cd83a5087e10ec16d84ab07620fb48ba8cbf18321b6436f8c1b1e8a3b0474a816f069608ec01b8211015624ec09088db01a1306e25a83011d3930667af84b51f1d2e4e45386db0d3e1a7432c86dd0cb61b7c60d8c9b191e2e4c1d0839b087e10ec25581050f6a0fb48ba8cbf1d692e4e36c8c9317021adc36f8c1b03f21b7464d88a70d3e1a743488b9318320e4c21d847311063264615c85913d1306636c8c930d2219247f58c910cce1adc36f8c1b0dba326c1d5835327de31aa5c9ca330db6323c36e8c9b0dbe306c453825f04921a7c34e86590cb60e7c1cc843f0876205c15584ab0e360fb408287b522ea1d5475a493184e20fb2453c8a718f21b6464986dd19361b7c60d8cf11701229e32c865b0dbe229c498936d088e2dbc5c9839f07320faa5c9c6d90dba19245c58b93279a1ad435986b117222e145c488332005292e35893cc9263229c22386dd0dbe2dbc5c98e3716f9229e4538b7f0dba322436d8c7d0dbe306436c8c810d6e487c0fc89e9167221646438ae118fe47244d3811d020a086a453c6dd0dbe3ca436e86df114e306c2488c9a914f1b7436f847908f630aa2fdc069046f1d5413b411f8dba1b7c242848308ee30fa002c237000a0c7c17680050bf6047c36d86dd0dbe229c090812918e2046c6548eb4914f0aec002811f06da33040198253122624c411b8a4b0db61b7445387c90f9e0cec7378e489d1b01741374e498f121b6c36e87cd0e7e1f243e78cb9016a1f2c65f836d057600cc129891b12b63922741c50b0ec5392632c86dd0db2196c36f8e49095610ac1f68413184e32f45a0921f171d39be36e86df090a120c6154e499f3a39bc7cd48a7857600142fd811f06da33040198253122624c411b8a4b1236231448b86f5063e3f143948e4906761f3c3f08fb51f8a0db436d86dd0db2229c43b846d083a52743bd87a30a92056c2ff4e638dba1b644574e498dba1b6436f84b1096a3e847c78c419cc612aa525c31f05c9047e002831f046e0b942fd8005063e) (q (ReplayFast.packedGroup 6 0x18a25cbc62509cd264e4918993201d2e1e0fc8c2a96e31b9c436821a9397243c50293428c930e9c4078836872b0e541658648872b0e54770464985ae3d721cac2d11ded0d1e77682cb1e990af63a787352785047e6db87b51b39023e5cb8e571ca50016a6a8005011e054c0ad8347057a19240a18b71023e30642c089cb1a8e26c41ca49cb8db6317422e8b86823f0af41a389cb023e023c0028c711cb610ac1ca8c1b18ba0e6c67b8ee9096a3b8270bc24f049a10fa67bc2c305ae3ce2660c78f0e350af61a382bc997f1fec65f8edb1de60a3c70e4cbf997e38841418e40997f0a0414d8f1498f705549f54c6f80d2027215ec2bd023e1a441cb8c1a8d231a7c34e86dd0dbe3b9421d42bd811e001436e86d9057a010c026922d18ba1a444554c41a87e1d825a1c4b70ae2223254ec9f5096d0af615e86dd0db222ac5a1869198f60b441658ef6857b001462e811f083a023c1b6869f0d3a1a6c36e86d90d2222bc455887707d22d0c74c87f908de220c4ac83971066231421f8a9d016a3f14a5882bc96870e845a14a9d8f9e3a647708e5b1ebe3d743be8a9c823f1b7436f84a9023d2d0e34e8691110519267aa84b51f050e568a5804d04ca1ce460d411f823e31021a3c395011d047e637808f000a047c65f94cf03e207a47198ec90c923bb4149829b1e9a3e6c0ac87fb068d1926002869d0d22192461683a11a3e3e4c7d1861711062d0c67b4cbf9f3a0b1c16b8f2d1dda02d415b804d18fb1c041324c7b8d3a1a447ae888305ae5052637c00518ba11742228b7e9883023c36c86df13962e4e0ac823a9397330475449b18e6a129e0268264872b0564a6a42bd8ae603c2047c4a7011e0e545b889cb072a0af404789b119820b3c7a649b18d3e1a7436e86df1cce26c46378c7a93970e5404789ca872b0af404784a729aa05347268e9d095e0b547508b931d110af615e808f094e0e545b889b118f63aa434f869d0dba1b7c6208c6f87324db421f917518fa12aa620c9b1000a31ba5b8ce9d096a3a521cad4d5057a023c2538005029a057c7508e9d1c2e2e4c744829718b90af604784a7198253540a684af1d39023e2538c41197e023c7508e891c9a0af416a80050dba1b6436f92d716e1023e0028c41197e023c20983951f6a047a1cac6570cb21b6432d86df0c9239a47768e731df608f2047ccbf18821a7c34e808f087a10ec8ba8395000a1b7ca6a814d1dfe12c472f8ec11c5e08445b84eff8cae196432d86491cd23bb47878f4d1c5e51ba047ccbf1882001432b86590cb619240478e691dda39cca6a8efb85aa38cc0a68f4d0526317265fcc41000a1a7c34e8393073e10ec15e8cbe9dcb0f442554e7f829a046a73dc74f04e939de40383509ce71b6436f81f1029208f2253c6dd0db2129c4554e6b895610ea733ce2f1cbe0b2c7294e2f85aa0b3c77044a7894e3104002869f0d3a1b6436f86910472104c0f48cbf08760e5c4414cbf8cae196432d8649011e39a47648211174a0b647ce4c418dba1b6436f8c4097271a7c34e94d502be31ec1cc936d087e48a45c94c398e621dd2611c20125a122b639a8d70894f22b461c80f51396129c65f49cb9cce12d472f44a79cc6535400289cb1c5e398ca6a86590dba1b6432d86df0c92306c1cd83a507da129c11c8c711f55272e73194d5000a1b6432d86df0c92272c1ec8e2f1cd620040b08c23183539ae36e86df18e212a2717c7f90e6a059c6b8c04704c932fe5cb80051e523172638c69d0d3e10fc65f8b9298df351c62e48ad9872001434f869d115a53540af8c7126da10fc5c992291cc61fec6378c5d172f0b545cb4c7586a612aa637cfb31c5e3ba2456c6db0cae1b7436c86491cce31bc4568d710fea1fec7398e7f1cee1604a6a815f1c2614bc151850b193931be637800518ea394c62e8e5785ae39ea63ad4d502be31d2637ce6729aa057c70982970516394c72b922918dd30e661c8e6b095e399a61ccc39198230e4754cf4d096a3df2728ce51123139be2ab8b9c987330e4a6a4e5191a20212722cea922f938be717829b1f0d30e6722816502be04841b68e5104a200e47378c391f2e3df47198f9b1f66016c285917d1da7021c754c8d1123139be36e86d90ff622ba728ce4502be00147318c1b0ff631747288fb31dd1394636c865b0dbe19246114e4582be1b6432d86df0c920b5460d8c23172f0b6477b4b7196e211fc5cb4e2b87d22e92713c617180535c636e86d90ffe22b26a7c03724cd351e6a38d4f1dc20a5c7134d4f853a0a4470e4d479e923ba41498e2e997314940504b439f4621f47ce49b182925352401c74f04f5023e36e86df011d12b62568f491dc209fc78144ad895a3b6c1488f0a895b0a1413e8ee883bf201c0b7834e82d31d3c034827a811f504c728811f1a9d001600286dd0dbe023c0b481df04ea09cc401874f00d212ac79141df83be12b41c98169011e001436e86df09561a7c34e843b13623c3c14482fb05de3e6c7d08cb91e5926c636e86df05ee504c7288f07083e351a256c169011e0c7c00284ad1f7e0bfc17b82f110063c2c78e8eff053e32e478a480385fe510479e44ad939605a60478005064605a415ec413299d05a64d883b103be097c12e8249011e2d0c00282bb06da1b7436f82bd095231bc657841d05520aac65f846d12a624e40b48271187e) (ReplayFast.packedGroup 6 0x5556414938eaaa7093c1268436a54720cc951555183f25422aa7c483199954160d99504aa9b0cf4176554b8db614eca5a94b723ee1ab4a1b89a2aa93126410d55478e661dc2aa2c04b034d545624e9514aa8715641d18e3caa831b8445852258bb64892a9fc5f90a5d54f69488662aa771eb418d553989b615d2a9bc82d26bd54d62998578aa6701940154b4d836606ec5a65531819613144f7552f806609627aec2091eb954b62b693a0aa5711fc0dd8a44aa530c8c64349a19342278a63ec04d016a0b7c63e82b4aa4f484c09e549fa93e086aa92c8851155548e2f98576aa431574455551f865204f243dc87b117954764168816aa3714ec2ed8578aa3301bc08a5517a88e03aa02bc4d723d6511ca2d8056aa2b0d4c7838437049a268aa89c6510d59471682189a32389440e3459102aa23268c356550f89b239caa59c6850dc9203641d86a70d2e52cc406550d8d6a1b92a50c68909da16c4a5054f7a9ee22c2a85c45917a95426241832b1489154631485511fd5541e241821aaa0b07e42418218a61b16ac98655038f7e53d2a80c8e9132d53fe0e09266a9fb539c35654fb9f023d1c0968e9aa5db214c9764cbb866632ea076c2df01d953e68f581f4a9ef22ac3f994f590a212749d754f3a4ea198aa78c4ef0bc23a72a77c83110561c6a959d2b3063553b62a09290a9d713bc2ee867927d2149c39b8882a9d316fc96154e790de3efc21e94e58f1a151a8f3c5af23cd538e194813aa9c347dc35643638ce60d8aa6fc63f25e5537633c84ef0bba14a2a6dc25f05c9535e2939275897e49d2a69c5c1027d534646f813ca99f03ec19694cd91be04eaa65c673288e4b5a9f4c5dd09de19e49f48f8e9f433e8466254b992c212daa4fd2130275526e3778fd2a91b1794a1b400d801a23bc0c7547d91a2021a63ac43f18ea10f2a37c82f1fd5513627c875aa86b20bc44154178bc2477a7cbc5ad020a3e5aa0ac7bf21bd504e67483f0a80f020c0ed5405809a43e29dac6ff27694fae1c59104a7931c3438b88551ec54f0e382870d0edd3a2638684bf0e26130474453a78b4a1fcc2cf539781624e2e032811495632cfc0408ab0a6872644446534180aa4e2a990c6450d1d4c7e1cf931b80a2099a985d48d07514bfe380870310e94bf60bb836884e709cc13a8073084d4b5e33983632626306295fc0c10571499e279885a8acf093c1ae88f08ac7158c3408566a45b10ac17252238a364bfa3edd16b233a1f6c8c951f58c9a193c1f548398e021c4441c51ed80ca02728cfc7010e2220da8bfc73905c2129a8bed19722020a6c8144cd799ae11aa8bac3d906d5254639b804f12a1452e3d38c2aa27b14d42d587b5293e223288ac5ab28cd03b605a80ec821304249cb5111855210f2881c6410b1543e639c8266a1bf179c2d050478db613bc42d4fe19076432a31bc6370b0921fe42687191fc11e5e3cb887ea04309741764c7189de31c27f7c5bd098a47b43714fe189de4b7c63890429f8b1ce441c4fbf8dba21bc7f0843c9f6b180c2ce4fb38e0250d2583c5bd160d3eae39c88829f471a3410d4fa1866a0ce456f4f9d8f5a3e5c98f87e69f2f1eb4a124f93801e004408a4f8f8cf2177448a4f8ba6de16127c3c17f10320eba7c1c4b7257e0f0a7bec20108f229127bbc683274d3dc642984f5240925fe4bf89de9ecf43cc16191488fb33d6c7dc87d91f853d8e25f860b0cc53d7e36e86090d96218c05940db81b603840154f5d86b23d527acc7010e121dd27aac1bd02f93d26127824b07d939a627980769c5f026c7178e689d3b14bc294873312a1286e74e8e9b0cc5286630386b91179023650c8a1b0055022e045800101193d16446928b28493cf62f09340978f2144425836688f711ec23a8bc69e731ae4a024c3f849630fa65fccbf24593cb635b93ee87f306d41fc45998d2a166249bc1bb126d371e6dd8dc69e4716dca5c4f1d8e62492a78ac04528f9078614c81e09e1f21249114f0b8d624c2a783c49d27912e5e39b8b969e0721644bb41cf80ce073a77fc0b529353bee023924099e702ec15849c7893633ca12bc6dd138d090612082569de7199c3589320983319cc60c4ee9874a505a313c6750c4d3b961ad903e9dc3216424389e89db7168c2d084f72899216e30490208c77047436b885b11fa080431d899a9d931ab42ccc0bd0b313b06035851909f5192632483ae9c9b17142b38e4d18d93aa610386df10d21b343564ea180fe4cea74cce9907060e348804e99a33e0dfc88a4e2f8e1a1c143ba8e2f0ee139ce33986c31a3d17de25e84bf0e1a1c1433c85f70ee2149a677ce7319de0a3c14d90de9d2b17b47204e898f8a1692739d047227a0a048884e2f8bf239024dacfef1c5e26d486e8293200939a625e84bf0cfa14b2248c4911ccf222472fc643043106be2f981ae9cb7094416b9488885f10bc3564e57a93a0b92710c6dd0c1612fc540c8511c4129f62ec81ae94f729ec2d585bd14f929ee54085b114f506be25e84c1035d394e35985ab0a6a501c6364e4d92fa26b2720c4bd097e026c33e85289c67179c26084bf27b938be7f7901b21e20a048904e218386198a70ec1cb07dd351e6a3836f06ee440a6a3d0f906fe45fa638c1090a86167a47cc4ed0d7e19c426281850c3623e44c7898125f930ae2e3931a9837177c8fa4c198d86))))) (q (q (q (ReplayFast.packedGroup 6 0x3302558cab115ae020c03e8b0295632ac45ae56618e66139ab2fc5530a0a1322205c3d5081559763bf82a6acb721f45db5659a45e096ab2bcd8d0b6a366a87dc01900220282864d0fb07160e341bb90c8a1f7595c1bc838f21f5595e85a837b2175522600c801101394156a4482d9058e4152b2ac7d51b41594e3e98da0aca305bc0c8434f900e0d3a12cc72304b1593e13f82589baf51846eb8528ac9b1bbc8d4564b8396580c355822a83b30ff40ec56498cfa49d401580930a513e763c9832b1f3956a60329444a99b03f4ad394cc9f170414241821b29463e2a99ec09b0cfa1b2426785590bda5574294819924ea037499e49eb890e3e8c1949284904b05bc30b8807032227ac41244cd832256a4266418f82de063ab23c39d237d591600d80210231113e2278bd2ac8705d410656418f52587a995c1f926561b9ab1fc0bb05d158f60fc9438ac77487413387350a592dc60fc8b70ab2707e424c9592ac7317140669637ac1a58d6a3c813aac6721bc94f853b0ca615e42c993aeac630ba4920562f808e58b639a8266ac57183c30481aca6370e9498d562980b600bc0918086ac4f1c7c3a1850b0fba1d8ab12c1f10139588e05d82b8a0bb4aa41b15057a0ba415aa7ec49f040e21bc36e94fc8a2318d43208510ac4302042e0816aa94b081c437903b266a10f2a2bd457294a072411552af8cee4aba02bc67500ad064e1088192a303588487d837f230158861b783772209587e4c0899126b9537e4c889810f6a537c443561d8b3a168427b8114ac37006413b40d1806e08440685619874243e2b0bc0ab01a5585687590ff0512435ab09c2111739417616582d705aa41ca82bd05d05a20b6482b505da1e60b3c82e5611884e4eeab07c849078d583635985c50dcd582e4eb89df1302343c37386e90d0218c42c153a38da61acc9d156098a6a16bc07f858725964ae2b03c48526013a862e68ea0ab2f172cacb4ccd88fa3332b02c5eb09a615cab01c85111394d762c485870c7e4d725a1c7b5090a0ca45a1528b843a086c32086430d161a342c5928b111d580621587caa16f432c1c690b6abff061467155fd82fe4f969f283aaabf71adc37255f9839a0faa23cc20108f2086a31ec4871322047431e558f843a086c31a958eab4f260408e9384a7c30ccc9f05469921651a44c286310b114be697c8c228b331aa42cc540b8cce502a7aac2091ea94e3e33395a6a57f21349c74f398cd23ce278ec7ed1e3949ae3c692bea4c30f64215926124d60ae247fc6bb11fd3b8635a8ee0948709145214439806a10e247cc5ad11f157de29e878e907f0e6c407883e9f4712647d144918402264408e8861092157b624387a91cbd575629d88691c2e1764aea91d911061cdcaca55db8376576a7d1c11d1f4657b2a8cc0bb2a3157d624c92771f4703ec7d14783890e1e0a31ec21b043a1a3431e55f38b9652a2af8c5eb0af157be27885269cbf04744c8888b111a1a3472f49f5890e25744b289f51322343ca08863cabdb264408e84990c7a334a9e9c9a70dcd327e9e9886d0dcd2b5e56b807f193d57ae26084bd0af5159e1af8566a09f413c09790a4abd3183c3068366abcf0fec25b49a193422082af2c1051a61571e08295c6a66752f450181052665578e42c888aabc34e242c255df87fe2772aeecd0f0eae510c34292d0abb721244c553a5a74a280a03dc07b030e075a4cfc7272609207627585a49037206c40e899eabb32164aebc4992979575643987b92a25574e0d9821caba319bca8655138db614ec2ec95132621573e40d881d2609573613583eeab9703ec194831aa9bf16aca6f55c98ea22152a71c0fb29c531c62f08c70ab871db4ae140ed809a03b2a1dc67d287607d2ae3c48304395716192813cab871dac38d55c18a7e030aadfc88310561c6c4188882a7cf182c9f355bd8f7e4fb2ad0d5a114054f969f283a6ab774d0c4d355b995e256de2dc8d88ab6b1d4c3e355b38b9616c457a55b18bd615ca7aac35d1ea956be04991eeab5b176cad5c53b0b4156a64778970ab4f1ac430c55a58a7617642bc55a380f207d2ad0cd0f0dd1567e2f58800a7db14ec9f654e18c121b6c29d85d9296e538294fc6db253d567626d8628a70b03f49c2559b8a7617542bc5385a70a19042c4528d84024a32accc53b0baa4eaaacbc07f0279565636d94b724dd564e10d831b1256242aa70d4b529c156462ec853b296e1b6c277935324de13448ec526f8e3647dc937558f8d0a1b8aa34c90b023a26144d39468a7bb14ec2ec93dca51b03ec946558d8a76095aac5c5e727b9562627a89bca5131b349444905920a1b8aac3d03d22160a0489b558588a235aaac1c4f50cc556063a68770aaff014c294513d8d6644f281fd03f173555f62288ce0aaf7061430e5579891a34faabbc015004e0692078c0b301e155d62a78a188c8b1a1c32255739fd618bc33a8506aae317242e18d86aadf01440d64b9780a62e5aab6c9651a1e52a2ab5c5c90dd155a636691daa51f05b494749cf8dea273aab3c6e1115d559631493131fd54e1e27694a9134e26049c355638d9a0394a8d4f5d832e3d72ab0c1bb08fe0872aafc5e10a51557633e819f00ad556e0e18851093a55649d786dd10d2182436586771c42198c4d1875309f616543565559849e092c1f85495a92a1fa2aabc83306c5) (q (ReplayFast.packedGroup 6 0x9400f95c52e862a1c0758a7f013e032c2d7807f2935045e11f80fdae7a299c5448665022e28bc54c8a270d6e282c2dc80fd2656282c51382170f4e06ec52e9181a9ea1ed455542178d6e07e42dc80fd28d2569c10b4117941619945178a8901fa007c01281170e261c3453c8a27065207e49db890b130a239495c8a872b8a2a6c3e385bb0f5a42ccb6685e914fd1996332822f15311996b9e8a67037e081c012801f0cca2aac24f91808ccb2a2450585b92e7a299c53c81bf0dbe130430588852e8a29749e484810cca19f433b86e9286629fc54889a9155225ec7548a2723ce2a1aba2d73d14ce009400f8119254d5a2603f8fd280531b2c25e801700525a243145743897a005c25f801f0cf217d4b9a44758cfa2a02100c47504015a26b9f8d1ea70f16dc63689ab12d226a44bd86b10cda13b429a84c52d124e1a286c75f0a1946de37791b6ae8312f400b8029183239ccb9fc8330349479e26291e6ab8b12f426095c4ae7b29e42238a26ae7717cc0728576ae73182c25f867715015cde33b86cb0c515cd604e8528ae6717acb4d564b8942592aae2c6c50bde15ca84ec0ff2b89426684e9099060e42ca8c0c11904553fbe3338feea0ab19b42d889049cb7396c82a438da3020e341c19180ae634e948075393a7264ef2100c20128715cbe4348e40ae5b21f42af53e78cee18a2720c6df040e4f9a5c3c499170d29ee2d38e4114f55cae351869d0cc548be3be87290f3a48bca635635ac6a1b8a6bfc4771afd5ca63658d1eae4f214445753eb870e4faa4bfcc2b12fe159241fc739107d25f64be8560898f131c98257258d9a4a7a9fbd4af09da4fdab91c3fd19995c864b08cccae3706d4b8d571f87fa2d12b8ec5c725955c6e03f867107fa5c66a5c81daae2f14bc29584d324e95c5607a91ceae2709fc8b456c390565b0ab88c96d2d655c3e7158d00ae1b20cc8ed570ba57a5b044d0c72b13415c2666f844717495c1e3548572ae0b106c8d683eeae07212489e4973abea25ca9aed4a526954d5e0dd89432c1d4a16240935707fa4a123d4c5bb090e1ea49ae80fd25155c063e788a8adff121caff52438ce2490a8a7c4832bfd09a6a2d8268a15b44a48568305229d5846112811aa4a34944b0856fd87fa2052a80c18500fe3ce4a809476a59707e407d92caa863183ca1845d38ba61102b7dc0b12c395be636691d8ac8f203cb2355df836a577a9b9c04526e5241635b81f912094b2e19680cb293d162603f84ed01fe16d409e92cb0b115bde894829522355bd6334861c842f085c4d386350dc55bce2f68578ade30f44a2055ff83f219acaff54e18d925382b77c7a72ddb177c9d556eb8e161dd2b74c1f919c547c68f881d8adcf0ca4b72c7b52c11089e11380b92447587408d48258ada488a3ccc59f0f99133630b872702de20943cc84ccadc719dc68f526d807e49b273bc16f1ced5b862aa813115fd0336b7080c9019a2fdab70cb0f019e2b1a077c2bb01dd2a7e30b803f02de201c1be8a9eadbf0cccaf356dd83f24edab6dc9c711555b660d08362abeb121c72f535d921e2814485898501fa1ea49ae5277ad6625b493b49fd93fa241cafa56d780de0462b6aca0111155b4e11f823b037e4d2ab68c07f0b6a04e2471c1c50cc514462e693d701f6237c471811d12d2144410e56cf9f46237c9eb56cd89da16d42c453238f6a4c8ab65c86111154d6e9ad8c6ca8f31a24b3953e1a8f24f82b64d4790dcd55b6ab684b6ad8f3d6cb62c87d1ec15b0e432935ead5f0c84b57432f8d6e032419796b0ad83061430d55bb890e487aabdd5bb12454af635d957a83ab4af40ea48ff830a19ac47f56bf8346015ab5ec82910d246fc21d56bb803203aab5cc87d0ac55ade35d81850425479e35f80cb23cd5ad636586ac9dc307e477056b381f65522b58d6350dcd538e2618819271d484e9db921329c55abe064813ea76f120c9db513d890a44f2a5cc8f729715ab64738964ad5718d4a8656a98bfe3a729bdc6cd26f55a9e29d91e309de15d40a08528ad4b164c3e456a391423e3c3e4559381f6564aac0c7352b014c6e39c931aad43093c12583e6ad3f081c437849f08791be637c826ead3b5a7486d828f2b0d5a76128829b2b0d59c63d596712a9d5a6e36484cf0ae55a6624c927712da4ef2b4bc3270f5a0c72b4ad41b05c63382b49c1f92a555a46224845f19bd5a3e00e802302315a36127824d08815a2e3068368ad13157c3e8850cad0f2bec1968db0ad0b0ca458d5681ad0230c2b41c0bd02315a06629881f189930ce241847d08ee30ca2c6c58d0d592a0636e8a80ab6b2264331552f9b6a369440f8d20a7d71cb4a9750f58cc61e1cada458d8f0e16342a350b7a16e0e3c9f5438d871a43d2b3fc37b230159f60498099222300ac4d19110acf71ee49d556798b76569a9a6c2251cfd102e2058272910f1ed407f934d110d59de2e186e6aceb06b40fa491d90b22472b39c63f0b1559c672f895ca66f4cdc38d566f80ea09dab36c26d12ba4a4c1df535bac3e269a4fac95d13ea27cc4c8863326b559ae3d58e5eacd3226c7a549279182249ab33c105214d59968f59564acc71b0c8f592d6a8cf037c073802aa74716aca3393a3134d55f6b018851235a0fc29e5c4b927953306223957c96bb226c3e44b038a8a1e3c35580c295af182c30686a10d46) (ReplayFast.packedGroup 6 0x1bbc89a86eb0dc219ecb6b8f93063e11cc07a8b75227e22a43e787f5085a0fcc1e883d3082607c4402961d296e418c01180b1017647dc2bc871d09c610e4a979681096e257408e8cd52cbe2ed28abd15717ed10b63fa81c3067e457c40294b720c6489c21683eca2bf1fd48eb81c32dae58fc7c9865d10a60f749a9859d0a864e2c08a81f5003a06b438d915d84be0ea289fd1db09512dd6112814d04762dd46e5c8a506892dd6112814d269a59ec11a823b0dde44d440c9013063e11cc07a913f16ea457458a8da5019631340fc8461293e17046e5515da2ba457c8d8c46118a5457e35f846119aa241c3b492951ba1457635f8c4319aa241c8ae8d8e96eb304c8af8b1517be2fb45ba85c1265202045c4515f9822457c08e8991263a190c10e8b76a2bf1ae44c7929517dd45763b49294a27f08940a68f93269a59ec11a823b0dde44d49cd86eb227e45741a25013829a089411d86ef0dd608d433d934d11322014809515da3b2455e6cb84611bc544fe112814d1f264d34b3d823504761bbc89a939b0dd60d148ec8bf6a26b19f427496c08c071ffc30148058db61a8440250698ab63e92831c59d044e5a82809c14d1136089c9a688952d42226c0a682250dde167435095b49487101c6324439a2be290c21c913f060e457221cc43922ae0c1c89a4a43a0c60c1c83444398ab6290c8099159026210e28afd1b122be423452191b8adef1bfc38087c4adc3155c7d44dc18b96173c6e056d7803e009408a52958cd24a52b60d3ab122a150c9c54dbf9b7e171c2e18b049b7f2bfc2e78dbead4b1414b7056a18db619442cb86acad1302ec08a567f896e15c4445567b8ff658da83cd07b20f241fab31cd91098a369ab2fcc11103e300283cc55320f14b2e5da90ef1a7234ac57392cb186158fe00d8021022956d6ada854302290e36b3f838cab6b01b403886ed2b6942ee398883ca16f42dc1c0837f070642eaadac6db2b6958de0a68344885f10c4217561f8262021a93fc84d24fd58560bb81a6abdb0c141869138a78f081c9e354d1890e59c2994c3291f4603eca68433186624ca2aeac0b1028e164cb6b49b78e3e1d044db934f0ec527d624389f4a94b127ca524193806e064aadfc0b12c7d541e3669506848301041204d8b805e362a8f3c66723cd2a7e3958a9eab6319acb6055a78ce6598aacec7272cbd4fae0af96249fdf1acc7f74a438592290a73bc29727d50df61be8e76a72f05049cb52bd8cd64af2ab5c5412cf549b6395926ca88721c4a214e899d1203f22ccc6a10b3155560239618a9cb0b844d840c181825392719ce3301f929f653e80fc86430ca41908ce0aa571b34adf48f1ad4223c2a73c69529cd53ae36394ea90ff183443f550794fa5752726c6b31c9901ee335807a9f7f082c7df4a438efe290aa7ec0e52a99532e36695b0a93719b4ab55443909a5552a19c6c329954f863659434a7271adc9c953098b8a58da4ddd3e113754afe19c952b096e1a144b28d0f27f5475e43892bea2d3074c04447a38efe02b44b589e712ea49244e888dd054e1e8c22a80d684831cbc9848240a26f01441cf9240a24317042e6879ea1ff226cb5250f1a1fe0a3c86b50ef9a5634e42e38ae6a1bb1b24ace501ba0364374877828922154376141827d22f1406e89b911f052a436a802d01b21ba475c14f829d2009437680d8fff22360a84894501ba03643741438289204d437680d9015051e45a280dc285051a0a2c80d50d5a1aa50ccb0a8285051a43c286ad0d52dee0a4414c9120a1ab435c86a829f21b950ce13e82832e254f8e5bd826d174d4e8e392879d139e11b2971c70325c52dc635b8b70923b121448e46378b5614d431b93a2a7a703942f9973b100252c40b340c78d76031c0c48212a7930414a83538190b24cce24c9332a56f26d495b532b83665a627c5c5350b563e2a994c0c902754bce35b810509062dc2966cc19074639ca95ccd1f074a18a295bd05718b9479e0c29328a3031b2cb974e958f6a12144464cd583f2086a555c66f2e462764a324a89ac3e4f4a543c5ab0d6618cc31f86e327124bca53fc09b23dd29ee23e8cd4948f05fcad14a0d820a552247cc4991cbd1c163af92cc8ccb12bc9fc41af87fa4fe208bc18503b103f6b9e84c10c16299c08b80fd145e3aa45548a2708c229e207ec1af141a045c07e8a89144e199454c85f78d6e17dc10b4665897a13042f886c50aea29e4072845d148d17de08e89a7288506be08b80fd2e7a299c54482331d2a2a6453f866d0b6229e451386b70dc6269c08e85f7155657b47708a9b035e2aa22fbc7130e2e1c3438291cb14ba157422c91cc822f045c2fb8a99046603f22fbca2701fa045c1168a2f03f22a2407e8a87022e08b451786b314f614d47c58a78842f06cc0fc93e2822f28345438a892e7a299c07e8217153216ac51392b7134e26043058a79047217dc52e81b507fa4e045489703155653f436581168bef4a9c07a94250f4e460210bca2714f2085c54d88a5022d085e5068a870f9e17dc53f88f915225d0408bc461155103f6544973d14ce03f408b82170982182c11a86651d521b14720886f1151199607e81170cca19e437784bd002e12fc00f97348ccb289c5058a870196005c01280eb151203f408b8217153616ec506801f14fe027c2fe9688842f282c5068a27002e))) (q (ReplayFast.packedGroup 6 0x25549138f350e7e0a640a88f310b3a1f5c08d814b04b105460a8920684ab0dfc0008efd04aa3cd43a787fb1e3209dc1a283411c46003c02c8121057600cc14b825312322344043816502b213f479884e30a0a3cba12ac6510d421e9c2d28e8f0e821ecc90383451e621f3c2c082550efa3cda3d9c7410532057c0b282590fae3cc21c2c6510d421e9c1c285a50d46194c4e2901311390e161c2891f1c460a5c60a8cb10f661eb466382590ff63cd260ac91f1c460a5c3d380011dfa1a8c60a8f350ff639ec9ba8c1f0f5a309260ac91f1c460a5c3a082590f9e1f5c1a281651e61247e1c287a706fe000477e83f304a21a8c32980691e323ad43a78f350532316c44e937507b2247c60a4c5b84a232c43d68cc70ffe3cc44e0858118ba3a3c19e944505d531063e88f3684b30dfc711803304b2246c4ad87230ec10e163d38885070a271635086510b3a1ffc746491f874e057c78a4385870a3cd43a087b50f5e1eac12ac2990e460dfc65587ff1e62270479b8c5d04aa0cf448d8ad5118a256c8908762870b000477e874f0ff63c6471182970f5638da1b8cf2b095e0fcc32986551e4a0fac20f83b31a7d0b5602186510c8e028c04e81570a4d09fe27e85090a163cbca968f3080c3016c094808680a71424650404b8c12013cb30882509fa3cc409a808a8013012cb15400186fe0dc40008009044e09fc1288f2105960b9462e400985aa396400481531d1e014c17c8f2080a73a3c1898f3b1ca20aec79b89c518823cd2004c00900a63cbc0208e8f06263cec030800105aa396448c88d11c460e1409581291e623c843fb889b1d190e1613f8385123e0212620c7f106890b56128800118820b540628c5b096a3c84113815f1d1e0bac7284c5b84a20bac6704b758c12183c0228b74988300240298f2f0082246446888db000209fc711805d0eca021c71185051e621d94062804104a2182416a86f102ca089c58a8e8f098a585a378c2e318b9138e35086090d26138a1dcc87d1a01014e48c88d107723964029891b12b6000413f86090de2310471194b10a3a3cd427387430dfe1c0479b87610f9e1f4462d8f3a988300e4000827f0c12183c02e8765070a021475e81d1034d1d96091876480a7000413f804900a6388c75e805d03a60e146c58765825e3a3c1138f208de30ee472c803904fe3cc4378804900a6388c75e805d02620e12378cf311cb2246c4ad891911a21a8430486930de23cd43a1876509fa138e2bc84e28de31824a5896611c4613f402e961e8773246c4ad891911a209fc304804f0de23cc41dc8f352962598471184fd006601740449169123f0744488c9bf1d791bc60278609104a15b479a84e30e8649e21dccf370e861f743b0400986e20022000c00106e31ca479b40018002247c489865307e6195413583ef06e20026b27802d006600f47118c411d79000632983f30caa09ac1f783711e560ee413f8609001205b4488800125ee09bc79a86f12c9e01040198f2f2962388a000c27f0c12000402e964f04b2388c39786f99e6a52c4797437186da0dc4af48f2480133cac1dc865307e6195413583ef04fe1a94351860d0c1e0dfc21e836b1e4a107c1a5834d00121be24e2c26b07e61a94351860d0c1e194c32a89c5044e10f41f78f2b06d612bc1dc8f25083e34fa4e2c37f0e5209fc12a891124aa18343498e8f138a01841898ebd25ee3cec1d883b9076a3cac792948b2c8e476c7eac7f5113622a27e9c0430c16183c0589532938b00f41bf827f04a6244492a86a10ca23a3c0308313138a4bdc79d83b91e56226c3e48e998b3e3a3637788ae8bfb17f45808f309ca327141a14c418c12183c5bac1e7034d271618987f51e75270616b82c31e6d26fe304860f2a8920e676381d31c61201675f81d31c490e161408033070a074c728964e8e3b1b242bc443988720b641639064887341cc1629148885b0b341698ef4844f08940a6901309560ec4113838785760cfa113c2272c6d0dd6283931b1a3d089e11290130956053411a81c3269a08ec254841d085a3dc4304967b0dde44d4375867b1f261f3c3fa88a506ea0e1c974931325ae07a40d08839044e20144058fc503ce10e44df845b08b2304221ccdb50872119c5f244399a2e34546308ae5087217044e24439a0f210e48c7855b2325089e1c396d70db65874113842f0046565439c82eb1a02338422d846117290e1e7c980b12c3a14ec0754375829a089411d88a50fea404c255823503864d34254841d085a3dc4b3d86ef226a1bac0e883631ce64abc0f381e906ea02c4a30853b2c390dd69748f9309ca141c38e87cf22ae2dd41ba89bf070e155c74c438798820e1c4e082971fa931061c1905e938327041c38fd4937f26fc69d49c1a98e245c48d894d12b6103c1c3908d21161d04285876486eb1f3c4e28375211242148438fd320b64ee44e049c5a44e5a74ac382991fe90dd63e784ab06ea46dc8da91b3207a442c1c389c1a45e26fe690846117690dd63e783750e861d04913913886eb1d844df89c1138a4954489894d2982103c8868ff506ea3a3487b83d921b52dd65ba907b232a409487e9191005e0a6c3a08c4123792dd621c907f21023f4482c907d0536142c9178bef08c2363a21cc55722fa467481491972202142ca61442d844a404c25584a9029a4d34b3d82350476) (q (ReplayFast.packedGroup 6 0x220c792843f0c2e21f454f8d7b08a23402025c0011dba00f475e80472c323cfc35186a10c121a4c1708e591e6e220c43e82111806185c7978043a6822794020c51d0af100f602386090c1e0e7c0f681aa8003000402e8ebc8003021c01e80411e6a1c8c02580011e4e07c4021815f014a13f40448efd05061d0c129891b12b649f43b140898096057c0008f2703e2029402086a50ca2195432384090092149c1a285f51d6a08f41e8822a80870004793804b03e2021c747829704a23c84171804302a60be46378efc810f0104025829700023c9c1288065010e07c404482d505c502260008f27009607c412882970112019402086472912029408c8c1b0689021e0008f270096021c79f8065007a1824024939b09fa4fac0208f350e463c8414a8253123605444ad8efd1d223052044c14b02820b8a043c04b010e05240438297057600f40208f350e460e4412d891913ce012c04482e71e5e49b428181611e610b9e02582970d4a1a84305860f0092054477e824b00d2036c98b4089810e057c025408781123cbc2fe80871df905460208f350096012448d895b052e09443048f2105f23a3c17384e709fa14740a887e31e610b9e3838fd305cd021e0438e8f06260be479d84e91e41021e02580490002021c79345fd809601240008f2700d258920a8c72305061d0c3b14089852e0aec01e80411e6a1c8c1c8825b1232279c48b88ef0096185c130926d09fa152430480891629010602e80411d79022605290fb03a2065406594291cb101765ba804a8083017402580011e4e0104798852503e20292020c29704a20104172408783e247b2020c5a7052e0aec025860929623cbc020872f0716096c48d88c51232279c02e8251010e0bac3508693008602c42b980ea810f169c79782bb0d421944349859f1e6e15cc2a984c92ca613f479d87f10bf9018605580d080bb01740a9804a80bb012c14b825102be0b9a025c6a10ca21a4c3238e2300ba018479880871d1e04ac044804b0e663cdc2b98f2f0a52154c2828afe80970174711815105023bf43a7824b00c2012c790891104831fc456b4151811201847988e23010e3a3c095805b0ca21a842cf872d0066094c56a8ad9123216c4a3e408980c23cc471180871d1e04ac02d8033011213f40a88ed304a50546030829700963c8419e891081130a5c0258f21067a1de402e408780963c840a68e2300ba012c79089551dfa0a0401982531236231448c89e700c23cc414b82bb0d461a84306860b0c1219441a287f11e6e3cec2ce878f0e525674b29968f2b863cbc2a4920280c301740258f210ffa0d1402581651e410176711829704a23cd40308f351c4600cc14d82531236256c391805d1e62021c79d874118821d8a02ec05d1c4600cc14d82531236256c391812b1d1e3cdc3ee96270ec63bf439f9226810f3cd402e81211c4600cc14d82531232234439680871d1e016c04481d1047d021e0258f210fee3cd402e81211c460a6c396829704a250bc12082ea80bb388c019804b1e421c8c14d82531232234448d895b052e094402e806184fe0baa02ec05d1e62021c02d81511d1d0176285808700b601747478efd244e46b439f8f3b0fae1d8a025ce2300c23cc4019829304a6246c4ad804b0ece3cd2025ce2300c23cc4019829304a6246446889e7063e1cb414b82510c1219443238f3705ce56747978733009e012c2738e9d03a2039411f40619c460c7c03084fd129a3cd44e28e23063e01844a68f3513823cea030c31f052e09441738e23052600cc129891911a20184747872d028e307479a8241123e1fbca17491f9e6a3cec17d891e84830a5c15d8240983b0a4c0198253123223440308e8f1236256c3918e911e76575477e805d0e86021c1968762929b0a5c128827f05cd1cb6396894d1c4509062a4856d04823cba60ad1ad1e75253679086ef129927163f7877893830bec77e874f0602489c747494d80660a4c129891b12b61a8430486931e621d9c79a894d09fa141479787332cc213840278578929b04d4019829304a624644688061010e3a3c02e891f92aa3bf23b3c2930fc6142c3b3472d9c461cb401987cf1e6e1ca43fd8f350536094c48d895b0fea1ffc79d8f310e823a0a396c91f0689094e14b82bb237a094c396872306da3cfc1b88f34923f1bbc0ac8e59052e388c15d80011e4e1a843288f31046608c40a68e8f0b3e244448f8f35283e142c64e81051839247e3bc841b09fa0db472296289223388c328864705360a0479a8efd0ef21d3caa38528870b1ccc294427f8c1209fa14bc385052e20643d9c6a30d26220a204c60b0c1e092c034802b0d4a1a8463d809d0296030a1c2cf37052e21f44e08d00852f270414b43718c1a182485d42979e7e000479386a50d46338414b8397087e5c2214bc60d0c1220f43988f3518ba0004793829b083607c4711425990fa3cda12ac121024a04a40968e591c463cc40218069197100060008f21059612d412882e519c1000600082551e761a843288259095e3cac11387f511363a6212cc6510d42000412889c119c20baca42825509d23cea000c0011dfa095479d85fb1c460a5c019837f04a21a94351860d0c1e1fd43e4889b1e5610f44e084af04a6245c4a6837119c20dac17583b1081207440e9891084ab000477e86a10ca21e9c1c2821504aa) (ReplayFast.packedGroup 6 0x2e4206bc29f171d012e0e98b228083010c7908e59059e00f40008edd0082003c12e804718ba338471182a1050e12d42588f351dfa3c9c79583d110050106304860f0096069c02040899e4e3c940218f210ca6195477e83ed010f0a141da8c6a80c305248f640418096010c7908e5900023b7412486a50d42182c3078ebd0422010479384b51652074c5c08e23050a3bf4034802b013a052406140419cb23af410886a50d2600f40008edd0d461a84304839307423c9421f8f3f00a23cbc9a089e5008218240008edd1d7a1a9472c8211007a0e4c79286a3087e0e8479f80511e5e4d042a489e5100e05bc123803700863c84167836d1c4604bc06c88d711a624e41a8834f083e0ec479583bd00863c8472c8e23025e3a3c02d80ab1166281c2f6816680a3185c54f8bcf08922f7a025c0431e423964167803d06da000476e86a50d4607440288ebd006e084402583930742104c792843f1e7e05bc0c7880711d623bc0b688d906a2491420f8e8f077a3caa025ce5900863c84167804a80a3010c7908e59059e00f40008edd073e012e79384b505d2338201ec0011dba1824307956f0c1e183435186a5007a10fc1b3843d07920f6477e804b1cb2010c7908f27096a3af41c082111755012e0218f2100023b74124804b1fa60be4747404b80023b7402680431e423c9c25a86090c1e388c02581ab1d7a074c1c08b468097182430786550c8e59d201ec60d0c1e0da479280011dba182401e836f06f60144793403d8c1a183c1b48f2500c2396401e8e2300023b7402686a30c121a4c0258f272c5a3cd4029827f1a16021c2248d292926220a025c03d1c46000476e804d00863c8414e962d0095021e71180011dba3cd413f8d1500a7182432886470a5a14bc2b69340807b000476e962f00a600f479380431e423cd414f8c64807b3cdc0008edd0d4618243499555007a487479f88831d7a3cbc43e86171a69018602180011dba03140308e23008e58c2030c0c50c1a183c1b48f250086000476e805300c2021c1749136810f010c79082cf018a3af410882e91729018603c80011dba19543238f2700ba3af40fa821103a62c9202ec6090c1e55ba028d4931e7d012e79a807900023b743288647243a3cbc296850918c5010e0008edd0d4a1a8c306860f00a2010c1c9836906ce0f2421e404380a2000476e804b1e6e0b8472c80431c461a9435186a10c121a4c792843f00ba0e7c1d08ebd1e7e220c108887d17aa2a7c20f8f2f1e564d044f287650af217b4564405d80023b740258f2500a61a8c352843f1e6e0b8472c86a10d264874797857b0ab6343468b86930d4248742bd8447175d014e0008edd06f20dec75e931b1e7d01460008edd00963cdc1708e590086388c35286a30d421a4c79380511e7e220c1c1887d00a6319c02e83991e4a10fc643841f1e561d9456f81651e6215e42ab8ca680bb014c0008edd00963cdc0288f3f10fa1a4c351888305c239644538ebc80a7000476e804b1e6e014479f887d1e4e0e0c0218e2305c2396401782bb04921a84329865505160a8c77e8f3512aa1d3c39a8e8f04822b5c09180ab0ee639ec13b800f04ce014c79583eb095e0e6494082111d79014e274889b1e7a1f22028cf270086388c0008edd00960b8472c802f05761954323931b1d7a07d41c0821103a62c94591839b05160a8c7928efd1e6a063c4aa88ef1d1e236409180608097010c71180011dba195432380511dd23af48bf82631cb20e841088f2703ea074c0258b2280a3010c79f805d00023b740288e230ca2191c616913704ca3cbc79387351e6a14b4151805280bb000476e86a50d46182475e805d1e4e30b47978617010e3cd44d8923d1cb20e4c792843f04222a7c5e78453173d021e75e80011dba01747938c2d1e5e185c0218e230062182432886470eba14242968ce5010e07440448e59009a490479b836d0726133479240898c1233943508693018a02242bd8dbc8113033c5f640878ca2191c021875d0a5a388c79785090d4218243498ab102b2059472c8f310aea15546de405d80863af432a864707e607d40218e2303a6000476e8609185a3cbc30b8b3f00970a2c1518efd057a3cd2021c0430096000476e804700ba089c7958ebd04923f4c72c8f270d4a1a8c3298655087a084404390f907363c941f583b3083e2eea043c0430096000476e805d044e3cac79384af1d7a09247e98e5904223cdc35186931e7e220c43e8be680bb010c032814b1e29010e0258f2700023b743518693010e4c6c79f80431ae222b437f8f3511063cdc43e805d1991010e0008edd010e4c6c79f804b1e4e011c12486a50d461a8430586090c1e1a4c17080c311063cdc015838310fa01a40218efd1e6e396479380011dba1a8432986550d263cbc2bd855b1a5a0e641f68f25076a3552043ce8f00963c9c0008edd008e092435286a10c16182430786530caa3af404382bb05c239640618f37015600dc108802b00b201a477e8243011243e41cd83ed1e4a0ed40b78b7d142a22e414688d71e6a035ca58855b1e5d022679b86a30c121a4c79f888310fa2e44601828d0c2e1be2043cebd00963c9c0008edd0c1235c44568c2d0dfe1ce479a8f2f1e7e185c65a805d851a3c6477e404b80023b7402386a50d46182434996191e7e00f475e804b1df630b41c98f2f1e6e)))) (q (q (ReplayFast.packedGroup 6 0x3aaa171cb9105f221f475742d585f23ada14bc211049a1e2412880c506da1a8c35086931842107444182971f8e3f043ef8289171a1fcc2bc8fb70aae2e1214bc211052e3dbc7b9828929910a5e1088037059e031435086090d2605bc1be893b02da230c4a7818f032611bc0e8861710fa3ea4112934113ca5bcc11a426f859e052c13f96f1008600041d0839306da3c7c75d8f05042209bc610841d1e2e0df443e928e84df0844167826f083a00dc78f8f051d160df492288db127509be1088037059e0db4351869304de1f2c78f8e8b015204944418f1710fa2e44191928084ff052c1c9804300020db435286a30876308413782cf06f63c3475d8f051d1612c401b8211083e0a5c922426f8f120934306860b0eaa1c6c12f94728297035c0a58f7b0086000416784b119c209343c4860d0c16097c38d875505ee3c220a5c043000209343c4825101ae3e1476286a50d461834305860f0ca61954108814b04be09747c4871b0fbe1d547848289171a0be45cd8e9b01763084015960100ca0fb4716812f156a042c735414b8f120934306860b266a51cc74d842b05f20eac78487390295035e16780d684a3183430587490e6a1c6a06bc27f07e6010c0008789049a183430580d70eaa1c6c12f8739288249c4a3940d784fe010c0008789049a183430580d70e36097c39a82f118b9035e13f8043000209341b6860b0c1e1d2417880d7083a094475d8f1305c612d4108803712ae1bd446d8935248a3a2c05d933504ba3c5c01587df00ca0cec0978e1e84a3035c3a4873f04fe09441788043000209341b6860b0c1e0974154802b00b209bc03282d504223b3c7688e19096a1f7c38f812f067624cc4e1876085ab191c1f9865503ea194c59182f7107210ac1f68b7d076a3b0c0e98e2884df10741de82d50422254c4ab892111b60bdc13782e7076210ac1dc40d78e92010c0008c2107660ef410882f901ae3aaa1dec2f91d090ee65be83b505f23a5a1d9c2f11d763c4c7458f17096a00dc10887df248a2354724437b85ee0be474f42f1850a0a7c78942e79d8e353c74f427f863e0314176827e85c73aec16ac4b5042211aa160ced10ab63b2a13fc3f3008600043c4824d063e0e9c1d7947306a60f7c13f82cf04b109fe306860b27a9096686a8c5c80870314152831f05d2010c1608251896a3382021c2e704fe010c16082a504a20b5412c80c504220dec18f82e884b30a9418f80c505d20b043e7827f04a20b5417380430c12096477382f104220e6c7bd8b9f21fe098c74d934113ca04942f68ab684b31f3c1c982f11dd643fc12c42d59d720e4c762425185aa0944152831f018a0cacb4a42d584a20b9c02182a5063e031417187f305822e8c177821105a90dee3f98ba2869f00e401b8eb885cf010c1738ecd018a1a4c16080ad054a0c7c35082e91da215e43bf85570fc22e7467587ed1d9e1c7c3cf89c924923304b2e42e784220b9a17ac5552dc10b9e16080c5054a0c7c1748ba484ff09fc16082a5063e3b0c10882e71eda031435086931ee60ba42bc8e6e85cf09fc02182f11ed20bcc74b85930fe62d72131cf910c2e3dfa021c04305ea098a15ec6ef1161010e13f804305e20af420e82e6857b0a9435286a3057a10fc1a982f505e6494c75942e78c1a183c17a8f7522ea3e7a13fc4250d4a1a8c1528349087e0af413f42d59d760bd41798ed5235a3a1215ec2c1015a0db41088b7f064a0c8c0688297a4be11aa13fc2f51daa09fc1778eba84ff46b4044426385de3c6a12cc2f31d0d0956476818e84a71bbc455423d85123bc20a5c7550e3502261798e8480870bd476a404183a2018201ec121024a02840328e848003010c79080011dba1a8c349803d008202241d2839f1e7e3c9c25a814b1e6e220c43e823c8297000476e803d01120e9479f80431e421a8c3498f3711060b441dc4089807a010c79080011dba02240a584b51e4e0e8412c8f3e8297022443b80011dba00f40218f210c1a182479b82d110fa338479f825f106d0226020803d00863c840008edd04921a8c3498f3705a2052c79384b519c2097c11e8883073602241298f35053e1f7c64a825500a6388c13f8c8a84ab010c7908f350fbe000476e804d0492182c304860f0ca2191c034802b01b6028406f84fd12a2149c4db87f31e75094e78e874f15ad08f60218f2100023b74124860b0c1e326414f8285053a3cd477e8e2300d23f4c06d8e8f04aa2bf20a5c0431e423cdc1688ebd00023b74020804d007a1a9435186090d260e4c1d08f25087e3cfc4418253047a052c2238a9f03e2054c797809d296201a479a8efd05122e420a5c23d00023b7401e86930d460e844418f3f07263c9475e86091b4e052c0c281f116b508f675e8f3700863c84168803d00023b741c98f250d461a9421f83a11e7e1a4c4418d0104a60904795825f00820924711823d1e6a098c2238c99050e3bf43a796f115ad098e0008edd009a010c7908609153e3cbc9a0882501ca3cc409a8ac884a71c940218f2100023b74304837d1ade35ec643893d066a185c46287a51e5e15249a042418962107c6b7423d9c46010c79080011dba1d74150827f00a6328a0d5c46919c1054666b879a8297010c790804100023b7479b82d110fa3404392803d06da182454f84711e5e25649a088c50a9203943d28ac9066e) (q (ReplayFast.packedGroup 6 0xbc621383f0859b0b341c642e784921cec4f292ed0e350b8e4378d11047a119c13742cd83d24322137cbb5047a21bc227423d84de08f2160c40b07e10a8639987311a3d09be137886310de11346c1429780260282149c48d2e390a46040851084df218c69d42639bee08bc626426190c622c212dc6730aa1090e2008403168109065b7822f171508f64318c1083bf110ca85415188c211245d4414b8c1e5a2a06bc5d70a764d9c97440d387060e0446440ab85ea41a47d840518e5259643cf404b882607d2020c60d0c1220da01ec041007a0a5a020c04b00823172025c42d007b00f4020804b1d9e08445c7404b81ae010401e82cf00962e3c1088ed51da202ac3a0871f00a24d3c1c440ab8c123b547688ecb0e824d044f2854909fa4d42025c31f0fbe1f62021ced11f8e185c7d4403d818a0b5402080d701a600f416082f504222e340218fa90156182432a86471c862e2430b8fc707423e240fa804a8087156c3ea8fac807b010406286930d420b542bd8b85007a08440218e1881a7052c06282d5008200f416082f504220544055c6091712156c2628fb10a4a2e0a01ec8ad0576011c06286930d420b542bd804101ae2e141088ed51da23b2c3938051007627344e8922b11b6132427e803d15a6034c0a480ab1d09052e06286930d420b542bd80410296386471a8e430422156c5c2414b818a0b5402182f5029605463fc8fa48297031416a82f50ab61fe47d84043859e031434986a105aa15ec02080d7170a084476a8ed100863b2c3938050808700bc09789d111b60bec0698ebb01561d3c9138e8480830b3c020828704fa0c7c06286a10c121a4c0218eb9047a386c77a94b10af63bbc2ad82ed2c25010e020828501ae010c17d8f8c80870b3c0208289050e090c06b83930742010c7678fbd1ede3f041088745100e0902021c6930d46220c06286a105aa15ec0a58e191c86392c10880428297031434986a105aa15ec35188830c12052c7688fc71f52084430b8bf305ea3ec429292088297090c0a58ed51d963b0c76b87450efa12e43938051100e495a0a5c21100860bec7e54043848621f43928a2917f2156c7d68f6b0e8a1f543be880724c50106167814b0086031435086090d2601049a089e505aa15e4789851d0542387a020c0431e2e052c75d803701ae3c6c062836d0d421a4c788857b0e4e156c02889cd13a248ac47688db04c23c7c108839b248a03645ce8f051d1604bc12e818f0082387a0a5c0431d7600dc06b8f1b06da182476c82cd052a0a4c7898e1f29623c44397825b1236231478b80518faa1df42ad879e808701440a5836d059e010c3a7821103be3ad41d882631de20a7c77383cb07a23b8c0a88eea84c70ec414882951f0a0f2c1e88f6f1f32054620f84b102a1077e0ef8295052638fa0efce1b05423bc2021c05101ae010c0008f1904ea098c0ef83d124c20e9a131c26305fe3be2131c29305fe391a0efceeb052638c2028c0430002077c0a580d700a20934b0d82631c8e489c1808e1484c7182c307804727bd091e43e8fc080a3084412686a30c1a182c349812f053a0a84123888300a21c6c39a826f1f81091e10882cf006e03141cd83a11eca3e14123816f12aa0b5474d82631efd014610882cf006e03140288f911f820e4c4aa82d51ef23adc7d7824702de098e055805b248a12e48fe40518d261a8c441812f04220314350860904de255416a857b00a23dfc7c4826310fa156c6ed4051842218241c980511ee63dac43e8e2680a3084416780370c12091c0b782e30c2e2e7c155805085c70b3c7d48ea310fa02ac02d9245145247f216ac6a10c121a4c9a089e50a3615e2137c31f0c123e147de8fb907261f5443e8f6f153e303c5648fa7100217cc9a041df8296035c39f874f03be0a741508f851f7a0e4c1d08f6f1f82091c40382cf042209067e086a30d26220c7dc87d50efa21f4392879d1452495a0efc74f0296035c351869303be391c71f829f1c5a0b3c1088393074238a47258247100e390c441887d145249920efc0d700860004126860b0c1e011c034802b0176077c7e183011d5d077e02180010dfe011c132860b0c1e0934034802b055222dc05d874f0d461a4c0ef8eab053e3a6c1c983a107a23a5c4418eb71d3e21f412041df8e9e035c0ef83011f79077e02180010dfe011c132860b0c1e0934034802b055222dc05482bb0296035c14f81df06023e320efc3b106da0e4c1d0812501a2235c49c83011eea077c7e5414b81ae010c000824d06da182c3078ed502960b543a78ecf054238640238069005602ec13742d581ae3b5478c8e1905423b3c4aa826f86023a120a5c609069e3ae4166829505263b3c70c895529623a1476580ab024a1cbc12d891911b60b0406940d78086000406b826f05aa3a1418f80c505f2052c75d42d581ae010c0009335052f0c7c13fc0c505d908f613e823c84df0844137414b85da052a137c0d7063e031417682cf1749094600882b882971d54b0d921681af09fc23986a5018a1a4c0a583a10726010c000824d0f12094406b86a30d421834305860904de0a5c7678ed705120ef499a8c2104be3b44441871b0fbe21f45c88cc5196e2e6c3de9611044a053c6148e6b0af23b34aff84130aae2cf214bc3a1072609343c4825104220a5c16a86a30d26220c171828905f2) (ReplayFast.packedGroup 6 0x31340df8cb7088e35e41168207093e2c54b8a822a8e2b37dc35b8da5193a170c37389b311d2269c4c8811d182a070c2238d79198231340fc8c290906104c2ae83531bfe1c549804cc1845a4a9cb8a8b14994307e424c8ca0993f127cb694c7790c6128469f9374982b37e45b28c9f182a369463b83fd199a25744c88f0f114237fa64fcb651b4a31dc6ac84471af230ec6d28c4d036655442038cb4982b37e45b28c151b4a327c5558df6982b2d946aa8da5193e31dc6ac8df7047e248c4d3811d182a271c95380f5021e34bc3d394f5198134be49189a71302509c22c8d2e9aab36946a7c4471af1234e19688d29a7f1f0c3e0822b29de48da696c7ad0b7603fc2c392db027534a619d87709a3f3e5c9b782169a2715043c74d0d8cfa026ca784d0b8eba1d92684d45d05c933ae27887cc99cb003cb5d4cd789325c72660ccc10f6a1eac6f34cc789265c72660cdeb1bf532e60659308996f3c3c6ff4cb18d4e1aa421d4cab9bfe47546ac4ca383f24c0a650d7112601327e6fb8c9d97da3002644c5cf193d319e00d8276984b1adc9fd4bed97da111c6d24bed98022fb46bc491d865612143d59301123a117444587e90fce2114423885f0e3e4e42420c10510812fb65f68dd9184a319a63dc0e72041319e63386e118f63694a908c2898f7369461489c71899319e63386e111623694ab38d5908fa1b3435b86e1189a37e4103822d093e5a7c19596d3162a0a9407a85cf27f65ac44d380c512520c6cb1987ad1bd1319e6d28c6718ef2e6c6d24c67913e31341039507045a2c546ac86b71bfe37a44248e950b724e9262dc5711e1d30d623e826d07f65b7c4ae89652526343c95d86e4984b2fb46ec8c2518ce316c2ae8c3498b7316c6994c679b4a1b84614855d115e3694614841303861b348ed8c7718ce117467a4c77842a1b8411d4c67a9fa5cec98d8a7f13c930966d28b9b1b4a309444f84831ab207e435b89f31bf24b2465a4c259ab21adc6ff884927de401c33687a70f6a3092631d73b243a53f262dc45908ce369a620c0ff214d30d661a8dfe81930324b584c35970e37f2612cdc92b3237a260fd4db0e352fb66008d7916ca2fb43708c25183e072c953849b186a19fc4554b9b88c237f233fc35310de55f2271c86f10a253d4b468b9b2a46134426e867f2466138c3314c2597da30946d28c3b938e30a261acda5185311646994c2596ca307e49189a7023a369460ad50518992e1e35b8b8697db2fb45b28d59182a300c5ef866f2a1a26cc4b383fd08fa12dc1918b88917f037445f4c15982a11846d24c1d838a4d2a60acda707fa248c4d9896708fa12dc1918cb697db30045b28d59124626cc4b38bed1b4a5c8c6fc4bf38caa4d2a5f6c89f1bfe36945eac48116792ebe3708885115d2ea624c966a974707e4b59476581361d925cfc5410b412e764bb83fd25490dd65ba8374972b0a0c7ff4b7d818210ba1f1c3e307ca49425bac50725711c1633880830e090dd6a2d837521f255ca5b7c6c5253d2cfe03886510d5a5a84b414ac982a22b2259ec9231366259c4d3929307fa06d4424960f096e0becabd46f1a8361bc256fc7bd2b112b56026962c83bf116c0ef415182a22edc2238d1295a726d41658c5c95933424691845517552ade2de94a89563090c5214a1187d22842521cb491486348254fc699087d28a633b8609288e03c250ac80b10a9281e38196ea93cf192c326875a92a310fc354895113452716434843e938713044a849c1897e13042ce80fc85970b2c4e082bf05a2439a4e0d0f3058e4382165c2cb05ae3d9a4dbc9b720d60b4483f49b785b20b3c8b548b586b222d24c3c59d12b74cd49e8859e92b3500c13246b98d724a524a8c4bf12a203f24abcd7917a64af45a84759a57a1d64a0e49558d4e52dc94c443988720afc16882cf20cd254e30496b492a3179c2cf494da56a349a49dc677127524f608790de92771b2c97d82692e5118be365862e926b1d343ba49338d96015a490d2f1056d247e32a865307d5246618f81350252413a488c1b30cde4e4a1ddc46d07765972476c2a5063520e641c83e691b349a4a7a835310731d5441c48d7884e3c6246ac7c92dee4fa2469c7ad2c1123460109490918704444c348b795b62b4c3c98ade914f1aa41048cfd0af520e613a827710a257e2412c6cb23b5200e401848f091231da401cc69092a32220e0c1c12b5d1f662f685768fab03fc99147738ed24af23b3c6c927651d9633e92ea8e3b5cec07285f329fa0ba44f2926b0e391d8e44f84a88e8b07d40df823a8e830ca423e8f828e5f1cbc39fc45908862f4a397cbb50e5b111c68846f99ab647246ac46f59afa47246bc460b835258541d445fd856a4f44159820b0d59154661985510912124c61d4551aaf230d2266c4cd07bd1446b8f8cd889cf0acc7df82b4899b101c1fd8b4a89633b2411544af87d22e52238c6cb28dd11ae954855883b30ff40ec88f72e41114e24f93c6889f0e6c87c442d8fa23682204c72700761322201c0bb02310f7e5a08c9707fa31ca1dec723053646f21dcced10aae3b321d9c6cd0af105160a2944487131b2494f43858d924ba2114c06d04510e0e366857486f720d47f5434fa812199c3358b6686770e143bc42ff801e4dc217ac0e50af10b8e008934884df070c92883f0847b09bc11e845505c5))) (q (ReplayFast.packedGroup 6 0x6fc116849f269603d422e969f294a340457193d10ca6227c7548cfb239e33b271fc47d1abd38de57483fb15b9388e11680e09bb70ca41168b189a5311dc23e8d429083356c65c8d5283b30ca41918adc81c321040ec80e11142138e23084591a75076607088a301c2118427184611a520764070849d29ea22843d38c531c0e0cac8a7950509060fcc485926918b224ac13582a5063134a60ec80e1114233cc33fc4a10cfd30763088877103e3f820ecc1d91083307407045b38b66210260ec8a11c6d1b3e07a87a70a21076607088a303b1138e4508e2283b3038445081d887731b142eb92e883b3061433584611c0e07646af40e181c234a41dc8b671692362c6ed43b99c7e06140708d29047a307430881a9113e20ec39793750f7e03f43f987ed113e072c25086dd040e4a9c8eb823f0292050c27186cf0c8e19447678e4f1d9a3864297850b0772370a60ecd29183a391e22c8b489c8b27b46a94e278fea389a694cd29047138fe070889f08c20d3a711c4471b0534a6694849f0942388a71bc46116d537ee2238b509a5334a407084611bb7227c5b54d2981c2307444f867f19e7111c2308d828cff072c33f92a6983b038441c8c1d099a4fe260ec1b5113e2aae2308d5e9073118444f8e028de3111c61e40e181c208e2079c0f3090611f461b434f9c062dac3328c5281e718441a786f1030a4c9c07996e927f2313a378cb67166e58f45a540f387fa356c3328c3681c3184441c80e101e61bc41a2814d155503ce070834501c2053441c84a1039608ac0708341168a03cc10287cb02b20baa070c839168a072c25088510c2203843788aab235a0fc41c98e1c9557072c250822b0d321aac4588aab0742220a555c1cb094221441f5920f11051bc6079872e81c308fc41c8b4501e603845558c21235a05240a189b50de12aae41c8b4503961284079822b040a1f2c6fd4a3b936a28ea41cce2301e703cc679883892b311f4ab648138d7649ec40995b0907308fc079849f01c20534266815f063e4d2c32781b10cbe0594297883916ce2da45a58b5f08fa1724ab64839830a49ec4fd88f71c02356c65e89611bb503ce24f80f303964a9c33f841b040e127c43780f3047e4a9c08794f51c3a4bbc21e40f390720384308969f082e471c458849f040e21bca2b80f32d1a114c90788830d9a521c77f89b707d20aa44ac9005008e018460e4959968232f46618c731556329241cc207093e21bc0709457083220e4288823f029240142668b41197a523c6394839847e5a7c3c48839040e127c437968d0c2222c4229835906b6133469486ff0e1a256412e82a900560714085934a9a531e248ff810f2696197c69994871dfe1c6c4db825f07d1319e22e8cf89073127c103886f01c2515c20c80f3a1aa0f7c6618c73065611f48b240e181e608f40708e2309424dd43a4841b25c620e470e8c6706d103860708d2919e733cc9534d2981c203ccb4f8453093e08fc0a685110e9247fc0878cdd25c60d9a070c0f301c21cba330c1851691038607085111a5208fa070c749040e127c079823d2d1a184411f866123fe043c9a5864f0cbe34cc070962f0e6a4d04aaf876e81c31d248ff878901c11986079849f040e08f421e40f38cc203cc5a28e231c4f1444679c14d047d03ce33080f31c4612840e58779068a12cc087944b199d03ce3a48779068a12cc0798ccf0d2a33ca330c661047d387642884a11c391986330873524961dc45a2884f2076388e2238d4316a235f4a4b8c848cc31de4330810f282e333c34a874901e633cc9358dfa99e7476c4584661896619845a2c85109420982330ccf3168a12cc69484190cc133ce5a284b31a5233cc6fd4d29a076193432e884f0292053c6944b458966592c20c85111bf219869718e5726161c2407945118cc240ea259c74928b2492a130c261113907262238d7c81c3043c66e8611293a4a9c9a5864f0362197c0e48d3309660bb407080db02a653c49e144b38966415c2888b448cc3127c330934a9bf75a7c6fd4e1ba11e430418290bc8883127c10384409c2b07247344dfb85960b9494b4df9888e117466f4b45a0ae0bb467c93f9168915be8559127060a45322b4c5690ade1ab26f5c01b037a4eea6f3c2e5280a0ba26aac70b1aa9376e1fd8ccc9b93109c9134ad986720cd456c4dbd890658f26d0c3fb2d25362e0c593c09af703fca5d4d7988fa5c6a6aac7110f8d34fe08795ac9a67043c9124cc18ebe1fa2382c5b30e091b3e3678ec8835f06d40d746658366199490f4c3b8656170c3f4487b8d8221ea5b2d4ef23b52a2e38a8da518762d946268a8b0906487c4518df69517369461d871519822a2a61dcc3b0e2a3694230889f1bf930ee38a8da51aaa2d946608df71bfe121459e8b9b18763562660c461198134be2f78578998322946fe4cb789025c6a64ed6ad026d3056377880095172d946fb8c4d2b7637fa38acdf9182a1c541178a8a951f1eb407f96cc95173694195867b0db22a345458a8f189a07e42418c9d1bfe1eac23095f5088e117422c8dfd13ae35e467a8d330d8e21a47ae8233162a5acc3d4971d2b26243c6f48dd9054a28142eb8c75111a3c3c48e92e90d4a082c4218d590b9a039c0e194f31b91327623088a11bf91c566d28c151bee327435b85c30dce269c4d9811d132223a438a8d592396) (q (ReplayFast.packedGroup 6 0x111c08b41af81c238140d7844708ba11846c28d031c16271c62a81f90cca2c849ed93b68ccb03844e38c5506a607e407086bb239219944d389a916da04743b481c308264f246fa95631bca26840bf8a7f0756374c40c9294835f03847028d61035e2c8435d8c35199506be0708d611c0a06bc5b691c901c2269c08e91cb045a31520d7c0e1035e38124d0d1c913521da430888c91e7220646e989a11a19331607088ae98ef067412e83a691eb1d74479c5bd2585204e8e489a713221aec346820f111622243d787b1108a1cb21e2c26d22490f0e4248e9482e317040409476822f1b5433586072dfa06d408b83fd1092120440988f311ea23dc4cc84b90e564a4c4c887692c1e0f140b883c295c7101c4d749f3890a1ed44f98e9494a711742308d00947f0c04afa4a3d84da3d1c139911a812b057c0a9809505520ba24f9d4791115277e4249006920348844eb89df13222404445868d2541278e34783ec8e8f03949bd41718e8e05c24d0c19d04ba0eba481c18508b21eac242866b0d76581c4458643108e2114346885f2e1626544cb89db104e240c48e81d702625ada447c5770af213449b140d78d8a035a289c5c70cd202043af84c528ee4b3c28948218bae14eca62827709ea1d5498848079ff20e9a347c663084e59ba0b8c8070cd61b5435d86072e16208442f89e3111e05b43c0835102e21a3a4a5cf871e7121b608b83fd29711cb68e489a90ed2199c46489a10c351bd63d589728433121c31a8633043225b4b03450d890e07e435d81850cd606cc671941d080e241c6628a3d147e1da4981850d2d31045e33581168a1b211c422885f2e15038622c80e111421bd2197ce4515d10386197823b08b2038213fd2b51aa1038613f872d083a0cbc13f8c31090607e45278a5315c621b411e80e103a21aec308850d239227cca1c89a7135a341c08e892913b6070c428889f093a53d466a8d390f4e0404195845d2a9e33441f9956307d60fbc695835d04d6170c61d83190fce1d74152965d087a4f64492820b23b6252c04a920f22aa103a571c27f14cf116469b432f88b20cba26ec6cd09ba15ca197c27f0d7603844368d370c2247244d988e914ce227c69c832b088e344411692a715ce03d42e7832f239e5ac46688d2b018a55a4229920f068a0bb2533c27f1a6e47244d988e912ce269c49480e110da06fc683847d1c462b9c1948447096e34441f98c9f08a65a7c07a82a506361e9c44f903b1a72193442585cf237e568ca8f486d88b21bd613f860188c234ea286c45903f209fc69b8d31239221b49e4427f84fe2284571427f888e2b8c300850d04fe03842ae86110dea35d44d988e914ce227c6c04a678aba35f42e280cb14ce070c20988511e92473c07a940101fe30f463b8d768c03111c2868cfb239226b44ed89b311d226a43b489a7130204743338ae310c609fcb6186cd01c2227c2ae86bb1b02173c19c8883103220c4785861902fe130c30096dd187918062ae8d8114ce04840e1841310a23d2470e8b450eaa1e9c9df87e91aee1d746968f192876180267dc0e104fe15740e4450d81c209fc286855d14b114365718cfb088e1432676c32b0646330a042c50f0ebe0212286cced01c209fc2ae86111afa1bd46ba89a7135626cc08e896912ce227c33380e104fe15745328a6103f2104c0e183b106da074435d8d810b86120c9e4954f19aa4ef4a518d77020604040db8d0b02fe062453f88b31ae6251c262850d081d342e9cc8ef31ae6130c33e809b0bc2430a67dcae301c209fc3088ced088e07e42ae86f5134e04749e48d7708ba558c66f4ced81c209fc2ae822d0de130ce3df92b495c7038413f855d19e529662238aee84ff09fc450827f01c211846af822f11cf314c8e5811d12ba231e6338cc8905719a4a9846f988ba1184b87427f918e111c13f8c331a8635f4b1e8c3c84ff118447388c701c21aec3088f5d15c6356c37c8c371abe199c4d389a9135626b40fc848313e620ac08e86230ed225a44ed93c904364edc9de8d5701ea2ba40d886412ac6354c6398323096e0fcc52c827f067a357467685c30cce1aec109861b2732156c6a88d0b0fd5296652e8a5904be09749df94171db635442d385e7098a14346ae427f84fe33b60bf83af14fe20647f78d5084ff1aec13f821295c7231c35d8ae30cce1b944d389b3023a259c8e58cd998ce309a4e9c2ed05ca031421589d30425319e23e83232bcd2b8e4638a9b95360c8c65e482b90563b9254dcd5b189e368465e48e7918e117466c8c2f1b7a33e2463c8c711ce388c35d84471a862bbc61a8c8491cf2b8c47388c70cce1aec37289b312ce269c49480e1037e08b424f934b2d3e554c07a82a50556227c4968c6719da2a6c6ae847d06361e9c9d7884f29de55a465c8de099db199c35d86e5136623a44d487690b9e473cb58821128162064ab48d53186a3292633c22d15d22c6c71b8ccc925b0cacb4248e7918e1aec23080e11abe08b458f8c351991231e6ad8ae308c2380c07081c908fa06fc116849f26962c646ed889f01ea38044638ddf239e23944b196df1979231e54a8a99093e227c700969f05560a940df934b01ea08b458c84530d9a55a4418839d072e53bc948903b0f4e1f0c18d8def080624b40e088c711ce18046964ae388c2038435d8c670cce37e437289b311d2) (ReplayFast.packedGroup 6 0x3cc5b6867b04662c8419c8483276e5c744858de5130a2394ab4883101f217a46968df52b32478c97484ef01623c749c5852e81f3374c06b85b31be903ce070914f080e332a063c05901c2111c22c84611b0a34f470588a5138e38246b0832b08fa21b41178b6c80b301643978059018e199c07980f9090a47244d389ab023a25a422c845d19a230c44b98fa30c7a4ef43d387ab15ce03d4af28641282e34e419e93ed0bce349c69588f5100103e602c80e101ef116469e40f3818e0164070820708b2118469e8d3b090a472443489a7125203dc079849b254e08b421e80f515ce0a94194831b0f561ed469c8d312a0e32e469540f3a39226a44bd89a71322038422c8d3d090a118469d8a51149a081c35d8d0701e621244bb8f0f045a2234344885f10ba34e457387a70f62541c194872d1a5608448e19309098a03d44a640f7818e01640708459239226a43b486231a7a29442308a4d090a204c69d86bb0c2206a45a48185167a479cad896b71a0e206424d92a72ad208fc695814f0aaa4332079cd310786341a063ca6700b303841b681af088e117423083bf2392269c08e805914ca298466f84851026031c61e84a9198a25cc31e8fa327921e9c07a830115de35dca0b93ed067a179c6b98d750b7a45ba063c36d035e111c23083bf00b233cc5328a61090a204c13f81d101e60ec48e489b311d2259c4d4862301c222bc18c87a70f6a35dc1168aef0652031c25b832f1aea4a840659309030203d407b80f9256a22cc6b9894702e2103a197c6cd0bb25664ad592e91ae603d406285cb02750c66223846119e629945308485102609fc8e489a90ed225ec4d3899113021aec446888b0c7e211c422868910ae217c3968189030208441168aef0652257c6bb83191aea171498491c31eee03dc07c899e86334ac4a7196f884ff12145308a65239226a43b48623134e199c36a86bb0c22181c4ab8b5110325adcad880c509864dec6ba854f1336217c42e970b108e1ec4abd405981e60efc0d791c913521da44d3866708c2117422380e10d760d4c662848504fe0cbcb618869069e070c2098f5d100e092402c87a70f6a0fa467d825d063218f407a8301061a0c4c11d8353067a270c4988c7512a2445c35482710f1e30fa18cc25d06a633ec12488692d8618445178c4b126231d434c86a923b65bb440c8c4713ca4a54b7c8c4880b31aec8e489a90ed20d4c3338807049221a4b618485134e2644494836d01c225cc446888b145e28ac5168c2f1342210c423884510be33ec12e83ed0e5a24c41358189030231d418e8319134602bc1538059124d0d3e0d78461077e03cc242827f04710cbe0d78461077e03cc242827f198a0d4c8e489a90ed2269c08e866706da1aec5298aa3154e2a945548c53069e204c4b9863d1f464f242098f5d0f4e03d458f8df3100e179c12e8eda84ff0d4c8e489a90ed2269c4c886670daa0db435d8607138e126c1038aa3154e10ec4098857117a222444587811086211c42292dd2e16104c5b541d9890a271c24d92a71c0e316407a832b0f5623b2079c3bf239226cc4b3844701e6350c6338c8481e70efc0d791c9134e0474230836d01c21aec242894b03b212ac07995531eba09fc1978a5d14b6295c61b881312e618f43c18fa327921e9c3d787b101ea0c0442e8ae91aae26f4396833d09ee036ca24432f835e0efc0ec91c91366259c3338f2d19b109fe8e489a71322199c13f8d5d0dea30da13fcf2d1e1e31420ecc1af077e121446391c9136623a4230836d040e0cbc662822d03b22ba41948c73098e1e9c3da8d572a0e354c420817101ea09fa263d1c91352188c52d8a571026031c4bd89a71322260435d888d111618fc42388450d12217c39681810422257c6ab95071aa6131c420495f8b724e520ecc8c7045a081c24291c91366259c4d3899106da21244bb8c67111a3a54346868910be21743d891c9135225ec31184610d762b7451c8a37195a0764063872d2a0e06041088ca52612131e8e180f701f2131a197c419035e0efc4638cc5090a47244d487690c46199c230836d0d76257c52d8a571696204c0c291e72d6e56c440c95691aa60cbc79c85550ab635442fc84cd2325257e0d783bf239226cc4b3846106da045c6338b409297231c22e83e8923f30dc56596df184d231e8e489b312ce11844638d5e877f118470184471afa247c1df89c704750efe48f823b088e35f423081af06da356c48f8b19065212147018a93152e081c4a589d3138a0a9465e83fb2dbe09b44ae895f12524a4c4c88623062e27741df8977018e03dc07c81b910ba4b124e9cd5b069232f41fd966d2dbd252e0d78d5b0d1a25dc502896718ce32f248fc0e1129622ba403c80707510f9e1a98c5907ce47d448f82ab084e30fa4a5c45d19f2118470184471afa2a6c1a98ce316ce104c67d8f5d03865b0c5cf8c4f03f206bc2428869152a2a6400280e10d760cf44a589070c461da468089d304ba24c463a82e90d3203948ed8ddf10324c6c94a8a7f1b9d24c615582a90e3600ac42989309a030d4c62c929b07ce47d448f82ab084e2d9267dc83122b9338e5cf8c4f229e101c65e4a9b95362e7e0d784611c06111c6be836d138e356c08b822d16cd26861918c26929707e454a8a9919aa4f2407a8def0bce2b7c38d87b9173d19964a58fee822f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc540885103864b7c27b955a9083299c22c86b71862293c68391cb1912047457389a70dce526c2e18d27267a34aa403c49f10de081cb468219037e4d2c116872d0dba016438a86770c1222c436591810d5a2cfc54086631096114c5e391bf063a11c4a764219843208e23c0c82f23b51bd63c08d42843308fc457872d0e5e1cb402c871511621b2c4038e470e5a1bd410c881388b234e210cc2190f05201e10386df0c124a9c5a2810f0f0e1f1c3aa841b1c391e0e22c8d068e5b1cb4457478196a22f546c2475990c64a8a396c0590e2a1cb4679886300b24a8c38a472d8cc222c237ac6f503911ca626785768deb016438a88b10de3299c330c6cb2e19174e8fb85d30e35180608494168b6711fc95f45998196171490945718f1e57dc34a925b1fd5144e2f982f48a1b28fc31e44c7833e4372207c9a30f0d0f9e2408b9c865f4a94787431dac8a3372187c3391975086649189d92e4507ee187878683b347dc99b40e18b560384a134117865232e207ccf0f0ae23332079c7b5150e44f2070d3890dcd031e2d68f9c80b303843978459018e03cc24381f9042a038407c812100b21aec2308d3b0d8e229469c87a91a624b2c7d182192ad2175c29d898f267215ca079c11701c201640798459045e30c2079c45901c206bc10383190c2206a40ec886900b21b1c43b80f9018e1b645268a51169203cc2428d0709364a9c4528ec71a721ab43d581fb0b32433a0ecc45901c2180208bc72f01c301642078cf3088e0cbc02c80f902420f9c063840f19e6131c2438fa312ba12dc1f981f9276e243c502890b125603ec07082150952045c78787ab2c0e076418e884303865732263c8a51259103e1f3805901f2031c37c81f9042a045c33d86110652131c2098353038614344528cfb0b664edc07d8fa31216243c46f88fb130a28142898df1081e19846f045b387ce03e40638cd701c2031c07c811700b219ec1f386f90652131c2868869114a16cc30886f1038607e410a8a83150a4edc7d187ab2b26243c4eb82a5140a247463a96070b9a1a9442192df1b851bc6209835319f6229410a840f0b67085409080fb02361f243d58345214d143608b84c70386104c02c80f90d760f9c0638461065207e433d8611276e03ec7d1890b121e237c47d8985140a143470385131be616cc6f1866181964a8452381368b67070c1a984130d8a17bc41092e907da031442695fd0425144e3da95d728f23a52286c0e12e01131e1f3805901f2031c24382150c22131c452850d1aba1ea4b8e8d571aa655a4418840e8a1b0f9c02c80f9018e229419489df2d260fec3d58cc2898f0f9c07c84610652357cb4983fb19910f9e1f3850d0de10f9e02c811701f2048406380e10c221be4230832907ce104c1a9822f098e33ec43488a518a21eac61383450b66103c62485c70a26311c2ee94eb249645ea207c8a52ad214ec2eb840f01ae0ecc78e91e3272e5a8a2d9c1210236312c3e48c4087cf016407c846107ce0484063850d18a630dc4528c511e1e28144b3891e8a1b01641178116898f08bc629440faad2566441880d687cf121406343c38d8a34ba08bc11701f2048410a8234822f045c6fd811701f2031c0c2844703ab3214203807d03aa26ba197c8a51b0107662238d42822f076408b832f166e271c5a5432f822e03e42308059024207644528869065e271c11a432f830a03e4090892d018e01643088d5d14b6295c24287ab03f6354cb7385c71aae54046a894eb0eba24020fdc66b030a1aec2a492b1120620649be411780b20764452836d022d076607c846100b21be422e841d06da031c6298b6b065e126c95381850cd603cc1a984850652316465880f5253607640fd8de301963324203807d193a12da0fdc7cf0a9217bc6978573018a0b7416f84c322c645cc87689ef0e5207ec63f87a483b3081c1a9849b0876215c2428e0703b21eac1dfc92b2da90cbe5b580f31abd03e607c832f069f1164573432f80b208cc07c80c700b211645a4823118622ac4b7f4319831619820d7c459186103e606380590db2038435d844708c21be407c8a0914162bbc58f8869114a2c6c0d78ab30cf63d7449684850f5608bc56581f9043259c44ef95f507e62ba44c781c306a65b0c4038cfb15ba0d1412e83e7126231d4352820b1346560418c84f70cc60f9480282e927164804075431995962c4c08d87c92ccd06be07c844715de118458f836d018e03cc57489c706322b2a07cc0590466031c07c8447035e2d44b7f8301880e32120d7c0c701f2016423081af114a2dacb7f827f880e33220d7c0f9035e2da46618407229d06be02c80c706da118407c83010d8e06bc13f835319da038424381f90df21aec18c87ab043259c4afa83f3131e33ec8ed88190c3a186410884c3069e2d8c3e4832f020a05640a69052869f206430885e52ac62d8494a8b5f0cf2336c9f481491e3a477a197cb630f92041483a8143214d0c6602c86c7018e121c3ac881923b50c062868b6a84ff2d2c266914e835f031c07989df0f562da207cc0590466118402c81af114a03e20d7c0c700b208c459b8c51184e101c4d7895d12c2264447b96070c8649ea08bc0c7076203cc2668b691682316c4d740f98462314a079c461022d031e07080590c22031c62a81f9088e11642308d851a7a382c36388a51c12) (q (ReplayFast.packedGroup 6 0x3e8c909895d11be23ec2e084b7026e4a846e883f300f205fc9d4823483ab00a42308c5303f200141198b6b0366222413f8a44812b00a400281cb08c233cc37c84e3154a2aa46f182310936081c9538353163e10ec62c96e710e621c41548df31ee2044c38d883520b900a600280590052229438a40298052001436384470dea20cc45091db1b0900a604a802903aa121400288a5088e11641808833254655a442b8c3d1b024cac5a84301800a2294618858d1a7107560028029114a08c404a8609088e116418089c72aae2bbc5a8817f03a90c0624288850d8e1cbc5738d39093621a410387ab253e1bbc3e48d310b7646a2014c005012a00a445284850d8e111c22c845d0e5a20cc8ed8c3d16a20c04b38472d800a025401488a5088e116422e848518621636558967088bb36043308d388053117400280292aae08643048121000a1b1c36c848508b21cbc69c90ef093621a42c64029805211760028459046229644e38ae68053025410c8121125a04840e580050ce600a430486d9088e116422e862725da1cb44e38a630f074a64951472d890a1b1c36c95770e5e34e487792990936163610392a70f563b24b26445d800a05fc22c84470242182422e8833138e39cc6c08d751ae62d4426180cb0b8e01fc9b288e128ed117624286c70db24dcc171872f1a7243bc906849b10d2081c3d590310b1a593204acae10dea001422e822f183212f457081c30ce6121422c872f0df230c45278f55114a1cb43d596711cbe0fcc46f81f500f2025457392cb27ae15642e68d2688bb2b8422e86f5800a11644508d3c8b33228462a445d88ba001410c817f15c21824363859904661164397872d18622b9c434956903f227f43d492770c4634c4341821316de03144534599890a001422c82332595117611780048433229400241c98b965cc20d7c5eb10da5a6a002c00500b2353c0028cf30392001440341178be648ea07bc1210475001608b86f50d6e07243c181c30b3219dc3048005043206bc0fc88f52a06204c07b848513d2215c271944308b211749f091cd19a220e63dc82ab1a25204e36d88532b05045e37a8117035e08ec0fc86b703921664002881308b220e2409c459102520e67c58d2a9027293c979933d0b62349a0d7c117035d1bc638d882f09b25b8a08bc783254e03d400286f510721bc408b88128de3166436486f1040e182400288f5253e21a427146f190721bd435b86f10f064a9c07a88c78b721ed45444839839208b4002834e8de307243c180050b321bc410c86b71072116495380f5045a081c36f86770c1234f408b886f150234ac3648b3e90734a9c07a822d040e1b7c33b8609164221bca7a8a810f4e1efc59f8b130d92038458746f18f064a9c0e4822d040e1b7c2cc86770c1208647028b1910de53d454087a70f7e2cfc6f783290d921bc23c1c0050f0620e400286f508b21adc5738c3518c920e60028783118e001453386b7107206bc4fa845918ce3192463c22d039121b629f8559099e17ac0cc96489073001407b8219113e001427141af800a06ba409c4591a551bd60028a668b33001402c8c28800b072440988851072001402c8df7189a2fb40fc86f50b322c5237ac1c900b2086400288131bee31345f686b70dea3564209835303863b846fe848703f222144f48857151a2a447ae8f8b1bd2117467a8c7706a633ec2f396c31262042463a8edb15be1a643dc8b648deb27d437a4813902621b40e48ae108c2382a436c1c9102600142ae81c915c22aac23088e6902700140e48059189a37fc2ae8d59239604744ae86f598ce32d2002c1c9000a221441c86f50d6e072402c822d162a11846fe89c71ab230d465a46f5839201646fb8ae12a4a001637a81c900b211840028dff15c2382a002c461040e07240df800504320164437849f045a5a7cb46934b113e03d45298dfd15522c7c15586770342204c19486c91972378a41ccae11155204e3048b3f06f654f237ac8391c091bc6b048dde839308e40e48dfb0392204c4638e4683931bc439784470de221b440980591516072437a84851246269c4c882192546215c353888b297a1e9c6bb893d047d1bd62238d8483930724378c6f10dbe21b402c8a8b0c12081c953823f01ea043c37a8923134e26044c888130d96271c43486ad0a6603dc47688f588b234c2476c7b52ce63a52409c86d11551bd637884611c06271c53346f190da1bc40e484470de91bc6409886d0de2231c22c8d0717aa34f2463c0590cc22a2a378c0590de22a2a409c86d102611847058bd51abd21b611c8219118e0864436889f0cfe138a436c239043221b4463c89f19e521b610c886d10721adc437849f1c4e081ca2b889f118e447447686e5136611844b38841096d23b63378b4b04da2d02463c89f11130c8c2308cc890db086444f84611c7d21065b583fd1abd11fe6af847f18a520e641c8218902711847014219843222ba396c0590e2a11642308d3915c2381a160c2c107d5086639680590e2a0864458880795c21cba396c72d1026016438a88b1100e1cb410c86771082070c428849d29ea3884a21955910da11c49df84591a6e30c4af28d31090616dc5b8486d80b21c5410c872d100e22c442094f50c1219dc5408753093a070c42895591c421b2c36e819f10da1f1c3c389a300ea07a41f7486d8c12) (ReplayFast.packedGroup 6 0xca41918ab4952b1b241504a9397020c9455e4a9195220c8c1928af895232b6c1948c9485670aec15948e38dbe238a546c1c504552a263a887cc950f1bfc3e6479998421e249358798950b011c6374a83a0860fb2531d4932e6e106a097c12f01b1236e0e9818e8fef2b141948be28e3f1fdc0b18344885b0b749f840d58e3e10b453189d10006236c06a4a7f83e208fa533c06f0805299655a85c517090f5e1eb866294c32984169c5c51b81036601d82d30ab6102491880d894c329842e18b0694c7036491f965294c32c342e48afe94bb2ad4591807f1705296e6a5826d19250c3e52d830f1b520cdc6494a5b962e2b6457b447b94b611ec5eb84811775296e5e48be909162ef252bca57179212245de4a45948a296623b848517ad295e23b847d1775294e196832b157929463c59622949f3c8c6e285bf1ba929362df8b0a948f2abc5a9808116750c2618482b8948b2f242478be8947f222c4308d6c947300146d2434385760d0a51bc5fd1cb528be794868e84d319dc97d82692dc5272e24c89cb141928b61198b58945700146da4a0b892e576a178c60905e128262a78d9693ff08cc57d49fd800a363a4f9c9f315a2020c57849f380fe01f464549e98a765a6a4e9c0051ad921fe8fb887e938727fc4a089dc937721341af92dc9343001457d40f98bbe03e4823499f8f6a16bc07f8f4493070014690495f9b621e4c6cb4957800a36da4a8c00516b1253632a865326b9252e821904689631b7c258492d8f960ba21dfc53b0bb650dc1df49278f4e179c0ef440f881e1f1a48fc09b2a7d1cae39593ca923b1b34b7c95992b4a4e74441490381fa043c4e18e889203206495848fba35a02644f8477185421dc247ad0030a0d23b63e788b091cf1204a1048a789861ea2444c32b2c0e1eac959487fa7fe10f2420c53b10264daa403d3732b4d1f662e589ba8f77125c9ab4717925a5a1a37ac6a90de917c638b85f083bf270476d411781ba045a0a8c1df02a110b638f842c888303943ec43bd90de1102019c033077910262ad840880831cc402047a98d7656c2263c677098d1dbe2ef956a8e831eec3db87bf01fa1c6a396d5532cf91be641996bc8deb1a84a7345f18bc221fa2e9c33d27a516662428d7e89c701e4b4e447f8bc25a9a230c6c30ce60bb41728459816a545a223c85301f10f1e93a852e85e302cca8b426390a64dfa02cc2070d8619cc36c860906a6072c24d955300b20756438953681f31974426935480b3174c42982f08097070c0254029840e21bc9538ec929e9001607c8059000a00a454587150dc222944518dfd1956098a07cc45903aa201c1e380f9024200140ea88a5125a00a422c8d29088e1cbc6a18b511b0a2e7442b92a288b30f1c0ea8869000a00a445284592546341c69c8d3d1e1e1eac50289df12ce30c4666822f238d0f1e2f881d599e60f1c0ea80f9000a00a42308de3019611fc11780291abe382c4248481040e2dac42081b506525b9c3a08cb7173a12dc6f983491ba2215c4ae843b132222a4112888d0f4e4ad223fcde302421b0c3398609093e3efc45186ef1c7e545c70385c721050f1e0ea80f9000a00a42308cf3065208bc71f82071abe04843618609078e2dac4208e0b10922e745a18857253e37ca1e3c2070d861824437849f253e0c741e3945508a50f1e36c86c30c12081c43786ad0a7a14fc24f968d1c8219cc27181c500564d2c038920528f6086641a950e83ab075407c802908c2314c23f91cb023a2574b6f8cc883ab00a455540f9800a07541e380f9045e2aca07cc3c70dea2c840148ae90b320ff410c80f916351bd62cc85f1914200121e3c3c703a916660ea86f5078f08c4002434f86b2080a0eac00503aa0f1c5708233069d0f1e014800503aa166424188a50be250348e589091282228437c8e0916d221244ef83fd078e0becb4946f9800a00a40ea85990be222848e5890f140a50340fc95091e1e0ff45b645f1805207e400288a50d8635745a593272a12471c223883323b6350a2ccc8a5186e314459b83fd199a25744c88f0f0b3107562f881d50deb118458f45f1805200142f888a308c2357c71f8c531082382c9ab969305f6277a2f8d1b1005207e42308e0710822d34a84458d85421dba271c1a321b90efe45f8166812b06647aa402980b200a404a8b9a83ab08cc00241cd920e260c9c24095800a073411881cb0d8600a436c809508c2111c6c18207254e22a4428886f167e481204ac005012a07341188029114657142308aa5163e382c194848519e6126c10392a729c203d46f987b509c631641a982a508760c6c42b83be839b11840ea802915522a9404a8005115233cc0e684e288bb2dbc27b89a2839b21bc24e86c30ce6182436c845d039a236496684db238911761a9849d10a20c0634783f084ff17c436186090a762dbca468209117e54e44d141d5812a001436186730052228c2308e0b18a612140fc84e303aa2c7c11a832901f64edc7d181c30342104c485890f11be07d44c28a0500f227cc09b8df3018a569204ac095000a1b0c304802908c233cc37c84e3154a2aa46f18e0b093a53d433f855d06a63c1c4518fbf18b2314c5b58cb103ee381c15584831a3e06ccb8e8df32a122c7c3e1948d07e64aaa04ac095005211846f1802908c2314c0fc848503aa2c7c19480cb01f6))) (q (ReplayFast.packedGroup 6 0x52fc64b493f924626a43b480050f52047c26180e10aee365a496c4671455240e0028d9c90cf00143aa8759819e260a3aac44d1ad919863668d330c6f194494f4563800a2d3c22a8b5a8a9f00142118d6c83b7001479941ab800a358c22a8d90819f06ac06789c712a20014330854e819f1b8411f86e125a606acaa08e27019e5a7c155845306b621bc33f8207093e515c20e8005077a254449189ab11ee19bc71984191a9a325c0da8a4f03b601e404190052b86363a0d8cd9d29be365a0d5c0051ada06c4211886312a206ac95180050a9f35345458185127e325a211c455145506c6370823f25a6033c0d589510846248c4d48623094a07f435b8637067a2a2c41986cb2546153c4bc88671cae55cc0bf8213018a0ba4528822b036230bc4fd4423800a158c6db41ab93a61d543708423035608fa211c759084506ae4a889231352188c2118755113e30f425081cb10a2218c0fe80cf15165adc062897903551d56370823f0846559c4a88923134e264406781cb000a240c19e8c290c6e2a2c41986cb2546153c42b86a710ce395c12495730f060e7c1cc885307d60fb42398755127a36dc3cac11f111518de49189a90ed2188c4d381fd0d6e1b44002860723ce5adc3d4881909861d1c6db88611412266a211c0051ada07f44a88923134e26044d4866f019e1b8400292d32a821154211823f10a2072c2509559067a30a42a78d990f2a20b43a093752c96215c07a810f0c6e367a3cac85103961284aac833d18521e54449935f0e811e569ba964b02862daa2a7d73b099e0b22211c1fd0ed2188c06786e10da2001454596b70f5208fc26184a12e7636642ad96630a9e15542fc8a190846469a2b2c149047d158e49189a71322264c81b8d5c835708ac44e8107029a24b2067c0cf0ac6227c51580050355033e61b81ef12a24b4c43480cf25462a2a067c9231352188c4d3800519c2479c40c956916aa033cb5b868d1b6e264490d8d4c83df126c0f7456395d2550461b8869040e001467086df0d6e1b84ab3969f27a208fc4a98715239226a4311897b129a3aa42b18b550b861e5406785650d165ada5aac0051b2d158e0028b550b861e5406785631ca613145ab8ccf16a5253624f894c987b206441991e70e2930c60028469186130de0028ce108a235b2618c4511add30be52783de98531c0412f8e5696d729441744b5f865a30a253ec67716d51d0e141874290db19a4a7444c1898221b2444c485111106be53e81ae949f101c5af45a9949e16a23b0c1210ec10dd6361837492770aec190483990e620e248fc67d123d137e41784de92632b8449d4571849a24c2173c4bd05cd12fe380857088bb12fc22e488fabd6223a60ed0630b4121b6263886c835f131c0d747a38c1e37aa38ec36d18390b2619e871c83f70b243d140298dbe00a20a5c14b03f5038635980e0967f195c59f425b8d86096a0cec00503392cc60738b9c8c5f199c3378b30813319f404c44df89be18ba614c0ff2a75309e44f8db68b131ed42c44685890e1a12607c0e50be62a925ffcd4b000a2f025f1c00518252de65bc800518892f560028bd293eb1ed495994bc8d0b25744fa811d13221a143418e66978b2e1c6214bbb82ca2a941154ba5ac1a2fda5cfc8992239297e3338ca8877b093c12683bd14bd2e7612693f313e1236624e88d89737172c2e28d86971b345c5728b47250e34525c1c6ff283106765e183fb171d026620981c3033a02640fa497d932a1a2c4be4b6d96da29740408b2a96fb0ffca034b6f9c2200f471248db8062236a5b6c1d100fa29725b5c1e72cc92da603f94d2945728ac6084b6797fe00146cf4b659b6600146074b63865a1eb42c44b61a6ee4d1a035c06b24012a0e7a493df15052bc6445888d10b221844248d4483af19ac0c281d690b71b6460c95a70a32216a55dcaeb000a2aea55fcaf1000a2afa5afc3ff1a992d366a68d2107ee325a547c9811b1e2a3c6ce494b98e2252a310c6212ba52d2ea7a92a70f4e4c925a4c00516692d06aa786212b8d2ad6002833506722ad252cc00514b12cf60028c10966f16ecb2040f989aa03e2591c53f01be0f0a590c17f06f52c7e09681331f9904c6098904a96372a2c5ef40d5824e0352587cb0f1fc92c4e57d8d8f0b82365a587cfd905063f5a586ccef1617304c3da8bfc960f2fbc0418b3495ff00145f74af9800a2e92577c005171d2b6e56d9053026242ca56dc12b0246421a1ebc1b30cde4cb21eac3d507ad2b466ca8ad10b7a16ac6c44a1d95b62872574cdb1000a30320a0c1412b5116a66e38dcd1bba16a46f64ae79b562b760028c06949f36ec5274adb800a29ba56cc0051b352b466c685a91b352b2e32a81f4958b1cd49234ab390163f12531c48f1b5d1e96b0c805507424c6c53147a185760ad2379c7a10de61e92557c0b505be4fd2555c2e127e9019e03391d29553011c87c40e9857603a2553c6992e0d2a8634b8aa0954b1a649cf4aa3837e08aa54dcc95000a2e323c2c7850f892a6627994448def238c37b47618b9a36fa1b2d30b06c905160378144880b2ac42028b588e871d0c3918761287e53021bac67306e9294e5298b90952f1b148ec40eb802e03aa529c26d17892156408885484a343e41288de681d7009453e80ea8fef294c3fb40a380320044051430981822df41844a939526) (q (ReplayFast.packedGroup 6 0x146da813d88ce3482064c901027a108c10383f915c24b4c43780c9047a1b841168c9f01ea06c2064c901084604f41fc8ae125a6114c1ad969f0dc208b464f813f000a0ef435b8d9d019216e4b64405b80b6255a09ec00500b60204613813d000a36946da8d8b1a4104f648084230dc20fe4969822d193e03d4040813d0f7e40ec32e93dd036300146cb83b1192d04f621192d308a60d6cb4f83f912021b841168c9f027e00141de8da5239226cc47480c9800a36742dc80fd01760fe47ae80f50102100c03280c90556325c19281c91972363c6cb867d2b8607f2040c3f9010219dcab386e1084608b464f81bf027e00141de954110de081c36f89530d96182459f969f0cc61e34427884b071102060028db10dc224042e787150cce1adc37189b311d20204458956707f224043708423045a327c07a849f040e1c5c190813b0d9a0314b19408181020014ab386e107f2108c1168c9f01ea24042e787150cce1adc37189b311d20cc4670886f093e03f409e867d063a114cb4f872d178e299c201903b001e13cc1a2963b096626d464b413d800a24042e781b10e29020600295670dc20fe4211822d193e03d40df89010b9e1c5433386b70dc626cc474833119c23d74b4f8081038222c409e83219202559c37083f9084608b464f80f5000a1c5c65c8d96838319f4229969f10de3d74116849f01fa100c396800f09e622c40dc95692d5106e61ce8397038104f6089849f040e1b34b978b312c650206ab386e107f2108c1168c9f0e2a001407a89010b9e199c35b86e3136623a438b8d8f027a020464b41b18cce1adc3718a8f134d06be11e84f719cd016e44283f9037e1b7c35b80050846081c02d867d03722ebc48085d910d24604365862712a614cc0d7893f2c1a171406589a713522094311897b10521584261862902fe4a843468e170362411c2ef8c1b088e51aa0d7c8691c2e06ba0dcc0051b4a0fe402d8901064224fc5d791c9136623a433e80050b4a06461928c9680b7108c10383f9037e1b7c35b800512020c8402d86090cee06445cd86e7135225ec2ec886923021b2c4a985330a82150c49f80cb098215844178829098618a40cc819f1c2e1c6c015946309ea109c53e807683231824442853b1d524b4a02dc42307f224040e881bf0d6e1b440028a5f0dca269c4d489b312f623a42ec88770eb22ebc3e78b9b125a4a9c9a5847313fa24fc065805b14da29ac6a4884913f2503c34686870d12217c42e8f770f6227b42b08727007e26e437e89cd11de1e74b5784630a0206440dc899880b7032c35b86e5136623a44d4897b027e00147f79399098a231c0c481812386393415d96af0d1212ec29b85390e4a032402d89f9108e21144248a55260924fe00287591b2d24b600289010eb22e6c5d787cf0bb221dc35b8a5f0dca26a44bd813f01ea27f406482bb16aa3694463c0cb000a1e547f784c52386393429b93a28f2b062c9cc47138e1a1c4c3e289c08eb3108c19085d9040e541c5d7432192021adc0d0890281931adc0028ce1064203222ecc88525a516962e285df197251dc07a8079256a1fb448a44c18cee18acb94817f09864d92211c13f13a50ec61928cb883fb17acb8b41c9810242720d0c0ff118d05c62609732827f068409f81c907f104fe09f845502e2227c515417182e2001409f81fd0d6e1b446d28db70c0e472443089a71322266c2998db710c210742478a3f2dde1e520d0c005034105c600281a107f205c40e4cae1084505c60028a5f0d6e1b9448089b311d207246c78d97192e0c940b841c9839204fc44f842283931d640e4800514be1adc37289a7132215245f6813f083a16941d88473044a4fb43d38a3f1b6d0ec609f8005120211442ec83f908260ec42a4836d0f9e07444fe85cb1b6e123c2119187234e21dc20686f3134a2522480c759134116963ac80050b4923eead995b883931adc0028afb1b1e36dc0e48d4c8b4b2bec6c78db71b3a047c2e580ff26b512262e185b714d24cf46c9432d865a03fc09e413f800a04fc0d0c44d1a4104fe49680050eb22bec6d88c251352188c2e781fd07f204fc0bf81a108aa4a84480413f87f204fc33e892d000a1d6453c8a750dbe1b8447d85a50ca635346d88afb192e0cdc1a28273091209b45cf45a58dc20fe40028a7514f224b409f88fb000a35346d8875915f6325c19b83f90cfa24b461289a71252173c0df8345091209b458485a50baa367407f96968b4b0fe433e800515f606fc3708d970bfe32e427792df01ea1a84b3485a491f719f40df84a110a22d1420983ef038223ea09fc92d000a1d6457d8db10b9e07f41fc8d8f0cda04fc0bf81a108aa27b4480cda51456365c7858863120104fe3ac80051b1e2bec6d88c25136623a42e78c970ef20cdc3af8081068a04fc0629070925b00143ac8afb1b6230944d38991206e36da47dc1bf11f607d2491c6a5014d219e12792c68f0334241764759845a0fe21e2c48907890fe637080cf047d0e268c086cb0f021c6a11ec6090711033e3ac80cf000a08f48e38951030650b46a6423d819e0fe411e81cb094221449ba88672e0a4a9a1fcc92d000a25443378923135623dc3ac83f91a9924b606786df000a25444338207254e03d40a7810f0286260c4968db710d2248c4d38981000a240c49f8a8b12a614cc3da858b0c82) (ReplayFast.packedGroup 6 0xb60788a36802f066457086cb0ec2214c0e186770c120a5400b823301ca398c33182590ea618943b3802c802f003c37f8ae10d961d84429870f0e1a070c33b860909ca5b8c4408e63002e198c17584f901b50ade27296e2852b0d040124259a67e220a128c8530e1e1c343fa87fb022e00ac138944c84830904869830d2121090618983072125049606e853f07650096429870b0e12070c33b8ae10c120094498812504a20fbc1f682410e9a0964165842b124109060e186090cee0944256824084a3214c2138a2f04830e5462e4125804a24c442981c30cee182409284270e9e0f441e5869d0d3e10ec7e48eed0a6e0d1c7cd829518b904960128931024a1b7436c839518ba22bc0f88cbe824b0094498812520ae38aa092c00f004a182433b81c325da1d34429866309f20494440800f004a182433b81c310a6198c27c89310e1e1c3438486cb10ee02cc0158095056e0b2cb87412592621bfc365862b2dc606640f69239136a3174387870d20ae22fc156402590a61c3c386870b0dfe070c33b8ae10d96182401291db0c565b8c441819925fa1a74b9592ed084e13e491c83ed28ce4c7c17640258e16003c5708125004a1e9412083cb05da379c05a86770c12070c409870904a20254169424185da379c05a869f0cee18240e18813048218b417682d38e1e1c3401586df182e195c0f8807684831c243488250804b049436e86df10a61c3438586ff001e070c570802507d612a46f380950ae10096092869d0e1a1c2437f800f15c209041ec8251004a159a120c85303860fbc0928ae1195e379a092c00f0c1219dc0e188530cc613e4387870d0e12049417682e5016a00ac04a949c82672e042218b7e824b2b84365876081830304092812d20f503068558133209900ce73192ec802f19dc30481c310260304429870f0e1a4bb433186ad2aca13e405f929c801f003c0e186090cee24b442988130e122b8400a80170d96231ca23945b033e137c3158829129a102c00884c712021b2c30482eb11020ae43568309086500b638482eb057253d4457400f8a62182433b81c30022005400b84c70d96511ca2d819f09be18ac414894d120224b4007871b25321ab43ac82eb0f1200b42d0814d28fd00b64a686cb0cee1d64aae800f0c1213ec540802d115e08cc1a2402d8c1219dc00786cb2aba004c0cf862b15c2253400a84df1052005c38d945b288e0bac1558ce90f121d643bd853105a6070c463892d0816004426382bb126a47ac01681d10c2221dc3e7833d114a046401994d9000a254410a8a65048100ce019903d2366442c91791b480670f6c019905b217243dc84a812306f22b32019c7230066245c48d88ef118a1e748c190d106ee5942298c94d0d96557426386770a621d62169c60915c219dc0e186cb118e516c0cf84df125a102caae893523d6131c16989b509c614c60b286ef0c05138e27195870a623fd2169c5a70c1219dc0e18011002a005c26386cb288e516c0cf84df0c5620a44a689012aba231c496893523d6004c0078ae10b5208bc11682d3113e0bac2058955023223ec95380050f962c324aac6cb0c12255422386ad040e0884a0948fb91f62b422d4c5a912ae16a430486770386004400a8017098e1b2ca23945b033e137c3158829129a2404496955d00260b4c5808f7111021c6c35682eb055608324abc8a5047516a630486770386004400a8017098e1b2ca23945b033e137c3158829129a2404496955d002608cc2d4954d115d16a6365860910c6227c35685a9041a4efca7a490192021c6c3c682ea92a32534365867728b6131c11d88a5068a11824a6cae11c5625164a280051293118c6904945976a115c5f2493f8c125c9c3478341256d24b636c86df0d9619dca2d9447047624b40478e2a925b1b7436c86cb19021d62480c7091026151a200c401171d10ce21983f0918f19dc46348f581764f448fd86ac8efb182436480e32a210ab682b82ad059508f61cd823c80a31df402848c7833e53e2144c67116f909f6897916d04fa0a1c1449105205a58bc8cd420b84160aa44e24327864e3302300c7690c465adcaba87a8898307e49c1941c838f183c0e3835513c50e06260941c86ff180407e85e113810b4e1698a61160a293458b436fa18a0dfc1c0836f2169209607d80ff16e5207e80f83771fe11d8633b921d28b643e4b714759a8b6511c1764729958e016c58c45d58baa27a2169c2d30e511cb6a9395d28e531d846e685c11bb91c5613680ff212d1bf68939191051e4092343c4e3000d0d868fb89a3005610ec1b0887e8c5b06640be418b8d82062c40f96f48bb30ebc0bb83a88b4b173c99d43ff8bd61ca21e2c3ff078909461288e568ac320641d545018a02387229cc0a500c23c5402b45379e9a3d2c3474501a9ea46b495344c18366242447b81d6897709b42499124896748b41d444978d464a643a988e2882310445c54423849209341724411981630245e083b116650fe62cf85a109ea10421decb77178606ec24b920b24990ec6aef8495128a4e321c4c1bb138649321b3ccbd00b62e3a012c025003200440108296866316dc2e78ac086430d9c1c64297aaa6444211ec39911ea18b20fec82d1dc9072633a84cf08fd070600d829683635254372413f864a28f2064c6a525bd02068f18d0c80b7016c040889f0192)))) (q (q (ReplayFast.packedGroup 6 0x5f6300890682f703ec241872c8297140c81940f1887203ae174808e817f451488e8305214502f617580f08173199c35886e51366259c19c80d3096d02860bf856081330474ae9408b8f760be449b408181320202016d3692e2d0096aeb896d2515008e2dc848503421a0c34087d50c7e221a00fc5190a42198a003c863000e21440e18f492ab212745708025049a00b40118a10800f005c57086cb0c1219dc54088510dba070c4508295003e411c050849d0942022c00396430c52156428b8ec10a2a1d84347823b0296138c09940078116028444d84a110a2070c00f90472e72005c45082951ebe02e405f826f1c7a001c0a5823a800f028425088a10476182433b8a81003e1b2cb9c8017011602fc050889b01723d7c13796e30a2a21440e190471d821b7428b862b09fa07a44f1812115c21b2c1ec80068117028444d84a1093a21440e1801f208e189c27e86772e72005c450829510c6003c57086cb0c122a0436e895324d603ac93a8f5f0a7e02f42a2826f0e365b8c40b85171d8214541e483d9047604840a58007800e07443b086870116426446795ed122643948a68e7722b1052e0a5817b0b5a2b645fd417b9b2a00145fa414b8b6e12242e1800517e103ae00b86cb038619dc0cc817d0c520f2476081f48143214436e801f29fe070c8239739002e227c431800f0d961824b01840f10a2007c0e19047113e218cb01801715c21b2c36e87c702960ada00fc6772e72228444f8863001e2b84365860915021b740e1801f09ee556c10680a11136163c2ca86ad056e0ac40bd80ea85631b7430488630d961ab457081992c863d7c67492fd2dc61c0c1589238856f2b8442886dd038619dc30482c085631b2c2bc4251800a2f2c2218bac81431b2cb9c8017003e070c30486771502003c44f88a109ee083412880a1033200ac7af86dd10c6150c35680bf110609be417882916061c6a050c01f03865ce430486771502003c00b889f114213dc10682510d96163457086dd0c5255943b095ab0bb615b4050834505da24fa128c00f0c1219dc54084f72ab6218c00b86cb2e72166c2c885972d4252b405c961d0c5611c4ab288292ac61c6c158878e841b2d14250923313e1007e00b8ae10c1219dc54088510dba070c3d184fb24a201c400f92a70942387413781e901d733a4315401f90a219dc36e86091502005c27d91e90386494444f86cb0b1a2b8407594f504a247fc00f876106822b4a075c6090cee2a0400b84fb00321b7442887a32e72227c43186cb041a254c935930701d6151c37888630d9620a444140eb8dba218c4a988510cee1824540801709f647a40e192510f461b2c2c697391142003c57087110a7a0da425f83ed2c3203ac514893e852b227c574425190a2070c36e86770c12127434783ee84171b2c41782a109b21cf20f6cbd51ad904ce62f8133000a1d520aec005158d03ae0118ae10d961d8400b867703d218ac23888290e360b94175815929aa0bc427495f680472b843658761002e070c33b82e505d603ac0f6865900465c9c19e815d12ad008e0138023003e1b2c33b8159045e07a4178820d0c5215ac4a941ed803e070caac84a9045e057607e8a6f00b6285a07ec005144503ae12586cb10a2227c45095590ee2493c1a2815502ba02cc2718cef041629c40028a1e804b29240028a12803f2b843658761004a0b94a218869002e1b2c00f94350065007e152802515c21b2c3b08017038619dc00f84bd01fa5ce413b96e30c521b6c0f68f631086094417680eb1c5e30e451d4251803e09dc3b88e89136a03d45198a3511122902012d44310d2005c365802504a209341558883068a20bc38d80fd2e721c4c2f288ae84b32bbc64b42518d962b843b082eb004a094203ac07507a909460ac8344816728c40028a0e804b510c4348017067a1fd49f087ff138200cc012820712ad00ce12693fe804b10f41e489c4802f009400b84f10e161c34384870f2b86247c30486770386535497640258c1219dc0e18033002f009400b80b31b9608ea059c25910a61c3400781c30cee182436f866309f202cc434809509360a5a059c00f0386182433b88530dbe198c27c8017014202cc57088130e164bf41b4825103e909660128017067d09461e4831c8167005c01281c310a602cc1a286090cee204c13786df12ad02ce00b802501660cfa105c7d70fa6443c89d8281208902ce12883d1002e0094429870f0e1a003c0e186770c120d1444f82590cc613e405989a319ce12a2059c00f0386182433b8853004a09441e88017068a096433184f90e1e1c34316802b04161c3c386800f0386182433b88530cc613e40158025002e0d1457086cb0ec21bfc3ff829505d602cca338881056d0a56012800f0cee1b2c16e926b076607a4ab242598cae1fd43fd875a84a3005c01288530e1a1c2c37f800f038619dc30483ed084e1a7c9b6833f0c5a15c44e240f19cb6023e57c8ce0802f2b8436587610e1e1c3401286770c12214c384800f002e18acab281591102023c32b84f902ca04941d9802b012a03c41a0926b05d503c63658609067a17f472d83e919c212bc2218b98811f08cc0e18a810cc622bc34d9288805b118c22584571791005e0cc8ae10d961d8401287090dfe003c3048017067a09442728e2b2dc62204016808f085a33dc76f82c71ded) (q (ReplayFast.packedGroup 6 0x15da0a7c265029e1b84225414f829e226c067414f803e0be46aa814f019e218c36680e5049203ac1788204829f033c24f9569112e053a28cc66f166910468b7911f0606451a1e2d17322460c0c8a44265819e007c1328d5508221b3444b889b114214641e244e78f121a7c5f984e6878b033c43186cd04924ac40a782f1040a0374290822b0d520f12290c7390492193c0e2825d28b620f2102c6df0f9649ac00c8011040a1ab432a83d485e3308428a414f8e72039406782490dbe081c22985470736483c3a982f10c12088c0a786630c3e15da28cc5192d3e1c4c9a587890caa139a28cc6572b0a2f8228ac143029a03c2225c01f1161104600f823111610f1607280eb02ca15e2132c0cf0bb6043c29d8d33286e197c449889b04561a6413242f98a76176ca1b80cf0d9a218c3308265840a15d2092c7270eed045e4e2843d0936517a085c34f262a1292067c01f046222ba051c7090a7a112a00fc01f019e17cc132833d01ca059c11682310e361f54124810b01461584455849f0591042e13280e5067a1cf490e80f1003e033c2f98167045a08c439d84c30e361b7c26780910a4214642e987a7024a0aa408b86930d5e08dc28a88192c320be43cc8629078a001402d810b08aa35aa1e2c47b082218bc37289a7135226443b48af10c32301217cc89b1c3a21fc52b83c5099a449485482f922c9145612488ab0e82145444d8357072621fc44483c5977a2ca45c083c51791049606785f304ca0cf439e84cf0ba6007c118871b0faa09242b0889b1155007e2f9826501ca2a84067833d02ce1c6c39e82490dbe1b3409283b3038a1a8429e921d2546220c2e989e509ca1d4400f42658a621edc2f980cf0e361b3432d826504de3eaa3dbc6cd0be6196c2bb826f22fe220a06ec0dd040a5702298c2310a6222aa38dc04d008e059a298c0cf0a62144441145318a6203743db87a12d3e228c38d40cf910e033a298c65b2a45042e002805b1b59033e083810b04921cf402a802b038a14c436489e501ca0cf436686c50d2e1a4c90e8839045a210407888ab019e588c24f88b4819f039419e80f111561cf42f986df0e121e24155922710024dd428b8899111236ac0678be4911300142668a57224a46348c5887d14a514c62988887067a144c39e80e50d4e14f490e80f12c46089445a48878be6196c44345318be609240858531020e00ac02a8576910f050c2bb471b8e3621fe002886b80b636aa420c3a5107e080a2bac6df2862092401585310ae90fae1f588aa8aeb01542ba4839873e0e4c101482398621c6e515871b17c90e56411938e83431b24a5a85e70a7650dca5b86db07b60e540d09538902f127c14b42bb857651d217ac2bb11e9023e17a808e8eb31d6404740338066023a156c2bb055912ce259808e86c30d8404744238846023a2d6c5ad011d1f5e63d808e8b5316a404745138a26023a3c0c781011d0a5e14b808e83df0aec0f747d5981e023a0eec2bb03b91f1e591808e8f770aeca3844a78576129a134c2bb04d11e9641c808e8a8f151c04747a398ee023a230c461011d1d1e3a3808e8f3b318c04747838576256a3bec2bb130d1d9e15d93f48ebf558c04742c98592023a220c441011d139e15d84e68ba7174c0474755857648f239ed73b011d1cb615d8d708e470aec67f471b85765a42172c2e5011d1c4e15d94a48e1f56fc047470d85764f4237bd4fd011d036e06d808e8de30aec45646d5857626c234fc2bb28e51a6e15d93348d23529c047468785764ec2341c2bb1df51a0615d92188cb70aec6164659857647ea12ec25d011d0b7e16f808e85c30b8404740e781ce023a16dc2db011d0b7616e808e85570aac047465785762e8206fc0df011d099615d82648c5b0aec920434185760d0219ec33d011d097e12f808e85530aa4047462b8daa21240da91c1248518a60e592ec8c4b415c176c2ed011d0396072808e8c0716bc4cf863f0fa91806325865f0cba278a2fec789079506860d0877c80670684019436183420d8224bc1a1092d06be0d081ae8b5b0684a3345a98342307a2cac1a128c50a5e0d082968b2306845ce458f83422a0a2c6c1a1129503e60d080f88ae3068437b45678342238a2b0c1a11519151e0d0887e877f06841df41d983420762223c1a1088d15160d087828a6f0684420427f834209fa02cc1a100b114c60d088be8a2b068481f446b834211aa274c1a124fd04260d0810889cb0684a7741c58342071226fc1a12c91131e0d0905c897f0684ae144bd834254aa257c1a12b2112b60d0926e89530684aca448983425382238c1a12a29036e0d080da88cb0684821444b83424daa21cc1a1134510ce0d093be885b068494c442783424aa2207c1a125550fde0d0929087d7068443543e9834223c21edc1a123ed0f560d089f087a306848fc43cb83421c6a015c1a100550e560d085f30d921824aa5436985320a0c8304347981a1d7c5f7433f87ee353215ac0bd2a9a0ad2189c46508ae2f9a184c1a10cb6195403689a3202200aa178ccdd254e517a175cab1192d0ba67a7896f1d7d0b4e1708c2c808b0114abf42cb90a2092c12784a103960fc207ec0fd14e90b0617282cb011d0ade37f9458856325744b2811d1a1e0a56b55821c84df1a5ca1e420d9a4207d60028bb483a32f0c5e9900f18250686513800514f1) (ReplayFast.packedGroup 6 0x1df405d81132c4608941b0409980f62f94452807b1b6a01ec621809900f6228c6db81f90a76178c24c885915f65acc4878469140a1f1c44587a72c39026603d8be51b2e026411a8115030e01ec4518db715f6310c58980cb03f203ec24c8191293d061e33d807b0bc6228c1268f8f1836078c0f380931b4a0d8cb4484d5208e477c223880b2b91045611a867b013201ec30881151f1e4fa460d81f12856024c37f8c9704ee2bec6218d9717ca4d04b4480cb01f641241b49050822b01ec6cb807b114636dc03d8afb00f6310c08a807b17ca126407d807b01963354483897b0ed2363c2e084c52d721ae208ac8a500f636d204cc7fb013217f408a8f930f0104562f181150fda168a08ac7ed09de194432e865f0c9602642fe878105da013c230807b0bc61b643478d97162604546c784c51b4904568bb91af05f644ca04cc8a500f6178c07680990e1a1bc43be84f72d12037457e84691579026604c85e3049a045402387ed23be07040ef411581da01ec2f180dd15f5042608a8ae481bb0374084411588ce2bf2084c16b0a060d0204cc5e30176045403893532c463e4c9c587350db20934b168099140e139c01992230e961a843768570813319e425f85f31d3901ee2f186d9049a09ac03d80bb0132042408a938b1f2601c403693530f4209743fd87ed0f02488c35081870cf2537428b84bf2c763a7411a880b2db1061e03d80990212178c05d826b04ba1fb491186a1022a01c49a987a11f261fec3c087352c4601b4451863101ea001436c8a0700661d34549867b16922bbc203818684bb01ec05d826b013204249c58f8f0bc6045403893530f423e4c12e83490f010ef60028c13158e27ac5bb4349800a2bbc0ae8aff2c422fda12ec5e300f602ec135809902124e2c7c7811500e24d4c3d09519000a0b6c5c7800509c6057457f85c117ed026604c853b078504264528005021230440a4c45b17690426135807b114602640a483bd08ba0cf437688a505da1cd405d85e30db2093412e8f590eea4b84084962309ea52dc307866308ca0d2222ec07b01761e841de81491eb10ef603d85e3077a1a6c0a68800877b228c135863100f603d415286910f4e08cc5a4864f2ba6242c49586fb06350b3657781ff880e2cd20c3c005166a12dc310864e829301ec0868099017609ac126876f0f42588c0a4833d0ede19e44518f8f29ba1ccc25f876b030e0154176418786c217c425541678fda566204cc07b04d64e5c05d80050bc60264362853b0ae6013c0a19519155e587428f87ed136a2e3a04cc07b04d602ec0a1925880f7229459e845f000a228c60982cd04d60ef432b84ef000a178c5bb8bf717de11745638233114609ac31888a514560014166865709de2ddc1de84f70bc61b641268b350df64a142248bc317a60aa422d8bb50e2602640818101000a2cd42248bd3250a2f0c5f781b317ee11745638859144a288432e865f0db21c4c08e89912bea4b4498e87af0f6207fc422807b02ce300203dc6bd030e265c465882713ee01ec460930510361e5a0c3c4c50ce21af479c8619030e573a389c3530ca2257425b83f30c011bee002832386462e3a0b3c4272866216c0b3434186823f7222ec3290df50b36135865709de13dc32880050bc609349f686c50a76144c3e383c30ae61e2411a82b9155e16b4073845d087212247ae843527360b345da46fb81f6170485243bd8bc60ef493586998fea16821dec7f50cae197c325865d0db21944347833d063e229413585e3114616841a4869908e610ac30083f3077a2f8a34cc34907de0fcc5f18631077b28ac00284b7158e257408e8991263a190c6698b7686930014255819d1826304465883490779195e45185e304d622942d187a7000a0a943188a2b18262ddc42c95f511162574500892b2b962b1c1198b3515c62e3a327c00516ed18c6241848516f109ae452822f167a09ac317c44903d909ae0028b3504d60c5e2038b8e84d700144518c1310b208c459a8ac706520f9c5e192a701ea126c0e58485054a12dc4ae892913220c5c98e826b10860fbc30f83f080b3131c41a805882633f7c096901481bb0374098461f88360d4c20c42eb85d6290a2fed057055a03bc0278a968be708d42edc82d2db1174e83b9023230e5a948c2434d80b62e021a5d24902da0d2c1a6800b0df60a9a037c0b100de00aa2bac439087d140e281891902d50fd600283f51785151e4358be48a63384470986ac8a433eec7dc86ac8a2b191c565450392322c7a273c7490bf9129e6a5805b1779101657b805b15790bae1b6840505d5027e0358b61013d01ae032806a88df016c5f2446d823a269c4858985222a18c4986444ba2e241b48768743223910060f3823e87e3126c1f843bf8dbe18a21c8c5090a0640921a0c12d024e3f3a06ec12b01b904c6827813502610be67f88fe9072240b2178c2f11b3616ec57b42f18b9e16dc57a42b7800a1002132c19900550816136969682a719bc97c414f81ea0382091c5631651041e237800508d9037648c904f024641ba067cd6b000a2f4200fc0cf1136037413286e1003e041c34d84e70d9a22c2083c0dd019e226c083801f04920d0428a80f119ba129c1df82b6820f057c0a980f081bb033c072814f05b6081412e889b049203740e285151775037608380dc840b053c072921d02ca))) (q (ReplayFast.packedGroup 6 0x1b1436c82db1b922cfc90281e72a6e214c1e541e7883204548058fff0606408a028c3c30a7a17bc36292e9026608bc02c87c7024202f41269645057232c41ad83530c3e0784093803985da08bc02c836d0a921f3c3fa811520563f447f89029007201420f0c5ef0cf212fcb8b41df849a1c24388888e824f0484093800516d906be45281af08be28aa0d7c8a5034b2f942348db4830f06145ac417981e21d9c1604167901a5142099c13302ce04843628235013205e40c3842323b20b040d7876113c905e62f786c525d214ec2f78167013205e42f7853b296e1b143dc87f523b215e416087bb0e7627940d28268835f059c2f7853b296e1b143e3818723b20b04b0e873b13ca1ee40d2c5db0795068e57f8d8e830f14ec2f787c70fea58720b3c5ef0cf2478c27781670a5e4e5c1dc4179adf64fb204fc53b0d8a027a099c179114a04cc6da4179914a2cf4099c8a3026600143188825027f304c5858b7717fa21640124133914636dc6ce8c4317ca21640fc93330c86272a041c059010608c45778859000a2b1c19983e7178611245e980bb800a0d4c24d92a7086e03d4152807b090a27d45fe4083846a117c07286c52a36193c0d98859000a4ccc5fe4059914a012402c8083176e117c5d5408380b20124452831280b3001402488a508d2118c6914049835e1b142f788a50dee0bac20d88a300b215dc97482ed063e020c05d8bb5000a01245a38d191a4a133c2c48d148107020c0bc87370afa4312041d0b7071a06a40bb945080b322940d7841b00b2020c26781a9107642dc5da8049907606a40028a8b2a5e012205dc0bb000a2ae2041c1af0dee04fc09981a514ba2ab40418abe827f06bc37b80a500b2229420d82eb000a049c0d1867309b208d409f818718c106960d786f716da04ce0d786f7014a0164452841b05d640a4099867309b208d409f8b7b1722116c5c0413f9c5a1b6407387c701fa071449a90271fe2078414182dd0fea3ffc410814504e60f8c7f34133835220ec17c965b20590166451813f0bde1b142b986a923b209bc073841b035e1bdc452824703be0c7c16e87f500b206a441d81a3216e00145d68ab917622ee42c48b2480b3029420d8c191ce6069417f8177276a10fc13b8ac90266054427181e7017601642da8bdc83bf228c2f786c50ae614f48ec81af0dee229440081df035239cc9da87cc848f228c2f786c50ae61a848ec81af0dee229436c81df034a06a40b98673152a24d20efc41b183220ec0d190b7000a2eb455c8bb117722c940e0c3290b1104fe2f786c50ae614f435091d908360bac0d786f701fa229436c88a30cf2019c11a87fb0eda1fb43b584bf0382306471e82ff0afa4b9c09f8ac90266054405d812300fa207a09fc41b137609d420d82eb0db2077c00280bb03ce319409f8d0483cf00142338db91a8d077e549911b21d645841bb93e28383106c17586d9035220ec85b8ac923ae319413a827d242254bc09f8005174d06be36285ef243a06bc3e3879d0aee15cc8ec8aab009a2b5429e880104ce228c54341afa43a0aec2bb41a385d620ec052952f024e40b206ad12920c2425c893912b01aa44b2093c9f3148d019e295852725ce1974033411587be133409341099e2e21f478f40e98d461a841238520816b15cc08480b5009e03a2084c70d078501665ec84671b21012620d82eb219642dc18c8baa8043026403d85e30db2093430486c30ce62294117811508b200849a980490212072c7b88663088e2134150825b05c60bfc15c92a7034606bc02c922728a614e40bc8f8f05d60f3c5f280bb0382345c06590788383119c0e08c9883472acc39d8e728213228c03d88a50132178c3618049017600849a98673022a116411786090db2471c20b94550212044ca3f96230446089402c866308761ef442a41098b461fd406040bb82122af202cc59d0b46089465840498bc600849a986730d86026408a8459045e182403d88a30db209340d181df0176044ca3f96230446089421384c7095201643318cb1069e3064416944f073647442ca946b09ae012457d81e71626138a0f3cb811916323459d83df250d077e2f188a30b461ef43cc92a703bd068e2f186730d8609341bd88350336068c73985950e7606bc2d141df822a178c11786c30c1201ec45186d9049a077c3c187f50f3206bc103825f08320f6c7648afb01820f7c093ca4f16b10306060906b2142049c8b341df8ce6182436c85a31186088c3318a150226131a0d7c7830fea0bb2010c6730d86026408a84590bc608bc452807b049a197c32e84f709de13d401086a70f1a165c2a1926b26964a9c215827b035e109ca8e837b079506be40391c7082e06bc5c68baa835f0dd41c68c3903822e040c3c4671931008627a84ef09ee197432f86730d86026408a84590bc608bc452860900f6228c36c824d0042061c103842f0d5a08ac3c583db0cb221c421a859b0542305416d9227014a0fc420c840f238e096c0d7838d02f2174c0e08c9b092a31aa0e0cb130df906be6928c61293234120c3c2b90f961e2ca4085a0804313bc27b865f013204542f1822f0d86229433986090db209340088021017655942c881df05c63f54217869f16ea1e0208ac5e30d86093429d8573296a52dc26d8115035e1e2c1ed82b30f8e0ae208ac5e30a7652dc126920126a6) (q (ReplayFast.packedGroup 6 0x24ec20c80a5022a048a01cc7d70091004e009803902420e1a033c0ff17f900e600981210d8a17bc00a85732c0a196c156402d8002009e15f82c71eb5005629f870d02f1004e4528133045e01643e3867900a204842f786d900ea1fec0098015254e072c033802d004e0b841f9803880cf18241ff84cf00cd009e09980150396014495385ef0cf21f1c03a87fb00261fd418f88a5045e016409086d9005a0b8428f8039017e029c033809d09a2009c38c8837034e0eb2053c6510c1a26fc29383ad09a220da04ec1cb23c60484314806709a2029c04e83d504ee00ac239820302fe03040028aef096e2cd44b0807d23e5030664b84e319de36740608581060e0904587829b213d03062718cef1b3a16041208fd90536426a053d483014e0eb44268836817f072c12783c9079e158449183d4807303f401c8649074e13441aa94d6807326fca4196151e2a1804297402d8bde1b641e1857715421a8429e926b017a0b9c9af8357109a0e844f140158bde19e43e380750ff6004c3fa88a5026608bc02c805123c6048420c81150072006c00e84f3078e149c75a84cf09a2520c3248aab002a353464b87151b39005645185ef114a15240028be301aa2cd40418a5280270054009802c807304cc451822f083201d43fd87f500b21f1c02891e30cf204842f7809d0a5614bc268865f09e203f41ea802b044212941ac83d105ba0b6c01c8adb023e0014577807d166901d64528133045e01643e3867900a2048436285ef0db2108c3eb80bf2b3e1dac3b68075044203ac9538419022a066c06081d906b60f4416f84b3074e20b4a41809d0322048e85090150256459a075c6d9114a17bc3628133114608bc02886790f8e016421187d7017e567c3b580750eda071425280eb2e6611ac933853d09d103ae36c86c5045e19e43eb8075094a088407583d30792048c15c878b0f1a467c0ef86ad05be26fc1d6412385822b5c41c80a7005503ae36c86c5045e19e43eb8075094a071407581230f222134447883727ca182c16f81ab04ba07b48b08425228506ae11e80050599048e0e281c707da00ac0d38357014e192444782df15ad03ae13b83e507b213cca4186630c1a4f9203ac1c50ac233741ea86a50d52029c2b9969b0a46069c70a827500ea0f8442693e4817f04cc21187c7114a228c11780590fae071402886790bde1fb4075934b0ac233741ea87cb0d525c5c03482c12d36069c0d581af048e02fc70d8269148a2c6c0c28122835f09740f691650842450a0d5c39304ba07b40d59145083e45020d5c421084a458a075c1c523c619e411781210d8a1b6411080eb005649d4b8b8069035e1f343c487870002066c95381aa835f048436c87510cc6066c95387cb000206ae12d8e93060a3c020cdc419022a53ea075c01b0c1e02743c38ceb0a5d0186091807f03562f62028c1af0f8e04cc112821f0446228c11781210bde1b6402c806100a2039c07582e10a3e1bb43fa87fb04f6049c13786091b920f3413e80b304d6165408984890336131c1019315072e0454401902284fb33bc13e8ff320660ace141900084fb0c441858ffa84f7566454c852e84df03ac3fd87f5026604842f7822f035e018402880e70a3e0b8402c8225043e0964137814503c2138a137c8a30d8a229406b951325fe1c1c21b83590b2909ae099826b0b6a068a135c8a5045e2d9c0ed8c8e83c304cc452822f034616d45b38d9d03b7228c0028be301062cba075c133114a08bc0758127024206bc21185ef00c201440738225043e1b140f090352062405c5498005064a322c64c81db0b6a21f4647903923b212249cd41e18bde1b140998225035e228c117806100a2048421180eb024e078437680e7018a01643e3821f044603d436c8267203a04dc1358219126a30543c39233235a159c8068021151109ae470876902662294117826917ca2c6c5ac8db510fa4af2134c8a3090a2f8a133c1210323064454941e181ce183c7128e3100de0bdc70f40eb8dda048409981af084617bc451822f00c2014402c8225043e1b1436c80eb03c22cfc294856b0d5a09a40c882671c490646002819084d329145498f4a83c30484099821f044a06bc45288a3045e01642f78061084603ac02880e703c201bc5288269201a079c1358005192e01f42b1426b948a2f9488e828b15dd09a645285ef0266228c1178225035e0184090821f00b2108c07586a72d3601440f080e700de29443e386ed2e2e1fb435185ad014e210c12e88110ed616a43bd92ff106e13f42a487cf0dc240341e083c508221c943cf89d1131a17441338be516862f8a133c005192e01f45ac425d8242096e549832503b5078609081e10ede5912123c4b5047b153c5f241e7853a12d47a041e1835e17bc45281210266087c11288a3045e0164030842301d61a8c376822310ea204496f964481d71f1c36284af01d621c4439964503c103ae3e3843d087622d4155824680c34da40304051835e0f0c29e85ef154204cc11780590f8e089410f81210d8a014412481e70cf208f40758cb1116a091e1ad81e0847b1fec59f852e81d706bc1e1853d0f8e0ae407541e7835e04cc1178059044a014412f83c30d4217bc2bb821f04461b6409389e50ce608f449a8cb103ce03ac6108c1483cf0f0c2f78673026608bc02c825f049214f43508aa10242) (ReplayFast.packedGroup 6 0x1a4c441860900ba3764601812f1cf200f405581511eb504be097855b10fa3eba097c87d1d010176004805d09fa010c09780c30d461a4c00488830006010c27e805d025e21f45fc803d01560ba40a8c163240d04be7d78e8100761024393855b007a07ec17482db000101763518693110601740a88043025e0b6474041518c12300c22f8bde80bb1a8c349888303360174097c04305b2030e72786171cd90176304800508d2369a004c12f008e18b4306860900121ce441e40098012030c02e869302ce04bc02382490d46182430780f11106058404d809300560aa40a88a932a5e066e76b82111d0105863288647025e58bc293816126f104be09786470ca21d5429641678c123afc72e82e91ec20e3c1088bb2825f191c328852d06e214a402e80c3001213f435186090d2603c44418167033604bc0a8952e825f3b5c7258faf1d023f1c108812e8337183439a80330ed60af20c8c7ef0ed62b5a061c6510c8e030c0c3c52d0a5205f63fe81650689030e32886472c5e149c0b180c302fa08fa061c0470d461a4c554888300121a9434182db0ca2191cb17852704921a843078653012600ac061871f044e2274129417d8bea0d12004c6510c8e00240be94e505c21a0c296417d809a1944323963b0ca2191cb17852702ae000c076800104923f4ca028167280a05e4106838f0111059e35186931106182475f8f5b2d8a0ba40b3417985e63ada0b3cf61071e34d2001c6a10d2615ec0b380030bd617b41a18c7d0059000e3508693000615ea092c30f00b61fda001c1670bd217ac2f6854909fa0924351860f0caa1a4c02685ad02f2024c00191ef2c32220c458400384760b7c00082e10d4a1a8c304860f0ca2194c32a86930c8e51b41d2839903d2220c21f803500063d4471a81e71efd000e3938002806b3d6c7c481e71c85000e3bf812513922734924922b0992000c01a82a7084a38a2092c77f024a1e7cb628ab5061e101402d8337170105e60b385e90bda08fa0b3c6a10d2615ca0aec1f5168d0526609805b1c0904fe09985d902ee0e341064139875a43241064133875e42dc1064131ad860fa2095c50b0722463a093c127066216ec5fd412786622b0a091cf89051a3c5a07cd15b0586444a075c1f51755037606e82c70586442206ed0e305ae454a06bc1f902fa507206ac66f23e25742060c5350b56120c082846d043a563c32095e0817f212447340bb8ede182433a90471026213407c84bf183502d62678e3d2996189c414853d0795029e3599676814716c4ad094bc813b1594953408b8cda23ca041c701014501ee2dd832c80eb06d4144406f86e6236a033c2cb0d010186125806e80b309342734051849e203c1e540498db614da012c8670e45006608287b5004900569a093a109c21c0415a4013914a28ac317800500922ddc00984851446005444280110db20144209835304662b1c22f87a301f604fc2f1807b00b2006435186a70d5621cc30084a90b3a097c3fa82c0803315d421f801919ca1aa4b0e87f501e1016634b8a9e80a300145c7804916ee2f0c0ce8388809308bc009401580920052009c8a5167a004c024c0050291004e0028b35002a18bc00982310092005442c8005152602ea009c005002a193c0d9848510b24ccc5fe85e300f60c8c002844903da004c4ae8317096d004e442811d1cbe574c96887a701ea07dc00985a08093005442c80050092193c5e183fd01160f9a024c231002a21640028bc3158e0ca41f34015914a28aa009c6a718e9004600a801100262bea01cc2311885004e00a8be5114a28ac2348013002a08c462181b301ca0ee46ce8039114a4e045154039802a228c6db4015914a28ac22f801102ba228c5f18013114a08c432781b30d8a0394a8d800514564e045fe401380260014008801504662b1a00acb49002700444ff8b58802304cc1178013024e22945158049007200140288011002a004c09988a3045e04842f780a517c6076c0418fe30b6a2caa024c0390022014400a800500cd00e60088051002a004c099822f0bde016401c8127013a3f8a01cc0510022005400981e0802b17bc29d86988023004c0288133114a228c11786c50bde004400a87c70846071401c805900c2081c9a5843100ea012431b920080eb037417640498072005445285ef0d8a228c099822f00a2004c3e386ed00c20aac9538423002207140248c1515121f343a9819b0acd01269a582ab254e081c11786c50db201d4350856b0e9a012405a8a8b000a35340c38607034619a45ac8db71b3a13b43154049952a39cc1e5880b105a481402484fa80eb15cc21786092cc101863e5926b27da15e40628061000a02d2030c061016a01d405340b597ca068c59a8c1303822ff2053c0051b3a001405a8db70f6a029a05ac00511be04e405a85b516a502d646f96d10345029e4c096cd0345027607f8d9c80eb001404e845500e9027607f8d6680eb03fc5b34059826608bc00981210149012630486c50db2006c17f816724ba306201cc015114a17bc099822f00a2004c09082c10dda0164052812704be05ac01c92a7009204c41cf83a106c6035c0f040498db2091c7ed8fdd201238941828ffd10420f8a01cc419022a04c200ac5ef0266229411780510026208c9538048802304cc11781210d8a17bc0088039002a02d40bc40498242))))) (q (q (q (ReplayFast.packedGroup 6 0x3ebc0218e80805739940218f7e804f1944323852702a214b2012c02d05b20024005839f074a0e640158025004e00dc01d92290001009639a8024806f0024005839f1f120e647b98f17076a194c32a83ed1f72048c639402d8012002c1d286a30d26220c015802707320e7c32986551d0239847328e79007621f4000922907da39541da8d5e8057009c0158e7905a23972015c2cf008d009e00186510c8e009c01680ed00ba055c36a852c804f000c328864729ca14b4293815701dd002e00486a50d46194432a864700160e6c1d08027005614b48f7803700fa5394000843f1e8e3d0c402842516a100de01b8027007e3974023c2d91eb500fe3238651005614a429687fd006e05941a1403b858e0b1473c40378012002c1d08655005647bc013839b06da1a94351803700fa45fc000843f1e8e3afc7a18e25100a10945a78b39000a0fec02c806e806f002400583a10caa00ac8f78027000600dc16d8f471d7e3d3c7ad8e5d100a156c1088b2c806f1a94004800b0742195401591ef0c8e1944294802707361a8c000843f006e05949bc40379e8e3afc7a18e5d100a10941088b268057002c39c872d004e002400583a107360db400184fd0056000416d807d1e8e3afc7a78f431eb6397410880370ab610245c28bdb12e2101c477818e805713f4004800b004e011c1d0839b10320db400182490d4a1a8c3028245054a10fc015917f1fa63d1c75f8e0f1e9e3d0c7ad8e9302de00fc25c84250e4e02bcb2e8925127248ac45c879b06a2132c264806300be0edc40486150c261534990820f011100ae35186a5054a10fc1b684fd01e200ec7308e651c1a393c7368e79084a00fc0448005041e35942a9854d0056057c55d402b8c1200146b480790c0a183c47f8b4f28ee024c470802b10f602a41dd403b8d4a1a8c152843f06da02b401d8ecb1f523dfc7b58211006e1dfc21282a717922dfc492840704a900ee35286a3054a10fc1b6803b008604bc7688f891ee61094044cbc916fe101c1fd818f00b30d2c475404380761c9c2ad81fb0811009e004800b07420e6c12486a50d46183c18f804300b2000421f80891fa6009c04881290a4a002400083a10736000c0a384251ed63dcc74b8f6d1eca154c09684b515e5051e004831f0d461a941cd843f0742000c0a384b51efe3e04a7d8f890aa62bb20a3cc79064a2baa061c6510ca61954323842505e63aac0618a1a825309247e9812905e63aaa094c12905e63a5a094c6510ca61954323842501860bcc50d40c3896a0a7c63c40898d461a94004800b0736016421f8001008600f41d086090ca619547308e651c9e109425a8d69179231e40c28161053e2d3c1f68e7501263ab202cc043001200f400583a10e7201f47328e4f1cf239b401f84fd0c1a194432382d10e4e02242938e7100b2154c73e84c9055e5952044c4b50a4a39d43ef829f15362e042fc85f51926016c11d4043801200f400583a10d4a1a8c35086550d2647bc021807d1cca393c0b1853080871a8c352800900160e6c21f8001074219548f7803d0d421a4c0218e611cca393c2988425053a074c59c404d9e123d94143842502aa2b3a021c0090016191c328852d0a520e8432a91ef00020afc124873903224de4124860f0ca2195406d8147158a01da005c00b0112030c021800b00fa00047b08009057e3f1c35186931106097c76b804d0006092432886550c8e04a429685291c9606440ad839323de3e440b1c29d03a612d459d415b80021a94351860f087e3de421282f31d6e018478f8287116e055663c8339190504a60618043001601f40008f6104923f4c0bc40c38016000c328864729ca0b84296815501dd010e02182e90d461824349888302ce3d6a021c00b00fa0004026800904921a8c32886930c8e010c15f825f11063ea443e80c305e63a8c7e985290c1e19443238fd300c214b471a8f11032205a2044c15b00bb092430786510c8e14a429386f10121010e005807d00020134004800304921a8c34982bf04be017444180430c2e21f406181291fa60222094c60f0ca2191c29685291c3206440b181291d0a018475d8169850e3e8464c4163916e2bf419a8b1c8187183c32886470122056c294407d80063bfa02ec00b009a002412486090c1e0b7c12f807d01222c5402e80c30a4a17d40b18069046e2a1403486a30d26220c306860f0ca622ac44e81f107560f6411d881706d5058e32886530fe603463ad8ad681871a8c350860d0ca2191c29384bf0fda1e3a048c09101b501f630486510c8e14b4294819100ba056c58a405d80ba0ccc19b8da280bb324419c8cb28017002427e805d018605b45b7817d02d205f41b68609007a00bc75f8f4f24da08444b8897517be058c47788dd179e064c0ca84450016034403e8b8882fb3a0401e8f6082db191c328805d030d05a630486930d46220c73c816790fa300c0028da681870024323865100ba14b429480c302fa0ba2061c31f018600f47404163883a18245ef836d1cba3d8475f8f4f24da00dc4b5897102da23bc1be81951e860e4c1a98f4707fa2efa0b0c03d1cca0a7c1428e7502d23952061c2e9007a030a02ec00900061a8c304869311060174002819b025e21f46d38d9901861a8c34988830c1200146d3803d05d2032c055816315f904be73c82111da1017600480030d46) (q (ReplayFast.packedGroup 6 0x4be0028bea804b001458d8a2b2a5e471c18c8417004a06a438e412d91922e2201ec38d007904ae1e88437040e12aa094c3f50a8d049e0f4823e805700ac7fb8127172a3fc2093c29b21e104963858703085a4ac2091c64d2759042611390b281f33aa411a40f186be1b1c36c86090ce6514c90282f5105e214c01940ef92922f92076c15f09c503a63508f3c81b311ec002805b094e36bc24580ce81a3034481891a10a124692068c0d1205e142c8d140d18a0a052a061d023231204ac12840b5905220bc1e540af815e46643e99190815f1f743e8919480573fdc14c802a815b2e3c4da81f121a902ae2cc8a631ad502a62f580938cea02d4267876b2bdd01f63708729000a2f0c39f83f515d201f42e7833912b2068a03ec2070dc222bc24f8ae911620fd433e807d0126021c23e80b881271b2cb9486f927cd01f6370872908fa0ce400284b7017225940438d0f099e2e9201ac03514b6016c03e4091833e0992044c3f517c9021e51c8c0080fb09b45de40779b2e00145fb406f80de431c1c590f680df0de41bb90b880d3049c00282f080c735b42478db680c320bc41480170795017e6498005171501761c58283217d010606586bf10563ce4262897c807f010401f405995f636742dd8ae88033126400c405581f20b1c16b90e880a70dbc1d3820c809b28ac22f81a4808f105409f83210419010e8a8919d061a42ba016c02d080901060209131050240ca020c29b056500fe88390d9051e3fca01bc19d006d00f61d4820c80770fd419f8c96806f151c11d4035869a324a016d6570b9656da015c28d05463fb2012c0eb02ba07d468d88151a09002e4c2858a801305641a1400383a62cd2000c00b0006196c004802d07420e4c00180250c124d0412486a50d461a84349802b0bd657c428996c705be000421f803710fa3edc7bc8425157604d409680471fa63ada015c003001200b41d08393004a18249a082490d4a1a8c015856d05be0394000843f2d8e00d401bcf731f62109455d8135025a390c7e98eae806b00d443e8fb6806b1f84548402b805a00241d0802b004a05f443e8f5b001200b41d0802b02fa009443e803d1cf100b690e80028057000c02a80090c12183c1cf81ac8013000c32d860926820024072802d047e00b40018609005652c432d800905be00049a0824901ca002c90e802510ee1cec35286a30a2a4c6c1cc823b087e00d4b6280370e9e2b5c3f68124805b000c304802b2962196c00482df00024d04124860f0b5a0394005921d004a21dc02a873b0d4a1a8c0088041005a14541cc843f006a5b14923803785de0422016c6a50c12183c32a81a7046a0eac01680610e9e08ac45d8ad6805b1a94351860d0c1e1944329865500ee08941f7843d06d500ae001865b00120b7c30493410492183c2d680e50e761a9432a80531fa601a404991e3004e08fc11a801100750026001802510ee1824004400b800618249a086a10d260b4c00540278ca2194c0684025804e00b401b80030a361824a58803f26821cec12486a50d461a8430686530caa1a4c012802b0002023c41e920f074a10fc8f78f1d15ae1dac3a783ed022a38b40268f46805b009c01f800300aa18249a082490d4a1a8c350860f0ca2194c32a8647008614bc016803700560ecc7e982df0b5a037c0008093089e10fc2c781151eca030c7a340378cb6000a016c0030cb6009c0018609107e194432380430a5e4d04124860f005601640488aaf0b5a0004049802d16ca004411f402d805a3d5c01b8f6e80b3000c304934100861a8434985788087009c3048003268217a42f6851d007e195402c83a500850166001803f0c1e33f40018609268217a42f6851d0caa010e8f7823e807f1824306949280772d74115402d805a1f7c3f18fb0805b3d4c3ee8f5a805718249a086a10d260b842bc40278d461a4c4418a2a804b0b7c16a4009a6821a84349800880175bccaf88344801315e4af885e91161000e27e86a50d46000c004836d00160e7c1d28399004a009c016802b007600fc7a78f432d8a010c2ad8e5d05be000421f84251ade321c08383fb0696253a021cd99000a2fe201fc4fd00060024005839f074a0e640128027005a00ac01d86a50d2600fc021829f053a0a1407481090e9e3c64023c87d1c95010e64b84fd00060024005839f074a0e640128027005a00ac25a803a807f13f4001800900160e7c1d28399004a009c016802b007600fc16f8001008632640028b9080870a7c14e84b51b3200dc7b58f6f1c52154c2928f6c807f12d46cc8c99053e0a7401f8e6d1f4e38d429280aa807f154c2ad8e711cea1494708403b9e8e3dfc7c88f6510fa00dc00082df1cca156c6cc8ca7000a0ccc06c40378d4a1a8c1528425087e54a46b7402d8012002c1d287b28057009c004800b07320e7c329865500560fb47ad8f89096a325c14f829d1f723ac4721402b804e00240058399073e3d6c7c48f73096a00ac0438f16805719443238e7b1d6a14b2013c009004a097c0058399074a0e7c00184fd04921a9435186530caa1a4c17082db000210fc4418027005a0fb40158f891ee639e478b8425076a350463480ab05161494721402d8ca2191c3a78ad70bf61fc41a281650a5100ae329865507da00ac016887d0076010c73080371ca900ee7b58f11006f10941da8d44805b) (ReplayFast.packedGroup 6 0x7b407e8c11113e2ba4a4d89b312ce01a403780730d2a1a840148bc3033a3332039c0050dc203f40d1889f00d201bc574949b135a276c03985112076043c32e8fb480e717243d3805e80df127c103886f0cc25c9429d8c9f0ca6183c30682610b2a10cc2c984dc80d31b8424f889f15d2526c4d389810b92081c43786dd17fa13b403486cd00de1ab429985830d9e1612037c6550ca608ac987826080d32ff444f8ae910de1b745fb86f5270e254c6004061800a30440d1806108ee227c57485c906560674ab640618dc2227c5a28ae90f4e1724a4d89ad13b6017e1938258803719443508f9500363d4a02dc6d7283a016c06b405d830a19ac36b86c125b2124c48380d70ed221e430e405b920e21e43b94055aa0622c2029cba9299d013e4d3804f15d217e40028c0701fa54348e486e51456021c359809317ed013e0028c0728ca2fdc37491c90dca16dc04386af03922ff2023c36d01fa1b2c22b872f23b61e9405a4043837619bc1fe8a9c80830614020403f845e114c30f8500807b2a8459f403b890e1a1425b4037aae2170c2e4812e806b1f043e184e4805b07e499789070c461da4b5b80278aaa084430d401d81da406a00dc2270b3d005e2a382388013006c16080bd0012005a00dc01d002e0b0400d87f500aa227c43492a3123a2c2c002811e803b005c16087f500aa02f444f8027000a111452c8bd701ba1ed43b1801d1799009e00b82c10fea015405e889f1ada11445228be901ba1ed43b18bdd003b5be49f68d3f009d006e4a28017817a0b040728017113e0d1200bc02725621a743518979003a006c00b82c1017a039c06f80e5068a00443fd81390266093c5c9823f03ca07cc53f85611b920d9c01f8a4500b602aa013c881003a006c00b82c1017a039c06f80e5023200443ff87f50ff657dc01a81290dbe06fc01b8cdd04564fb401386a5154e014c53f81f3007603f42059717005900ee36f883308264e7406c82732e2e00fc059403780221b3410f8b3f2a260504b47831d028a48d40138053006e4e74016841301b203440d1402d841a01bc0168a59007e0d9a01bcae100c21052013c80f004d00d608c8011017a039411f402b97ca00140ff402786d633a441883970261007616080bd02ba006c0088763003a1cbc2a3401d913e006c2528011002e02f4072801d074e104c11f401d913e006c16084a526da1fec3fa8017017a093c1aa83c907b20f742d68133110220c4afb84bd004e279c00e401b802e0b0405e80e50a9221dc20e956900360db4015822702321f3c008889f0fea08ec103810b138e27148e8803700861bcc4e78106805755a4419886901ce039445a8437052e10f435286a9040e03e401e81b927362a9a00ec4f90cc601cc3ad401b803a21a407e80bd01ce006c2ba835d082a02f400e820910d20b0421e80fd01ce006c2ba835d0056011c3668017017a007410488690c1e0394a6a86ad0ad64f9c160843d044e03f4073801b0aea0d74ab4969f045e056c239880f05820c7c41e88af0dfe1cc43fa84290076017402f8035096e259468791c9010d017e8969119061a425a02ec05f17fe42b4136805d21ad011e434801d041210f407e80bd01ce006c2ba835d2ad2203c366860f253e005c0728b11047e08d407c822500222284377856b15d21f248e38c19107a1cc40578042803b55a400e8128807b1bbc5c9402b895622845c9401d90d2081c08b4017817a039c03481290dbe007407e81ad24e658ac00b9569040e020c4e280612c8d005e094801d017a0b04034802b01ce06b493986770416037c07e81c52c561b7c072803d015224d400b808d0a8d005e33b820b01fa4ac40928047002e052a046ccfd1102227c52c815b056e03f405487ff0fea57dc0308415094a1004061403d803a04a405e80690056056c07381ad24e603942a388af000e01f422180ce805708bc939401d825201a405e80e701be007407e81c50b5a00ac11781a70432151427c920510a61062015c5ad01be039c0e2822f02b2069cab483a9024a08642a2826306c900760948069058202f4046801d01fa039409385ad02be037c07381c5256221943fd89792ad2039401e930b06ce0584115840107b200aa00ec833103204a40bf815100b604b409480bd01be039c0bf8069103220cc00e8129011a02f403485ad02be0e741d182c101ca1ffc3fa87fb110257dc2728161080213e409480bd01ce01a40ac81bf113e00ac91a8271172e2a9c4e284a5045505860a281410055057e29d84f702264e9a0a8cadd0a8d0236094817f02be2064419854702a22b7200ec01d143a016c464808c82bf4cfc9584129817a0394094823a82bb03941a2413fadee1f143a8849680d301a4094c011023302f40728345058101a60ba860f017a037c072813f0dba227c43197250ad208ec36e81730c1e006c08c831d0942049c11f81eb289e2ba40cb80690252056e07581f500b63472094c1290add04fe0ba8177138a05cc30780bd01ca08ec36f840102b60c742528127047e07ac4f1813f032e06641f2884d107a1cc4015836682b71b3405e80e502ee05d4307929f1102049c01e4159ae7e069a0abc3fd09020cba0aac819106605464648086829710b41f5403382960e4c4db825f0065052e0ce8546828f0194a448118826b1fcca17404f809e1a1a028c73100a1))) (q (ReplayFast.packedGroup 6 0x14c57484ef00422bec6388be501fa1824361823316b2011402b8d4d25b2124c4878071140a3c3c6db88a1145611540f6886f04fe07f44af808325be027c44d8433116a0dec15081cf078d027e1198c7123c204340a1814d098e18941d081150fb5020e4378899112e22d41bf40578b1a210c4288ca31b6d0116022805680e308cc5ac8d210306507423389091b6a23dc4508db7194618cc17592c080b3008457d82310a8d014e5f2805315ce2294515807108ce0164690407180a62b9c4518db7093222945158859002201dc36b802115f62f9404380d7145901664518db7114a28ac42c8be503f2008457d8c7101fa1b0cb5f8a0b1a9a119405d405397ca07e410a876f09de1b6c0108afb01fa014cac587bf18661a5435086a701ea227c51583d716b219f423a809b0eca3534294876d09260fdca1c889d0a2e1fec2348087094606f43ac830880a736dc5f28b871b6a12640fc876f09de008457d80fd266233c45ac81ed0cfa026c3b2852904b21dac25f84c300a6475c6a69439128606ec4ee808715c22d32029c0fd103202d4020c395010d0086010854701ed00860908be500422ba438b8059008202cc07f87ad11a601dc0298db70f922cdc46f89d700f604ec9108079018a1d7401e81a316c65b345ac8989045e243c5d18c42807b1b1433c85e90a5e42cc552803c80a72f940108ae9008202cc46980770f5a0164090871700a6310c03485e900e20d148bd407197ca008457480410166234c03b8053188601a445085e90cf208bc5ac80710e921d4c297852700f2130c267807b010e2384039c7690f5101c68ff969f0a9d01b63a48753077e14bc0a38ea680a72f940108ae9008202cc46980770f5a03fc369805902421c5c10a81f92cf20734a66811b13ae03144508a2b0d8a1bbc3f38ea52a6a21ea020c0590242008438b8ae917ca0104621805300ee032c66b8293198e50046db81ed1a9a23a445094f513c2452c51540538242010462180fb00b2008438b85d700a60d1485240538082310c07d805900422ba45f28121046a175c36280531b6e2284515846901fa1c5c03981a30a7607e4b1f83b9018a037c2d69401293e1154b0e806d00e2238424981ed112e48143b48d4d0aba021c0c58d2080a7014c06292e880e7175c3628c430242478cacc8f932c7e012c6db8053018a566a020c05900422ba409080fd045e2d640398db70f5601042eb800923c65664031c21f0105002629d85d70242068c04f807f1c7241040b588a901f2002461083f88083008457480731b6e1eac5f2822f16b20164090871700ee032c03181a300822da404388df11d21b0c4c889e1206e3c3c61581ed1a9a36d41038869138e126c21d81cb254e2cfc078843c80c72f9403b80cb00422ba40398db70f56016409080fd0cf2177427786eb115202646eb8225043e088c7389083210e12c44348062813313bc2ee867923ba477c27f86a10a821f143a887490ace2354022893280e7016409080210e2e2ba45f280690bba026403b86bf019601cc8ee91df114214cc3d38a2b12be25fa039c71700d2026427785dd0cf2375c039895f2109026627785dd0cf21b1429d91e3043e088c44883451ea501660108ae9024203f42d385c70b9a016403b81a30d8a14ec055867923c613bc04c821f0446020c448860f0b2a134c96a4083a3c6044433c853b0d8a1b64454808309a60e0ca6e81dd01cd020e088853b0b2a183c3568083027d02660108ae90b8e01dc2e681a3024202ac3d3805923c619e42d3871717ca03f462182351f2658fc0258db7115232844ef95931086353415281c30012000496f404b89de478c33c86c50db21f0c3e08897009602c4974404b8ae2137c30684d1079500860908be501fa004403b86bf01960084621823503f203ec33d8957145611540f680bd0b5e2c4c059876f1146026412c8db7064a5acc483890b0c462394109813702fe119c03c8d2127fa012c3b6876b097e0d6c09540bd80422f9462180fb03f2004403b80cb114636dc24c8267293d00860108d4d045e2d6445288a3145636dc1d882588043228c1178b5917ca004403b812101fa030c05980cf03462c4c37686eb114a28ac2338d210082021c0108b75017a511c4688595254e153a067c8a3018602cc2f181cb17ca004409080fd0cf22294277876f1456119c69080cf0d4e5cac9d396ed1022111c6eb87f510ea18940f7825e819f033c068c45503d9033e103849b18ad030e008807717ca36dc13396e48167240c5fe40af800a304c5258b7681572ba42d38afb00b2173429d93ab034502a600280fd03f24bd408e89a72936029c90f94390346365c5ac933d010d01a6030806917c9029644d8895183901a605280611b6a115403440a5914201842a3408d954608fa00fcd3f0ebe007c34f800880d30184034854700e72284515406983da01cc034808d00c208bc24f820710de2f94052867f0279029657d8b59034601fca2b8d4d04b2106408a80a525c902360308daa80e701a403082311b5501a6237806180c2068c0348005180e1ad4224845b03da03ac33f8bc300e608b459a95d1135601d647b807504b101ce002867f1786301c3948c3504b101a60308005034608c456388a30fee11240f6822f166a116c075867f1af22f0a030c00500c230444508c0680c31b8400281a300c2) (q (ReplayFast.packedGroup 6 0x2f940688017002228ac5f2855d027900465ac802716b2005c012807700222ba412c8a2b003a02cc0108afb17ca08c4621821703662424487896911ee28142338705242a34840d18db7005a021c93d854f07e62362016d54308aa23640f6402596b228ac00e80b300422bec5f282311886085c68f890f15d2281445195d91b6d005e0108afb004a005c01c8d4d002e2d6400e80b317ca085c4848941005a01dc68f8ae9114636dcaef8258805b0074059810517ca2d6410b890b1a9a005c0088ae9092624ac1028258804f00740598be515ce151c2fb8c42804b353400e80b300422bec5f280fd046608b45738c43020a124c96c846d00ee58f4043933d20aa068a00ec02115f60094516802115f600942f2801d17ca016462181f90db606cc01392d9283a4cbc9e28d4d08e6126407a81ed1b6e22844288a2b08ce348478383530d4a1aa42cf864b0cbe0c02013c185120e2424311876911ee5adc3d481d7018a130c03c94dd03463ce403b86c51c7500960128ae7003a31b44d48769134e047402c8c4317ca199c4828d4d00422bec5398a77008a179c029802d034601dc9cc8795098a06140c481811a422d6420980270cca040408185071166463c4a3840c808b22c4573802500b2310c5f2801d0cce2ba402281a300ba31b402f81ed091a4e4c0db89a7023a4f3c081810103f21aeca5189ab12d2008457d8a7314ee01c40c488b3119a01cc03b84c5010a21b2039c4510ebd01c65f2801d004a2b9c02f81ed089a348402281a300422bec9cc8ef302aa01dc22884c30e8d017e5f280591886009400e8ae715d201140d1805d16b231b44d38ba91b6e199c4828d4d00422bec02a855d1a4203bc3ca875f00ed017663689ab11ee26a43b486670d7606cc48883d70f52075c17e83150a1206c2022cae7004a01646218be5003a199c4828d4d18da269c5748ba91b6e21440108afb01fa0114239848d04c207b43e187c1047213bc2f086db0cfa026c3b284750a521a4c35086a50e6612b2022c4ef12222dc45ac80f501d211d200ec02500b2310c0108afb17ca03f4043801d034617840298ae9008a2b9c02d86b70dce35344d38057175236da02dc02115f62f9424980a8808b008457d801d03461784022808680af1784277802f10a21632017c675012e4d6200ec087004a0164621802115f62f9400e8b5904662b9c33689051a9a00bc0038a2b00aa0342017c02115f600745ac823315ce19b40128be50d6e1b8c4d3811d00b2310c4828d4d03f203f46db8499170e55246da80f5001e12440f680951752397c4938ae8803b0164621802517ca00746db849912222b9ca0e890f140a242c4ed890709fa00bc4528ae90f56017a017c02115f62b9c2f286c30ce601646218db709322f940fc86d7145622a4360846710b2578c98e80111a421e9c31c8b75117a11a4299833d0b42050c312401d8ce2009402c8c4317ca007435786c30d962b9c4ea890503da01546a6401d8ce2009402c8c4317ca03f400e8ae70d6e275448281ed1a9a21bc02a94f50f861f0405a8882803b2f9402c8c4309fa00940108afb01fa228c4508a2b08aa07b44378469003a1aa42338d211e0e353496c8075121100762f286730c121b6ca4686ad041210e406d945b0c4a05342d082590ef208dc00e402580b2310c0108afb17ca03f401281a3005e015c4518ae90b7e01dc29d948d00b6021c4508a2b08aa07b4437827e80b7008457d823316b2169c5f2805b091a124c0f68d4d114228ac2338d2108e23c1c0718aa480b750741c089070a0a01ca02bc02f004a068c02c8c4300422bec5f280fd1b6e126402b8077002208cc5748b5917524cac4c7885710c207b413f8087070214143d440579b6e00bc01281a317ca008457d85bf15d2229451584671a4228b401281a30b7e2ba401780591886169c24c88a5145621645f286bf03f21b5c07e81b3283a016c8ea84691316241c0438d4d0c72115433986c3117a07b4299854b0f4a0754a5b84c116420f2a017c0250346169c57385bd0cda172403b8ae9005b2f9402c8c4303f2008457d95fb134e047496c8d4d005a03d49e7954903da540c6db402d8a7656aca0a87a711f236da013cbe525b2353457381f907ae4f3caa48b5903da15746db40258b4e0164621802115f62f94277805315d2009457385c300ee478cacc80f507ae2d6433e809b0eca14a43a49546804b169c02c8c4300a62ba40108afb17ca011404386bb005e009c01286950d8a3cf403b8d0d01ea2d64335802c804b210c043867900b2310c0108afb17ca03f41198b59194636dc4508851004a020c515855100ad00be2d38045010e19e402c8c4300a62ba42778be503f2008457d809725d614a43ae84c309a601dc1198b590366061433587a913de263c4ca8557023a276c99793bd05fa1f92013c5a7008a021c33c802115f631c402c8c4317ca03f401386930d8e1b1496f8a2b00ee34342328b5900ba3532013cbe50b4e011404386bb00b2310c0298ae909fa008457d8a7304662d640c2866b00e236dc5d48ca309324cac4c78847108a0e04260885f257a1ea4013802f0e5501c60108afb04662d6402c867918e22f9462180fd114228ac2338d2100ae123424981ed1a9a11940648f0680af0164621802115f62f94a0e805b120e01dc3b488a708fd011633c80591886) (ReplayFast.packedGroup 6 0x47244d3811d002a227c0164015810e068c00580b30f7e004400280f501f656f456380770bce50542de84c50a8600548d7402795ce068c3368011000a227c515950d134e047401680f501f6009c563402d801602cc008800508f255840f680551785009e00580b30bce00440d1866d113e28aca8689a70d6a19dc30487bf0db6001407e94152b7a168c56f86950a661a9c2a1865f0cba13dc31d889d012207b424e93e71fd6013413c85070e6e0cf43ba80ac803b00440028483001602cc07e89730d0a57d404389a70032280c3ab95dd166a007407d8ac70046068c3368ab72a1a009603b8c110ebe068422281ec8047002c05985e70cee004400280fd09de1d943b7802f097e09642f88c671785007610e821b0c6a52ca00cc88d111618cca08400b802200142bf801d00322b9c0128ae90046002a012c483020a16dc3d69469043a4f24ac786410d165782011c011000a0064573801d020a227c51586b500461e9c22481ed29ea2f0cab0811d134e52bc01381a28047004400e81050906006457380250d6a008c0d18027134e047410e91032791009e008800500322b9c00e80c100ee03f48e480272a1900964c48981121e269c14a40238b624fda00cc6ef0022001400e857f0046002e5858c1300321a34005402380460044002801d1146226c574832b004a16ec5638233166a06cc0158b40804b004400e8483020a08542bf90b11cfe45ba011c011003a120c08288a315d21eb419588a11456008c0088005003a16ec5638233166a06cc2248b4103da0ff4a7a8bc2804746a4084917a803b15fc0088005003a2c2c3d68ae9114615fc0088005003a2c2c3d68ae90046227c6084023802200145bb801d0f4e15fc585802315ce01a43d68ae9007201dc2d58025002253d4317402595ce1acc37389b312ce0044002804480472b9c0088005003a1eb45748b770afe2c2c03487a70bf217ac3948077065203fc9849639018a227c515844903da081c24f969f08a621bca7b903b063a515c5e38bc30ff21ffc425884f08fa00cc225401d802200145bb801d005a008c0208ae88047014c0128ae70022001401185ed00ee03cc609805100b5008e008800506561f3c02985a7004a2b9c2bf87290bfe03fc36680231826218c441881900ba269c4d489b313021da44748d7b027614cc062857b0986133c9c7808680bb00443e78005016e472459a8087000e2b8403e80ea80a701044768ae88083009457385f90bd61ca402e8076805b0074008800516ee00b457488af11622b9c0128053008201dc02d872900bb03fc070405b802200140f68477065608b428c94651366259c25b802b80560962020c011000a218c02d8ac70d9a07b44418819088a1cbc22092a30986010202dc011065616dc07f92b10e5e206495180870cce1ac41ca9635098603142bb405390c600441958ae70b6e00942bf8207093e5a7c02880770d9a014cb698b3f08060194b0587e9047e01663ae923480a716dc0088005045a2cd498c89a7136626044b397231786019c5a58533011d014624f820710c616dc36f857f002200142a485350dea254c0438c6d134e26cc4c08967169635ec5e18ac7045a5c8c59a402d802200145bb801d005a227c5738025007201dc0088a2b0c5e16ac008800500a211f45e1814f254d01464378453093e46a43fa845b234e45bc0fa887d096a22d433f91ab23a2461a01ccae70dbe004400280fd113e28ac01c86090d9219d42678e3d0ab205c40bf8b3501aa2f0c1df844903da114c4379283013a4d840bb80512e2d00e60438011000a227c5158ae708b647240fa89b312ce00e40f6867f008b2f0c01ecc6704b100e62248010805b00440028b77003a009427e8ae70afe288407e8149090a03cc03b8039005a3a54af194bd2d96211c42288491822215c42f81ed1786024c9588207138e126c04388191f662e0c075942311920e543e6818d241e46ec9e540398022001407e86b50d6230440498086805b280c687899100222b9c002814901e601dc01685b9158e00e428c86e480732b9c00880fd02e2021c333804e805b004400280fd18da1b8c013c08702e21462012cae70022068c03085b10cda052424280a329421ba200ec011000a2ddc377801d0043004400280138026228c609401d84622ba436f857f0022001456380ff0b7600944c48981003a23a44eb802700c20082013c6c50b7603fc195857f0cf21fa403d813b0eba01e4062852f02462a9401e865f0ca243d2012cae90022001456385bb01fe15fcb668587284a068c29980770cf21b141178021114228ac012847708fa07b45e1969f29ea01b48ff40258dbe004422481ed040e127c4378f950d590086008800515d20cac3e48c1322f6121408491a8803b00440028ac715d201dc008800501fe031c60889851402262449788a11826121481b80bf0c062d7c0f68bc310ae0a9400bc207093610f2008c01d01662f940088db7023e00842a38017188500860108afb00720074008811f1b6e02cc5f2801783f2002e0828019141a272c344890b0c7e002a008c0111142004457385471886005c6a6889f00b62ba200bc01d0166151c621810515ce00445f2889f15d216dc3d6801707ae021c0038b58802f199c8e4932d134e19049a24011802228ac0108afb002e36dc1198be515ce151c5e240179456)))) (q (q (ReplayFast.packedGroup 6 0x81c0018ae915ce03f439485cf001e11cc242847d011a304c5e180f500de2d14a8f8077026a1e9c11f807900b230ea007c9b312ce00440018ae9065612dc0ce8011000a001c5bb8729001a081c0018ae915ce002c05980fd254e126c4e39423047e03ac1ae80b90b2a003c0434019802200140038b77000613f403088ae800f000c00388b0802b1ad4008800501fa029ca4d91c92a1a4fec03b81a3010e146499e8ac6800f00340018ae915ce002c0598011000a0054043801915c203ac22b8007178602242d9954f158e25943af8d0f014e01da003c007115d00664348011000a120c1958519166a06cc54e8243254607d200ac011000a120c574832b2392269c4d9811d1752259c609954f01a607d400a8b3525a2010c0fb8f07178500565748011000a47244d989672a9e269c5d48c130aba0672006c00315d22b9c00580b3002200145128a2103da11dc00c801516ee11143978443003a021c33391c90402269c4d58bc3023a25a494693cf184623f456380f50202040c59a8641036e1d7c0408077034600dc26293990a1e00c4006401d8022001400e93cd1826218c23b8ae110662cd495881530b8601da00ec011000a111423b800b01661ac4359808700ee2b843af8b35158e173c0a94019800622c200ac1ed00062ba4573800b016600640a490371406343c053949b239201dc00a81a280330044573800315d207b439784770656002c05980fd00d200644d989ad12ce23a44ed84b7003a007c5a2819c803f2b9c0018ae900ee170c00580b300d213bc4318011065603f43d387c30f821fa4272875d110625e434a889b199e023439480f5285e169403c9235047d00764319599006a4ac200cc00b0166029c8e48077002b175404340038022001401181ed08ee00545bb800b016600740878729065203d45738019010e1ac48e48449134e26cc608872f1322259c47484b7113e05240e896cb121a072c3d388430006007c0d14003801602cc00880052b325bb403b86950d421a9c2e2888325be547c0aa867d0005008e00c808715ce00948e489d90045009600580b300220014242847d1826540c5e140238022001400a8b77001602cc00e810f0e520ca400c808715ce12dc06981f50046540c0ce40238022001400a8b772db600b200fc7d904b100765738019010e1ac40088005002a2ddc3e7800b01662894510801d029212148e489a7135226ac4d9899112f625a44b3801f03da081c9538bc312ee3c0c4248c670d12217442f8c11111a541c3d387b100ee4ad40d184c51fde16f42af88190e4a476c4ce8695103a022a00fd1c91366259c4d58969134e26440088005090a199c3e7800b0166289451096cb121a1e9c3d787b10c7e211495a93ed034601dc2628fef011616f42878721133a0a8c4d740198022001400a8b7715ce007c394832900460524242801912ce009c25b802d254e0092016c19d002100960088005003e07b4397844918222b8411f40198022121400580b3140a26cc00c95f32c1a1e9c0124027801602cc0088005002a2ddc089811101ea008c0a48485003e1ca41948ae712ce23a425b83f3005a068c2778026805b0044002832915ce03f42e595972a3e2cd403c867701221d12013c00b0166044407a8011065203f42ef802700f2547c09b85c5018a0e1403b40278cea177c29484d7033a071405d40238022001400a8b77003e1ca4573800b016601a43df958d04ae01dc353960d26ea26cc5e189670079007e0088005002a2ddc00580b3021e00740a484850bce2b9c3688023034619b4013864b09d6007c4d389ab132200b40f696cb088a1e9c164833d127a1a5493582e516ea1cba016c00b0166043c0088005045a4a9c59a8bc312ee21240da8644803f19b400580b30022001407e950d156e304403b81a1003d009e3368011000a121400580b3021e34cc2d180770f4e1acc55b85bd134e503c4c888492d962f0c95381ec80470044002800b0166043c00e8149090a179c3048ae701fa13bc116941718e219d401785190f4e159c4219343009d00766198068802b2b9c00580b30db6004400280150f4e007404386090046227c51586b5004e2b1c2f38033034619b437289a7023a00b407a95bd137a112403b864b0cbe13dc02681ed0b7a0cf4a81944f295500ce44f8a2b00220014241800b016603f4619805701ea2f0c158803c804f2b9c00580b301f600b408e89a72be65834012c1a32b3201da011c01d010e00543d3821515ce00440028c13047600443428005004a009c33685190046068a012c00b0166004400280fd0d6a1acc0124027801602cc2f38011000a03f49e693ef0dca07b45e189a70c7a143407a803b15be26f42d083f309ee150c2a0802701d6116c0238c10804f0d4c207401d802a1e9c10a8ae7001602cc00880050cce1ac48e489a7003a304c05793ef1f4618f428681ed17862b1c07a803b0bce4ad4ad583f301a6068c03b81f527323fbc1a980a0803b2b9c8e489a912f6269c08e86b10022001400580b3113e28ac01680f501f656f46198ac700ee068ca0a85bd098a3fbc299972c802b0044002848315ce002c059801d18261efc00a8c332b3203d403b889f145600b4158811d134e4724a86960d010e14640118ac6802b00440028ae7003a304c10a8015004e08e200ac011000a2b9c00e8c13010e) (q (ReplayFast.packedGroup 4 0x2c059800304622ddc0d9848315d20cac12c840729a23df4aa79509182607b44ae81f7114221bc08e8a2b2ba603d422d91e123ca07d421d8f070c3e510425d8bc2800f0044002800304622ddc574832b04b200440028001166a068c33881b30906101c58397188003000c119800715d200440028ac7000619ec00580b301fa09641a2800f0bae20841178b77090600348f195991f2658fc02596f711520ef4925819d122a02b40e1806b000251fc024400f868a09645748011000a2b1c19480030cf6002c05986db00ee171c1178b77090600342ee8f53001e24548bc81f103c6235c8b3828d223d003e0018011000a002c0598ac706520d1457480770b8e08bc5bb80fb04b2120c00685dd214a3e4c8b78f5309de19ec36d800f00f23a7419d86c30ee2492c3a693ab0a8608a2007c00b0166000c0088005158e2ba412c8329068a01dc2e3822f16ee120c00685dd0cf613bc07d90a51bae41bc06690190e1e4e2a006c1a3068e0a42003c02100072b9c00580b3002200140018ae9001a001c5bb800f014e472400a8077010e304429d86091d51003e0088005000e2ddc006800315d20cac4d989670032003c4584019801602cc0088005021e08b49538b3514f62f0a007c00b016600640d184ef135a276c4d988e9001a0044002800716ee) (ReplayFast.packedGroup 3 0x5ec5bb400d800619e400580b30bba002403b8ae9114228ac3c98011000a001c56385c70656000459a8235001a006c0078bc314f6258c22489db03da30ac3f5849f2559003e42881cb25bd003600186eb0002001c11a800900ee2ba44508a2b0f2600440028ac70b8e11dc23e81ed17863ec40144009802200140038ae906560004001800b01660024007800d046a11dc23e81ed007e2f0a007c0690469003629d86c50bae0294277867923c608d410f822311220d147a540098006002c05985d7002200140038ac715d2000459a80fd18261eac00491e32b32018c11a4009834617340044007800e00440028001166a))) (q (ReplayFast.packedGroup 2 0x8948d487850961003e00880050656000459a815717861eac24280770b8e068c03f96cf16ee003c07a92a703da2184015967e801f0044002832b00022cd40ab8bc30f56121475088df1252264418d903711160a940f68857002d00360088005000e2b1c574800900ee171c1958001166a00340d1806900fe) (q (ReplayFast.packedGroup 1 0x440028ae90656000459a8003001602cc07e8007158e002403b85c7001a304c45484850f56055c3638bc3001e177433c801b046a0efc0e58099043e) (ReplayFast.packedGroup 0 0x4400280030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41067 : (runProg 6 (evenMask 217) (s41067,get4 s41067 0) p41067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h80 h84 h87 h94 h96 h118 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2889 u118 118),Z6798,(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z3884,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1424,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1424,Z1424⟩,⟨Z2100,(R (R Z5863 u60 60) u124 124),Z2100,Z2100⟩⟩,⟨⟨Z160,(R u128 Z3185 128),Z6998,Z160⟩,⟨Z992,Z4624,Z992,Z992⟩,⟨Z1579,(R Z5368 u84 84),Z1579,Z1579⟩,⟨(R u45 Z2299 45),Z6094,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u23 Z314 23),Z3456,(R Z7449 u118 118),(R u23 Z314 23)⟩,⟨(R u23 Z1158 23),Z4869,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1841,(R (R Z5506 u60 60) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2507 113),Z6354,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z466,Z3680,Z7695,Z466⟩,⟨(R u30 Z1319 30),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2006,(R (R Z5747 u60 60) u124 124),Z2006,Z2006⟩,⟨(R u49 Z2693 49),Z6546,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2968 u60 60),Z6833,(R u65 Z28 65)⟩,⟨(R u80 Z753 80),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u30 Z1468 30),(R Z5202 u84 84),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2196,Z5976,Z2196,Z2196⟩⟩,⟨⟨(R Z190 u84 84),(R u128 Z3293 128),Z7108,(R Z190 u84 84)⟩,⟨Z1008,Z4716,Z1008,Z1008⟩,⟨Z1617,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1617,Z1617⟩,⟨(R u109 Z2322 109),Z6140,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z353,Z3501,Z7507,Z353⟩,⟨(R u23 Z1204 23),(R (R Z4902 u60 60) u124 124),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1878,(R (R (R Z5614 u60 60) u96 96) u124 124),Z1878,Z1878⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z501,Z3737,Z7797,Z501⟩,⟨Z1348,(R Z5097 u78 78),Z1348,Z1348⟩,⟨Z2046,(R Z5773 u96 96),Z2046,Z2046⟩,⟨Z2758,Z6620,Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2998 u124 124),Z6871,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4312 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,(R Z5270 u96 96),Z1518,Z1518⟩,⟨(R u43 Z2223 43),Z6012,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3325,Z7215,(R u65 Z239 65)⟩,⟨Z1098,(R Z4761 u78 78),Z1098,Z1098⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5411 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2339 45),Z6188,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z380,Z3575,Z7567,Z380⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z4949 u60 60) u84 84) u124 124),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u109 Z1930 109),Z5655,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),Z6444,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3794,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1382,(R Z5133 u78 78),Z1382,Z1382⟩,⟨Z2062,Z5792,Z2062,Z2062⟩,⟨Z2827,Z6682,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u45 Z3121 45),Z6949,(R u1 Z100 1)⟩,⟨(R Z930 u84 84),(R (R Z4541 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u30 Z1535 30),(R (R Z5342 u84 84) u96 96),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u107 Z2240 107),Z6058,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z285,Z3393,Z7411,Z285⟩,⟨Z1133,Z4809,Z1133,Z1133⟩,⟨Z1778,(R (R (R Z5470 u60 60) u96 96) u124 124),Z1778,Z1778⟩,⟨Z2435,Z6304,Z2435,Z2435⟩⟩,⟨⟨(R u80 Z397 80),Z3616,Z7633,(R u80 Z397 80)⟩,⟨Z1299,(R (R Z5033 u60 60) u124 124),Z1299,Z1299⟩,⟨Z1965,(R (R Z5706 u60 60) u124 124),Z1965,Z1965⟩,⟨(R Z2650 u60 60),Z6486,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z593,Z3832,Z593,Z593⟩,⟨Z1401,(R (R Z5152 u78 78) u96 96),Z1401,Z1401⟩,⟨Z2082,(R (R Z5832 u60 60) u124 124),Z2082,Z2082⟩,⟨Z2856,Z6740,Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u49 Z2911 49),Z6806,(R u1 Z9 1)⟩,⟨(R u109 Z663 109),(R (R Z4038 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1434,(R Z5185 u78 78),Z1434,Z1434⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5870 u60 60) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z165,(R Z3234 u64 64),Z7025,Z165⟩,⟨Z996,(R (R Z4664 u60 60) u124 124),Z996,Z996⟩,⟨(R u23 Z1583 23),(R Z5372 u84 84),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2309 45),Z6112,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z330,Z3463,(R Z7464 u118 118),Z330⟩,⟨(R u23 Z1162 23),Z4876,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1853,(R Z5598 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z6362,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z477,Z3688,Z7743,Z477⟩,⟨Z1323,(R (R Z5082 u78 78) u84 84),Z1323,Z1323⟩,⟨Z2021,(R Z5754 u96 96),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z6554 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2978,(R Z6844 u118 118),(R u65 Z32 65)⟩,⟨Z767,(R Z4183 u78 78),Z767,Z767⟩,⟨(R u30 Z1475 30),(R Z5206 u84 84),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨Z2203,Z5986,Z2203,Z2203⟩⟩,⟨⟨Z194,(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7129,Z194⟩,⟨Z1076,(R (R Z4724 u60 60) u124 124),Z1076,Z1076⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5398 u84 84),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u109 Z2326 109),Z6148,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z359,Z3536,Z7526,Z359⟩,⟨(R u23 Z1209 23),(R (R Z4911 u78 78) u96 96),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1885,Z5623,Z1885,Z1885⟩,⟨(R u49 Z2529 49),Z6412,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3759,Z7805,(R Z508 u78 78)⟩,⟨(R Z1355 u94 94),(R Z5116 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2050,(R Z5779 u96 96),Z2050,Z2050⟩,⟨Z2795,(R Z6638 u118 118),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u43 Z3018 43),Z6886,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4430 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1523 30),(R (R Z5289 u60 60) u124 124),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2227 107),Z6020,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z261,Z3339,Z7246,Z261⟩,⟨Z1105,(R Z4766 u78 78),Z1105,Z1105⟩,⟨Z1754,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1754,Z1754⟩,⟨(R u109 Z2360 109),Z6204,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u80 Z384 80),Z3582,(R Z7574 u118 118),(R u80 Z384 80)⟩,⟨Z1254,(R (R Z4988 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1943,(R Z5666 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2602 113),Z6456,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3810,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1387,(R (R Z5138 u78 78) u96 96),Z1387,Z1387⟩,⟨Z2066,(R (R Z5804 u60 60) u124 124),Z2066,Z2066⟩,⟨(R Z2837 u87 87),(R Z6696 u118 118),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3141 109),Z6969,(R u65 Z117 65)⟩,⟨Z934,(R Z4562 u96 96),Z934,Z934⟩,⟨(R u30 Z1539 30),(R Z5352 u84 84),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u43 Z2244 43),Z6070,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3399,Z7420,(R Z294 u78 78)⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R Z4846 u60 60) u124 124),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1782,Z5481,Z1782,Z1782⟩,⟨(R (R Z2460 u16 16) u64 64),Z6312,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z406,Z3620,Z7647,Z406⟩,⟨Z1305,(R (R Z5051 u60 60) u124 124),Z1305,Z1305⟩,⟨Z1973,(R Z5711 u96 96),Z1973,Z1973⟩,⟨(R Z2654 u60 60),Z6502,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u80 Z603 80),Z3847,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1408,(R (R Z5156 u78 78) u96 96),Z1408,Z1408⟩,⟨Z2086,(R (R Z5840 u60 60) u124 124),Z2086,Z2086⟩,⟨(R Z2865 u64 64),Z6754,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2930 113),Z6815,(R u65 Z20 65)⟩,⟨(R u30 Z688 30),(R Z4130 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1439 u60 60),(R (R (R Z5190 u60 60) u78 78) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2155,Z5954,Z2155,Z2155⟩⟩,⟨⟨Z174,(R u128 Z3238 128),Z7068,Z174⟩,⟨Z1000,(R (R Z4684 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1588,(R (R Z5376 u84 84) u96 96),Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z341,Z3488,Z7480,Z341⟩,⟨(R u23 Z1166 23),Z4885,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1862,(R (R Z5605 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z6374,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z3708,Z7754,Z483⟩,⟨Z1327,(R (R Z5086 u78 78) u84 84),Z1327,Z1327⟩,⟨Z2029,(R Z5759 u96 96),Z2029,Z2029⟩,⟨Z2736,Z6562,Z2736,Z2736⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2990,Z6857,(R u1 Z37 1)⟩,⟨(R u80 Z812 80),(R (R Z4274 u84 84) u96 96),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1507,(R (R Z5244 u60 60) u124 124),Z1507,Z1507⟩,⟨(R u43 Z2212 43),Z5998,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z221 65),(R u128 (R (R Z3316 u96 96) u124 124) 128),Z7146,(R u65 Z221 65)⟩,⟨(R Z1089 u87 87),Z4745,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u30 Z1627 30),(R Z5402 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2330 45),(R Z6156 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z366,Z3546,Z7541,Z366⟩,⟨Z1217,(R Z4915 u78 78),Z1217,Z1217⟩,⟨Z1889,(R (R Z5635 u60 60) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2550 113),Z6426,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z512,Z3763,Z7830,Z512⟩,⟨Z1360,(R Z5120 u78 78),Z1360,Z1360⟩,⟨Z2054,(R (R (R Z5783 u60 60) u96 96) u124 124),Z2054,Z2054⟩,⟨(R u23 Z2805 23),(R Z6658 u118 118),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u107 Z3044 107),Z6896,(R u65 Z69 65)⟩,⟨Z883,(R (R Z4459 u60 60) u124 124),Z883,Z883⟩,⟨(R u30 Z1527 30),(R (R Z5307 u60 60) u124 124),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2232 107),Z6036,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z268,Z3357,(R Z7279 u118 118),Z268⟩,⟨(R u30 Z1110 30),(R (R Z4789 u84 84) u96 96),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1769,(R (R Z5440 u60 60) u124 124),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6218 u118 118),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z389,Z3599,(R Z7593 u118 118),Z389⟩,⟨Z1279,(R (R Z5009 u60 60) u124 124),Z1279,Z1279⟩,⟨Z1953,(R (R Z5677 u60 60) u124 124),Z1953,Z1953⟩,⟨(R u113 Z2612 113),Z6468,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,⟨Z1391,(R Z5143 u78 78),Z1391,Z1391⟩,⟨Z2070,(R (R Z5814 u60 60) u124 124),Z2070,Z2070⟩,⟨Z2841,Z6721,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 Z3150 109),Z6977,(R u65 Z127 65)⟩,⟨Z982,(R Z4574 u96 96),Z982,Z982⟩,⟨(R u30 Z1545 30),(R Z5358 u84 84),(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u43 Z2251 43),Z6078,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z298 u78 78),Z3418,Z7429,(R Z298 u78 78)⟩,⟨(R u23 Z1150 23),(R Z4859 u96 96),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u107 Z1818 107),(R (R Z5491 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),Z6330,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3637,Z7662,(R u1 Z423 1)⟩,⟨Z1309,(R Z5058 u78 78),Z1309,Z1309⟩,⟨Z1987,(R Z5716 u96 96),Z1987,Z1987⟩,⟨(R (R Z2676 u84 84) u124 124),Z6516,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u80 Z608 80),Z3866,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1412,(R Z5165 u78 78),Z1412,Z1412⟩,⟨Z2090,(R (R Z5847 u60 60) u124 124),Z2090,Z2090⟩,⟨Z2873,Z6783,Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2946,Z6823,(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R Z4166 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5197 u84 84),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2176,Z5962,Z2176,Z2176⟩⟩,⟨⟨Z182,(R u128 Z3244 128),Z7089,Z182⟩,⟨Z1004,(R (R Z4700 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u23 Z1592 23),(R (R Z5380 u84 84) u96 96),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2317 109),Z6128,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3495,Z7491,(R Z349 u87 87)⟩,⟨(R u23 Z1170 23),(R (R Z4895 u60 60) u124 124),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1867,(R Z5610 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2519 113),(R Z6388 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z3716,Z7760,Z489⟩,⟨Z1341,(R Z5091 u78 78),Z1341,Z1341⟩,⟨Z2038,(R Z5766 u96 96),Z2038,Z2038⟩,⟨Z2754,Z6610,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2994 u124 124),Z6861,(R u1 Z41 1)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R (R Z4303 u60 60) u84 84) u124 124),(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨(R Z1514 u94 94),Z5257,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2217 43),Z6006,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3321,Z7196,(R u65 Z231 65)⟩,⟨(R Z1094 u87 87),(R Z4755 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5407 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2334 45),Z6174,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3557,Z7554,(R Z375 u16 16)⟩,⟨Z1221,(R Z4941 u84 84),Z1221,Z1221⟩,⟨(R u45 Z1899 45),(R (R Z5647 u60 60) u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2557 113),(R Z6436 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3769,(R Z7849 u118 118),(R u43 Z528 43)⟩,⟨Z1365,(R Z5126 u78 78),Z1365,Z1365⟩,⟨Z2058,(R Z5788 u96 96),Z2058,Z2058⟩,⟨Z2816,(R Z6674 u118 118),Z2816,Z2816⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z3108 45),Z6936,Z88⟩,⟨Z907,(R (R Z4502 u60 60) u124 124),Z907,Z907⟩,⟨(R u30 Z1531 30),(R (R Z5317 u84 84) u96 96),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2236 107),Z6050,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z273,Z3376,Z7403,Z273⟩,⟨(R u30 Z1115 30),(R Z4794 u84 84),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1774,(R (R Z5451 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6294,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u80 Z393 80),Z3604,Z7621,(R u80 Z393 80)⟩,⟨Z1286,(R (R (R Z5018 u60 60) u96 96) u124 124),Z1286,Z1286⟩,⟨Z1961,(R (R Z5695 u60 60) u124 124),Z1961,Z1961⟩,⟨(R u113 Z2617 113),Z6476,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3827,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1397,(R (R Z5148 u78 78) u96 96),Z1397,Z1397⟩,⟨Z2078,(R (R Z5825 u60 60) u124 124),Z2078,Z2078⟩,⟨Z2847,Z6734,Z2847,Z2847⟩⟩⟩,⟨⟨⟨Z141,(R u30 Z3165 30),Z6994,Z141⟩,⟨(R Z986 u84 84),(R (R (R Z4580 u60 60) u96 96) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1575,(R (R Z5363 u84 84) u96 96),Z1575,Z1575⟩,⟨(R u107 Z2273 107),(R Z6086 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u23 Z306 23),Z3439,Z7441,(R u23 Z306 23)⟩,⟨(R u23 Z1154 23),(R Z4864 u96 96),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z1830 107),(R (R Z5500 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2496 49),Z6338,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3654,Z7673,(R u65 Z446 65)⟩,⟨(R u30 Z1313 30),(R Z5072 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z1993 u118 118),(R (R Z5740 u60 60) u124 124),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6526,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u45 Z622 45),Z3880,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1416,(R Z5170 u78 78),Z1416,Z1416⟩,⟨Z2094,(R (R Z5857 u60 60) u124 124),Z2094,Z2094⟩,⟨(R u128 Z2883 128),Z6790,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2893,Z6800,(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z3885,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1425,(R Z5181 u78 78),Z1425,Z1425⟩,⟨Z2101,(R (R Z5866 u60 60) u124 124),Z2101,Z2101⟩⟩,⟨⟨Z161,(R (R Z3209 u94 94) u118 118),Z7010,Z161⟩,⟨Z993,(R (R Z4637 u60 60) u124 124),Z993,Z993⟩,⟨(R u23 Z1580 23),(R Z5369 u84 84),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2300 45),Z6096,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u23 Z317 23),Z3458,Z7450,(R u23 Z317 23)⟩,⟨(R u23 Z1159 23),Z4870,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1849,(R (R Z5507 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z6356,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z471,Z3682,(R Z7719 u118 118),Z471⟩,⟨(R u30 Z1320 30),(R (R Z5079 u78 78) u84 84),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2017,(R (R Z5750 u60 60) u124 124),Z2017,Z2017⟩,⟨(R u49 Z2694 49),Z6548,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2970 u60 60),Z6840,(R u65 Z29 65)⟩,⟨(R u80 Z755 80),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u30 Z1470 30),(R Z5203 u84 84),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨Z2197,Z5978,Z2197,Z2197⟩⟩,⟨⟨(R Z191 u84 84),(R u128 Z3298 128),Z7110,(R Z191 u84 84)⟩,⟨Z1009,(R (R Z4721 u60 60) u124 124),Z1009,Z1009⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5388 u84 84),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 Z2323 109),Z6142,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z354,Z3517,(R Z7508 u118 118),Z354⟩,⟨(R u23 Z1206 23),(R (R Z4905 u78 78) u84 84),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1879,(R Z5615 u96 96),Z1879,Z1879⟩,⟨(R u49 Z2526 49),Z6404,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z505,Z3741,Z7798,Z505⟩,⟨Z1349,(R Z5098 u78 78),Z1349,Z1349⟩,⟨Z2047,(R Z5775 u96 96),Z2047,Z2047⟩,⟨Z2759,Z6624,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2999,Z6872,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4338,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1520 30),(R (R (R Z5274 u60 60) u96 96) u124 124),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2224 43),(R Z6014 u118 118),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z244,Z3326,Z7233,Z244⟩,⟨(R u30 Z1100 30),(R Z4763 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1731,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1731,Z1731⟩,⟨(R u109 Z2356 109),Z6190,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u80 Z381 80),Z3578,Z7568,(R u80 Z381 80)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z4950 u84 84),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 Z1931 109),(R (R Z5660 u60 60) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2579 49),Z6450,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3795,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1383,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1383,Z1383⟩,⟨Z2063,(R (R Z5793 u60 60) u124 124),Z2063,Z2063⟩,⟨Z2830,(R Z6690 u118 118),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u109 Z3134 109),Z6957,(R u1 Z101 1)⟩,⟨(R Z931 u84 84),(R (R Z4542 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u30 Z1536 30),(R Z5343 u84 84),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u107 Z2241 107),Z6060,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z286,Z3394,Z7415,Z286⟩,⟨(R Z1142 u94 94),(R (R Z4810 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1779,(R Z5472 u96 96),Z1779,Z1779⟩,⟨(R Z2457 u16 16),Z6306,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z398,Z3617,Z7635,Z398⟩,⟨Z1301,(R (R Z5039 u60 60) u124 124),Z1301,Z1301⟩,⟨Z1966,(R Z5708 u96 96),Z1966,Z1966⟩,⟨Z2651,Z6488,Z2651,Z2651⟩⟩,⟨⟨(R u80 Z596 80),Z3842,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1403,(R (R Z5153 u78 78) u96 96),Z1403,Z1403⟩,⟨Z2083,(R (R Z5835 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2859,Z6742,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u113 Z2921 113),Z6808,(R u1 Z12 1)⟩,⟨(R u109 Z664 109),(R (R Z4040 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1435 u60 60),(R Z5186 u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5872 u60 60) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z166,(R Z3235 u64 64),Z7029,Z166⟩,⟨Z997,(R (R Z4681 u60 60) u124 124),Z997,Z997⟩,⟨Z1585,(R (R Z5373 u84 84) u96 96),Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z6114,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z331,Z3464,Z7474,Z331⟩,⟨(R u23 Z1163 23),Z4878,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1856,Z5599,Z1856,Z1856⟩,⟨(R u113 Z2512 113),Z6364,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z478,Z3690,(R Z7744 u118 118),Z478⟩,⟨(R u30 Z1324 30),(R (R Z5083 u78 78) u84 84),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2022,(R Z5755 u96 96),Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z6556 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2979,Z6845,(R u65 Z34 65)⟩,⟨Z776,(R (R Z4241 u60 60) u124 124),Z776,Z776⟩,⟨Z1503,(R Z5207 u84 84),Z1503,Z1503⟩,⟨Z2204,Z5988,Z2204,Z2204⟩⟩,⟨⟨(R u1 Z195 1),(R u128 (R (R Z3313 u96 96) u124 124) 128),Z7131,(R u1 Z195 1)⟩,⟨Z1077,(R (R Z4728 u60 60) u124 124),Z1077,Z1077⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5399 u84 84),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u109 Z2327 109),Z6150,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z360,Z3540,(R Z7527 u118 118),Z360⟩,⟨(R u23 Z1210 23),(R Z4912 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1886,(R (R Z5629 u60 60) u124 124),Z1886,Z1886⟩,⟨(R u49 Z2530 49),Z6418,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z509,Z3760,Z7806,Z509⟩,⟨(R Z1356 u94 94),(R (R Z5117 u78 78) u96 96),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2051,(R (R (R Z5780 u60 60) u96 96) u124 124),Z2051,Z2051⟩,⟨(R u23 Z2796 23),(R Z6640 u118 118),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u107 Z3037 107),Z6889,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4440,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1524 30),(R (R Z5295 u60 60) u124 124),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2228 107),Z6022,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z262,Z3341,Z7255,Z262⟩,⟨(R u30 Z1106 30),(R (R Z4781 u60 60) u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1755,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1755,Z1755⟩,⟨(R u109 Z2361 109),Z6206,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z385,Z3583,Z7576,Z385⟩,⟨Z1275,(R (R Z4999 u60 60) u124 124),Z1275,Z1275⟩,⟨Z1947,(R Z5667 u96 96),Z1947,Z1947⟩,⟨(R u113 Z2603 113),Z6462,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3811,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1388,(R Z5139 u78 78),Z1388,Z1388⟩,⟨Z2067,Z5805,Z2067,Z2067⟩,⟨(R Z2838 u87 87),Z6702,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3143 109),Z6972,(R u65 Z118 65)⟩,⟨Z936,(R Z4565 u96 96),Z936,Z936⟩,⟨(R u30 Z1540 30),(R (R Z5353 u84 84) u96 96),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u43 Z2246 43),Z6072,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3412,Z7424,(R Z295 u78 78)⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z4849 u96 96),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1784,Z5484,Z1784,Z1784⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6318,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3632,(R Z7648 u118 118),(R u1 Z408 1)⟩,⟨Z1306,(R (R Z5054 u60 60) u124 124),Z1306,Z1306⟩,⟨Z1976,(R Z5712 u96 96),Z1976,Z1976⟩,⟨Z2660,Z6506,Z2660,Z2660⟩⟩,⟨⟨(R u80 Z604 80),Z3848,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1409,(R Z5157 u78 78),Z1409,Z1409⟩,⟨Z2087,Z5842,Z2087,Z2087⟩,⟨(R Z2866 u64 64),Z6758,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2934 113),Z6816,(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R Z4138 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1442,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1442,Z1442⟩,⟨Z2170,Z5956,Z2170,Z2170⟩⟩,⟨⟨Z176,(R u128 Z3239 128),Z7069,Z176⟩,⟨Z1001,(R (R Z4697 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u23 Z1589 23),(R (R Z5377 u84 84) u96 96),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2314 109),Z6122,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z344,Z3489,(R Z7483 u118 118),Z344⟩,⟨(R u23 Z1167 23),(R (R Z4886 u60 60) u124 124),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1863,Z5606,Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z484,Z3710,(R Z7755 u118 118),Z484⟩,⟨Z1335,(R (R Z5087 u78 78) u84 84),Z1335,Z1335⟩,⟨Z2032,(R Z5761 u96 96),Z2032,Z2032⟩,⟨Z2748,Z6604,Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2991,Z6858,(R u1 Z38 1)⟩,⟨(R u80 Z821 80),(R (R Z4276 u84 84) u96 96),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1509,Z5247,Z1509,Z1509⟩,⟨(R u43 Z2213 43),Z6000,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3317,Z7160,(R u65 Z225 65)⟩,⟨(R Z1090 u87 87),(R (R Z4748 u60 60) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1630,(R Z5404 u84 84),Z1630,Z1630⟩,⟨(R u45 Z2331 45),Z6158,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z369,Z3547,Z7546,Z369⟩,⟨Z1218,(R Z4916 u78 78),Z1218,Z1218⟩,⟨Z1890,(R (R Z5640 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2551 113),Z6428,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3764,(R Z7833 u118 118),(R u43 Z519 43)⟩,⟨Z1361,(R Z5121 u78 78),Z1361,Z1361⟩,⟨Z2055,(R Z5784 u96 96),Z2055,Z2055⟩,⟨(R u23 Z2806 23),(R Z6660 u118 118),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u107 Z3045 107),Z6898,(R u65 Z70 65)⟩,⟨Z904,(R (R Z4460 u60 60) u124 124),Z904,Z904⟩,⟨(R u30 Z1528 30),(R (R Z5310 u60 60) u124 124),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u107 Z2233 107),Z6044,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z270,Z3372,Z7398,Z270⟩,⟨Z1111,(R Z4791 u84 84),Z1111,Z1111⟩,⟨Z1770,Z5441,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6220 u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u80 Z390 80),Z3601,(R Z7608 u118 118),(R u80 Z390 80)⟩,⟨Z1281,(R Z5012 u96 96),Z1281,Z1281⟩,⟨Z1955,(R (R Z5684 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z6470,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,⟨Z1393,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1393,Z1393⟩,⟨Z2075,(R (R Z5815 u60 60) u124 124),Z2075,Z2075⟩,⟨Z2843,Z6725,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 Z3151 109),(R Z6978 u118 118),(R u65 Z128 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z4577 u60 60) u96 96) u124 124),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1572,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1572,Z1572⟩,⟨(R u107 Z2269 107),Z6080,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3432,(R Z7430 u118 118),(R Z299 u78 78)⟩,⟨(R u23 Z1151 23),(R Z4860 u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z1819 107),Z5493,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2491 49),Z6332,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R Z7663 u118 118),(R u65 Z434 65)⟩,⟨Z1310,(R Z5066 u78 78),Z1310,Z1310⟩,⟨(R Z1990 u118 118),(R (R Z5722 u60 60) u124 124),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R Z2677 u84 84),(R Z6518 u118 118),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u80 Z610 80),Z3868,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1413,(R Z5166 u78 78),Z1413,Z1413⟩,⟨Z2091,(R (R Z5850 u60 60) u124 124),Z2091,Z2091⟩,⟨(R u128 Z2874 128),Z6785,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2952,Z6824,(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R Z4168 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5198 u84 84) u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2177,Z5970,Z2177,Z2177⟩⟩,⟨⟨Z185,(R u128 Z3246 128),Z7090,Z185⟩,⟨Z1005,(R (R Z4712 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1610,(R (R Z5381 u84 84) u96 96),Z1610,Z1610⟩,⟨(R u109 Z2319 109),Z6130,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3496,Z7502,(R Z350 u87 87)⟩,⟨(R u23 Z1172 23),(R (R Z4898 u60 60) u124 124),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1875,(R Z5611 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2521 113),Z6390,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z495,Z3719,Z7761,Z495⟩,⟨Z1342,(R (R Z5092 u78 78) u96 96),Z1342,Z1342⟩,⟨Z2041,(R Z5769 u96 96),Z2041,Z2041⟩,⟨Z2755,Z6612,Z2755,Z2755⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2995 u124 124),Z6863,(R u1 Z42 1)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R Z1515 u94 94),(R Z5258 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2218 43),Z6007,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3322,Z7200,(R u65 Z232 65)⟩,⟨Z1095,(R Z4757 u78 78),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5408 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2336 45),Z6178,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3560,(R Z7557 u118 118),(R Z377 u16 16)⟩,⟨Z1227,(R (R Z4942 u84 84) u96 96),Z1227,Z1227⟩,⟨(R u109 Z1918 109),(R (R Z5650 u60 60) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),Z6438,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3771,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1368,(R Z5127 u78 78),Z1368,Z1368⟩,⟨Z2059,Z5789,Z2059,Z2059⟩,⟨Z2818,(R Z6676 u118 118),Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3115 45),Z6940,(R u1 Z89 1)⟩,⟨Z908,(R (R Z4503 u60 60) u124 124),Z908,Z908⟩,⟨(R u30 Z1532 30),(R Z5319 u84 84),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u107 Z2237 107),Z6052,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z276,Z3378,Z7405,Z276⟩,⟨Z1122,(R Z4795 u84 84),Z1122,Z1122⟩,⟨Z1775,Z5453,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6296,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u80 Z394 80),Z3613,(R Z7627 u118 118),(R u80 Z394 80)⟩,⟨Z1287,(R Z5019 u96 96),Z1287,Z1287⟩,⟨Z1962,(R (R Z5699 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2626,(R Z6478 u118 118),Z2626,Z2626⟩⟩,⟨⟨(R Z590 u16 16),Z3829,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1398,(R (R Z5149 u78 78) u96 96),Z1398,Z1398⟩,⟨Z2079,Z5826,Z2079,Z2079⟩,⟨Z2850,Z6735,Z2850,Z2850⟩⟩⟩,⟨⟨⟨Z156,(R u30 Z3167 30),Z6995,Z156⟩,⟨(R Z988 u87 87),Z4592,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1576,(R Z5365 u84 84),Z1576,Z1576⟩,⟨(R u107 Z2275 107),(R Z6088 u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u23 Z308 23),Z3451,Z7442,(R u23 Z308 23)⟩,⟨(R u23 Z1155 23),(R (R (R Z4865 u60 60) u96 96) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1833,(R (R Z5503 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2499 49),Z6340,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3672,Z7675,(R u65 Z449 65)⟩,⟨(R u30 Z1314 30),(R (R Z5075 u78 78) u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z1994 u118 118),Z5741,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2681,Z6538,Z2681,Z2681⟩⟩,⟨⟨(R u45 Z625 45),Z3881,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1418,(R Z5173 u78 78),Z1418,Z1418⟩,⟨Z2097,Z5859,Z2097,Z2097⟩,⟨(R u128 Z2884 128),Z6793,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u49 Z2898 49),Z6801,(R u1 Z5 1)⟩,⟨(R u109 Z659 109),Z3886,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1427,(R Z5182 u78 78),Z1427,Z1427⟩,⟨Z2102,(R (R Z5867 u60 60) u124 124),Z2102,Z2102⟩⟩,⟨⟨Z162,Z3211,(R Z7023 u118 118),Z162⟩,⟨Z994,(R (R Z4639 u60 60) u124 124),Z994,Z994⟩,⟨(R u23 Z1581 23),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2301 45),Z6102,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u23 Z320 23),Z3460,Z7451,(R u23 Z320 23)⟩,⟨(R u23 Z1160 23),Z4871,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1850,(R Z5588 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z6358,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z472,Z3684,Z7741,Z472⟩,⟨Z1321,(R (R Z5080 u78 78) u84 84),Z1321,Z1321⟩,⟨Z2018,(R (R Z5751 u60 60) u124 124),Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z6550,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2971,Z6842,(R u65 Z30 65)⟩,⟨(R u80 Z758 80),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u30 Z1471 30),(R Z5204 u84 84),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2201,Z5982,Z2201,Z2201⟩⟩,⟨⟨(R Z192 u84 84),(R u128 Z3304 128),Z7112,(R Z192 u84 84)⟩,⟨Z1042,(R (R Z4722 u60 60) u124 124),Z1042,Z1042⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R (R Z5394 u60 60) u84 84) u124 124),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u109 Z2324 109),Z6145,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z356,Z3521,Z7523,Z356⟩,⟨(R u23 Z1207 23),(R Z4908 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1882,(R Z5616 u96 96),Z1882,Z1882⟩,⟨(R u49 Z2527 49),Z6406,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3756,Z7803,(R Z506 u78 78)⟩,⟨Z1353,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1353,Z1353⟩,⟨Z2048,(R (R (R Z5776 u60 60) u96 96) u124 124),Z2048,Z2048⟩,⟨Z2760,Z6630,Z2760,Z2760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u43 Z3011 43),(R Z6874 u118 118),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4358 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1521 30),(R Z5276 u96 96),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2225 43),(R Z6016 u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z247,Z3328,Z7238,Z247⟩,⟨(R u30 Z1103 30),(R Z4764 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1742,(R Z5413 u84 84),Z1742,Z1742⟩,⟨(R u109 Z2357 109),Z6194,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z382,Z3579,Z7570,Z382⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R Z4963 u60 60) u124 124),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R u109 Z1936 109),Z5661,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2588 49),Z6452,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3797,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1384,(R Z5136 u78 78),Z1384,Z1384⟩,⟨Z2064,Z5797,Z2064,Z2064⟩,⟨(R Z2835 u87 87),(R Z6692 u118 118),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3137 109),Z6959,(R u65 Z115 65)⟩,⟨(R Z932 u84 84),(R (R Z4543 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u30 Z1537 30),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨Z2242,Z6062,Z2242,Z2242⟩⟩,⟨⟨Z289,Z3395,Z7417,Z289⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z4828 u96 96),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1780,Z5475,Z1780,Z1780⟩,⟨(R (R Z2458 u16 16) u64 64),Z6308,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u80 Z399 80),Z3618,Z7644,(R u80 Z399 80)⟩,⟨Z1302,(R (R Z5044 u60 60) u124 124),Z1302,Z1302⟩,⟨Z1967,(R Z5709 u96 96),Z1967,Z1967⟩,⟨(R Z2652 u60 60),Z6494,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u80 Z597 80),Z3843,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1404,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),Z1404,Z1404⟩,⟨Z2084,(R (R Z5836 u60 60) u124 124),Z2084,Z2084⟩,⟨(R Z2862 u64 64),Z6743,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2924 113),Z6810,(R u1 Z18 1)⟩,⟨(R Z665 u78 78),(R (R Z4112 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1436 u60 60),(R (R (R Z5187 u60 60) u78 78) u124 124),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5879,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z167,(R Z3236 u64 64),Z7034,Z167⟩,⟨Z998,(R (R Z4682 u60 60) u124 124),Z998,Z998⟩,⟨(R u23 Z1586 23),(R (R Z5374 u84 84) u96 96),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2311 45),Z6116,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z333,Z3465,Z7477,Z333⟩,⟨(R u23 Z1164 23),Z4879,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1858,Z5600,Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6370,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z479,Z3694,Z7746,Z479⟩,⟨(R u30 Z1325 30),(R (R Z5084 u78 78) u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2025,(R Z5756 u96 96),Z2025,Z2025⟩,⟨(R u113 Z2726 113),Z6558,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨Z35,Z2982,Z6846,Z35⟩,⟨(R u80 Z808 80),(R (R Z4243 u60 60) u124 124),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1505,Z5214,Z1505,Z1505⟩,⟨Z2205,Z5990,Z2205,Z2205⟩⟩,⟨⟨(R u1 Z200 1),(R u128 (R Z3314 u96 96) 128),Z7132,(R u1 Z200 1)⟩,⟨Z1078,(R Z4733 u78 78),Z1078,Z1078⟩,⟨(R Z1624 u87 87),(R (R (R Z5400 u60 60) u84 84) u124 124),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2328 109),Z6152,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z363,Z3542,Z7528,Z363⟩,⟨(R u23 Z1211 23),(R Z4913 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z1887,Z5630,Z1887,Z1887⟩,⟨(R u49 Z2531 49),Z6420,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3761,Z7815,(R Z510 u78 78)⟩,⟨(R Z1358 u94 94),(R Z5118 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2052,(R Z5781 u96 96),Z2052,Z2052⟩,⟨(R u23 Z2797 23),Z6642,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u107 Z3041 107),Z6891,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4457 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1525 30),(R (R Z5300 u60 60) u124 124),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2229 107),Z6032,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z263,Z3351,Z7266,Z263⟩,⟨Z1107,(R Z4786 u84 84),Z1107,Z1107⟩,⟨Z1756,(R Z5433 u96 96),Z1756,Z1756⟩,⟨(R u109 Z2363 109),Z6210,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u80 Z387 80),Z3585,Z7591,(R u80 Z387 80)⟩,⟨Z1276,Z5000,Z1276,Z1276⟩,⟨Z1949,(R (R (R Z5669 u60 60) u96 96) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z6464,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3813,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1389,(R Z5141 u78 78),Z1389,Z1389⟩,⟨Z2068,Z5807,Z2068,Z2068⟩,⟨(R Z2839 u87 87),Z6713,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z3145 109),Z6974,(R u65 Z125 65)⟩,⟨(R u23 Z941 23),(R Z4567 u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u30 Z1541 30),(R Z5356 u84 84),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u43 Z2247 43),Z6074,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z296,Z3415,Z7426,Z296⟩,⟨(R (R Z1147 u94 94) u118 118),Z4851,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R u43 Z1789 43),(R (R Z5485 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6320,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u1 Z411 1),Z3633,Z7650,(R u1 Z411 1)⟩,⟨Z1307,(R (R Z5055 u60 60) u124 124),Z1307,Z1307⟩,⟨Z1982,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1982,Z1982⟩,⟨Z2666,Z6510,Z2666,Z2666⟩⟩,⟨⟨Z605,Z3854,Z605,Z605⟩,⟨Z1410,(R Z5159 u78 78),Z1410,Z1410⟩,⟨Z2088,Z5843,Z2088,Z2088⟩,⟨(R u128 Z2871 128),Z6779,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2937 113),Z6819,(R u65 Z22 65)⟩,⟨Z724,(R Z4143 u78 78),Z724,Z724⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5195 u84 84),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2173,Z5958,Z2173,Z2173⟩⟩,⟨⟨Z178,(R u128 Z3241 128),Z7076,Z178⟩,⟨Z1002,(R (R Z4698 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u23 Z1590 23),(R (R Z5378 u84 84) u96 96),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2315 109),Z6124,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3491,(R Z7484 u118 118),(R Z347 u87 87)⟩,⟨(R u23 Z1168 23),(R (R Z4891 u60 60) u124 124),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1864,(R Z5608 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z485,Z3712,Z7756,Z485⟩,⟨Z1336,(R Z5089 u78 78),Z1336,Z1336⟩,⟨Z2034,(R Z5763 u96 96),Z2034,Z2034⟩,⟨Z2750,Z6606,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2992,(R Z6859 u118 118),(R u1 Z39 1)⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R Z4300 u84 84),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨Z1510,(R Z5248 u96 96),Z1510,Z1510⟩,⟨(R u43 Z2214 43),Z6002,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3318,Z7191,(R u65 Z226 65)⟩,⟨(R Z1091 u87 87),(R (R Z4752 u78 78) u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u30 Z1636 30),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2332 45),Z6160,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z372,Z3548,Z7550,Z372⟩,⟨Z1219,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1219,Z1219⟩,⟨(R u45 Z1892 45),Z5641,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2552 113),Z6430,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3765,Z7834,(R u43 Z522 43)⟩,⟨Z1362,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1362,Z1362⟩,⟨Z2056,(R (R (R Z5786 u60 60) u96 96) u124 124),Z2056,Z2056⟩,⟨(R u23 Z2807 23),Z6664,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3047 u124 124),Z6933,(R u65 Z71 65)⟩,⟨Z905,(R Z4473 u96 96),Z905,Z905⟩,⟨(R u30 Z1529 30),(R (R Z5311 u60 60) u124 124),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u107 Z2234 107),Z6046,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z271,Z3373,Z7399,Z271⟩,⟨(R u30 Z1112 30),(R Z4792 u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1771,(R Z5444 u96 96),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6222,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z391,Z3602,Z7610,Z391⟩,⟨Z1283,(R Z5013 u96 96),Z1283,Z1283⟩,⟨Z1956,Z5685,Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z6472,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3823,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1394,(R Z5146 u78 78),Z1394,Z1394⟩,⟨Z2076,Z5818,Z2076,Z2076⟩,⟨Z2844,Z6729,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3153,Z6979,(R u65 Z130 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z4578 u60 60) u96 96) u124 124),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1573,(R Z5361 u84 84),Z1573,Z1573⟩,⟨(R u107 Z2270 107),Z6082,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z300,Z3433,Z7434,Z300⟩,⟨(R u23 Z1152 23),(R Z4861 u96 96),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z1827 107),(R (R Z5496 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2492 49),(R Z6334 u118 118),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3641,Z7665,(R u65 Z437 65)⟩,⟨Z1311,(R Z5067 u78 78),Z1311,Z1311⟩,⟨Z1991,(R (R Z5729 u60 60) u124 124),Z1991,Z1991⟩,⟨(R (R Z2678 u84 84) u124 124),Z6522,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z615,Z3875,Z615,Z615⟩,⟨Z1414,(R Z5167 u78 78),Z1414,Z1414⟩,⟨Z2092,(R (R Z5851 u60 60) u124 124),Z2092,Z2092⟩,⟨(R u128 Z2875 128),Z6787,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2963,(R Z6825 u118 118),(R u65 Z26 65)⟩,⟨(R Z749 u16 16),(R Z4170 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1466,(R Z5199 u84 84),Z1466,Z1466⟩,⟨Z2178,Z5972,Z2178,Z2178⟩⟩,⟨⟨(R Z188 u84 84),Z3263,Z7101,(R Z188 u84 84)⟩,⟨Z1006,Z4713,Z1006,Z1006⟩,⟨Z1611,(R Z5383 u84 84),Z1611,Z1611⟩,⟨(R u109 Z2320 109),Z6132,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3498,Z7504,(R Z351 u87 87)⟩,⟨(R u23 Z1173 23),Z4899,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1876,(R Z5612 u96 96),Z1876,Z1876⟩,⟨Z2522,Z6392,Z2522,Z2522⟩⟩,⟨⟨Z499,Z3733,(R Z7763 u118 118),Z499⟩,⟨Z1343,(R Z5094 u78 78),Z1343,Z1343⟩,⟨Z2043,(R (R (R Z5771 u60 60) u96 96) u124 124),Z2043,Z2043⟩,⟨Z2756,(R Z6616 u118 118),Z2756,Z2756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2996 u124 124),Z6869,(R u1 Z43 1)⟩,⟨(R (R u80 Z828 80) u96 96),(R Z4305 u84 84),(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,⟨(R Z1516 u94 94),(R (R Z5265 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2221 43),Z6008,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3323,Z7203,(R u65 Z233 65)⟩,⟨Z1096,(R (R Z4758 u78 78) u96 96),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2337 45),Z6182,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3561,Z7558,(R Z378 u16 16)⟩,⟨Z1243,(R Z4944 u84 84),Z1243,Z1243⟩,⟨(R u109 Z1924 109),(R (R Z5651 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2574 u118 118),Z6440,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u107 Z542 107),Z3773,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1369,(R (R Z5128 u78 78) u96 96),Z1369,Z1369⟩,⟨Z2060,Z5790,Z2060,Z2060⟩,⟨Z2819,Z6678,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3117 45),(R Z6942 u118 118),(R u1 Z91 1)⟩,⟨Z926,(R (R Z4504 u60 60) u124 124),Z926,Z926⟩,⟨(R u30 Z1533 30),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2238 107),Z6054,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z277,Z3380,Z7406,Z277⟩,⟨Z1124,(R (R (R Z4796 u60 60) u84 84) u124 124),Z1124,Z1124⟩,⟨Z1776,Z5459,Z1776,Z1776⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6298,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z395,Z3614,(R Z7628 u118 118),Z395⟩,⟨Z1292,Z5023,Z1292,Z1292⟩,⟨Z1963,(R (R Z5702 u60 60) u124 124),Z1963,Z1963⟩,⟨Z2628,(R Z6480 u118 118),Z2628,Z2628⟩⟩,⟨⟨(R Z591 u16 16),Z3830,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1399,(R (R Z5150 u78 78) u96 96),Z1399,Z1399⟩,⟨Z2080,Z5828,Z2080,Z2080⟩,⟨Z2852,Z6736,Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z158,(R u30 Z3176 30),Z6996,Z158⟩,⟨Z990,Z4596,Z990,Z990⟩,⟨(R u23 Z1577 23),(R Z5366 u84 84),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u107 Z2277 107),Z6090,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z309,Z3452,Z7447,Z309⟩,⟨(R u23 Z1156 23),(R Z4866 u96 96),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1837,Z5504,Z1837,Z1837⟩,⟨(R u49 Z2505 49),Z6350,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z455,Z3675,Z7685,Z455⟩,⟨Z1317,(R (R Z5076 u78 78) u84 84),Z1317,Z1317⟩,⟨(R Z1995 u118 118),(R (R Z5744 u60 60) u124 124),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u49 Z2682 49),Z6540,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 Z628 45),Z3882,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1419,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1419,Z1419⟩,⟨Z2098,(R (R Z5860 u60 60) u124 124),Z2098,Z2098⟩,⟨Z2885,Z6794,Z2885,Z2885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2902 49),Z6803,(R u1 Z8 1)⟩,⟨(R u109 Z660 109),(R Z3979 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1430,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5869 u60 60) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z164,(R Z3232 u64 64),Z7024,Z164⟩,⟨Z995,(R (R Z4640 u60 60) u124 124),Z995,Z995⟩,⟨Z1582,(R Z5371 u84 84),Z1582,Z1582⟩,⟨(R u45 Z2307 45),Z6110,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z328,Z3462,Z7463,Z328⟩,⟨(R u23 Z1161 23),Z4872,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1851,(R (R Z5595 u60 60) u124 124),Z1851,Z1851⟩,⟨(R u113 Z2510 113),Z6360,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z474,Z3686,Z7742,Z474⟩,⟨Z1322,(R (R Z5081 u78 78) u84 84),Z1322,Z1322⟩,⟨Z2020,(R Z5753 u96 96),Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2972 u60 60),Z6843,(R u65 Z31 65)⟩,⟨Z764,(R (R (R Z4180 u60 60) u78 78) u124 124),Z764,Z764⟩,⟨(R u30 Z1474 30),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨Z2202,Z5984,Z2202,Z2202⟩⟩,⟨⟨(R Z193 u84 84),(R u128 (R Z3311 u124 124) 128),Z7115,(R Z193 u84 84)⟩,⟨Z1067,(R (R Z4723 u60 60) u124 124),Z1067,Z1067⟩,⟨(R Z1621 u96 96),(R Z5395 u84 84),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2325 109),Z6146,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z357,Z3524,Z7525,Z357⟩,⟨(R u23 Z1208 23),(R Z4910 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z1884,(R (R Z5622 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u49 Z2528 49),Z6410,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3758,(R Z7804 u118 118),(R Z507 u78 78)⟩,⟨(R Z1354 u94 94),(R Z5115 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2049,(R Z5777 u96 96),Z2049,Z2049⟩,⟨Z2787,Z6634,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u43 Z3016 43),Z6875,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4360 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1522 30),(R (R Z5282 u60 60) u124 124),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2226 107),Z6018,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z258,Z3337,Z7242,Z258⟩,⟨(R u30 Z1104 30),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1748,(R Z5414 u84 84),Z1748,Z1748⟩,⟨(R u109 Z2358 109),Z6202,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z383,Z3581,Z7572,Z383⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z4981 u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z1939,Z5662,Z1939,Z1939⟩,⟨(R u49 Z2591 49),Z6454,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3800,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1385,(R Z5137 u78 78),Z1385,Z1385⟩,⟨Z2065,Z5798,Z2065,Z2065⟩,⟨(R Z2836 u87 87),(R Z6694 u118 118),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3139 109),(R Z6967 u118 118),(R u65 Z116 65)⟩,⟨(R Z933 u84 84),(R (R Z4544 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u30 Z1538 30),(R Z5350 u84 84),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u43 Z2243 43),Z6064,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z292,Z3397,(R Z7419 u118 118),Z292⟩,⟨(R Z1144 u118 118),(R (R Z4835 u60 60) u124 124),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1781,(R (R Z5478 u60 60) u124 124),Z1781,Z1781⟩,⟨(R (R Z2459 u16 16) u64 64),Z6310,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z402,Z3619,Z7646,Z402⟩,⟨Z1304,(R (R Z5048 u60 60) u124 124),Z1304,Z1304⟩,⟨Z1969,(R Z5710 u96 96),Z1969,Z1969⟩,⟨(R Z2653 u60 60),Z6496,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u80 Z602 80),Z3845,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1407,(R (R Z5155 u78 78) u96 96),Z1407,Z1407⟩,⟨Z2085,Z5839,Z2085,Z2085⟩,⟨(R Z2864 u64 64),Z6745,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2928 113),Z6812,(R u65 Z19 65)⟩,⟨(R u30 Z677 30),(R (R Z4126 u78 78) u84 84),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1437 u60 60),(R Z5188 u78 78),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5907,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z172,Z3237,Z7041,Z172⟩,⟨Z999,(R (R Z4683 u60 60) u124 124),Z999,Z999⟩,⟨(R u23 Z1587 23),(R (R Z5375 u84 84) u96 96),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2312 45),Z6118,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z335,Z3467,(R Z7479 u118 118),Z335⟩,⟨(R u23 Z1165 23),(R (R Z4880 u60 60) u124 124),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1859,Z5602,Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z6372,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z480,Z3707,Z7748,Z480⟩,⟨(R u30 Z1326 30),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2028,(R (R (R Z5758 u60 60) u96 96) u124 124),Z2028,Z2028⟩,⟨(R Z2731 u118 118),Z6560,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2989,Z6856,(R u1 Z36 1)⟩,⟨(R u80 Z810 80),(R (R Z4244 u60 60) u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1506,(R (R Z5219 u60 60) u124 124),Z1506,Z1506⟩,⟨Z2206,Z5992,Z2206,Z2206⟩⟩,⟨⟨(R u1 Z206 1),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z7133 u118 118),(R u1 Z206 1)⟩,⟨Z1088,(R Z4741 u96 96),Z1088,Z1088⟩,⟨(R u30 Z1626 30),(R Z5401 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2329,(R Z6154 u118 118),Z2329,Z2329⟩⟩,⟨⟨Z365,Z3543,Z7529,Z365⟩,⟨Z1215,(R Z4914 u78 78),Z1215,Z1215⟩,⟨Z1888,Z5632,Z1888,Z1888⟩,⟨(R u49 Z2532 49),Z6422,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3762,Z7820,(R Z511 u78 78)⟩,⟨(R Z1359 u94 94),(R Z5119 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2053,(R Z5782 u96 96),Z2053,Z2053⟩,⟨(R u23 Z2802 23),Z6646,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u107 Z3042 107),Z6895,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4458 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1526 30),(R (R Z5304 u60 60) u124 124),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 Z2230 107),Z6034,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z267,Z3352,Z7269,Z267⟩,⟨(R u30 Z1109 30),(R Z4788 u84 84),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1768,Z5435,Z1768,Z1768⟩,⟨(R Z2381 u78 78),Z6214,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u80 Z388 80),Z3598,Z7592,(R u80 Z388 80)⟩,⟨Z1278,(R Z5002 u96 96),Z1278,Z1278⟩,⟨Z1950,(R Z5671 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2605 113),Z6466,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z559,Z3814,Z559,Z559⟩,⟨Z1390,(R Z5142 u78 78),Z1390,Z1390⟩,⟨Z2069,(R (R Z5808 u60 60) u124 124),Z2069,Z2069⟩,⟨Z2840,Z6719,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z3147 109),Z6976,(R u65 Z126 65)⟩,⟨Z960,(R Z4570 u96 96),Z960,Z960⟩,⟨(R u30 Z1544 30),(R Z5357 u84 84),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u43 Z2249 43),Z6076,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z297 u78 78),Z3417,Z7428,(R Z297 u78 78)⟩,⟨(R u23 Z1149 23),(R (R Z4856 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z1815 107),Z5487,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6322,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u1 Z414 1),Z3635,Z7661,(R u1 Z414 1)⟩,⟨(R u30 Z1308 30),(R (R Z5057 u78 78) u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z1984,(R Z5715 u96 96),Z1984,Z1984⟩,⟨(R Z2675 u124 124),Z6514,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z607,Z3861,Z607,Z607⟩,⟨Z1411,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1411,Z1411⟩,⟨Z2089,(R (R Z5844 u60 60) u124 124),Z2089,Z2089⟩,⟨Z2872,Z6781,Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2942,Z6821,(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R (R Z4150 u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5196 u84 84),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2175,Z5960,Z2175,Z2175⟩⟩,⟨⟨Z180,(R u128 Z3242 128),Z7085,Z180⟩,⟨Z1003,(R (R Z4699 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1591,(R (R (R (R Z5379 u60 60) u84 84) u96 96) u124 124),Z1591,Z1591⟩,⟨(R u109 Z2316 109),Z6126,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z348,Z3493,Z7489,Z348⟩,⟨(R u23 Z1169 23),Z4894,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1866,(R Z5609 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2518 113),(R Z6386 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z488,Z3715,(R Z7759 u118 118),Z488⟩,⟨Z1337,(R Z5090 u78 78),Z1337,Z1337⟩,⟨Z2035,(R (R (R Z5765 u60 60) u96 96) u124 124),Z2035,Z2035⟩,⟨Z2751,Z6608,Z2751,Z2751⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2993 u124 124),Z6860,(R u1 Z40 1)⟩,⟨(R u80 (R Z825 u78 78) 80),(R (R (R Z4301 u60 60) u84 84) u124 124),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨(R Z1513 u94 94),(R (R Z5255 u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2216 43),Z6005,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3320,Z7192,(R u65 Z227 65)⟩,⟨Z1093,(R Z4753 u78 78),Z1093,Z1093⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5406 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2333 45),Z6162,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3553,Z7552,(R Z374 u16 16)⟩,⟨Z1220,(R (R Z4934 u60 60) u124 124),Z1220,Z1220⟩,⟨(R u45 Z1898 45),(R (R Z5644 u60 60) u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2556 113),(R Z6434 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3767,Z7835,(R u43 Z525 43)⟩,⟨Z1364,(R Z5125 u78 78),Z1364,Z1364⟩,⟨Z2057,(R (R (R Z5787 u60 60) u96 96) u124 124),Z2057,Z2057⟩,⟨Z2815,Z6666,Z2815,Z2815⟩⟩⟩,⟨⟨⟨Z87,Z3105,Z6934,Z87⟩,⟨Z906,(R (R Z4501 u60 60) u124 124),Z906,Z906⟩,⟨(R u30 Z1530 30),(R Z5316 u84 84),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2235 107),Z6048,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z272,Z3375,Z7401,Z272⟩,⟨(R u30 Z1113 30),(R Z4793 u84 84),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1772,Z5446,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6226,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z392,Z3603,Z7616,Z392⟩,⟨Z1284,(R Z5014 u96 96),Z1284,Z1284⟩,⟨Z1959,(R (R Z5690 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u113 Z2616 113),Z6474,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3826,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1395,(R Z5147 u78 78),Z1395,Z1395⟩,⟨Z2077,Z5819,Z2077,Z2077⟩,⟨Z2846,Z6733,Z2846,Z2846⟩⟩⟩,⟨⟨⟨Z139,Z3158,Z6993,Z139⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z4579 u60 60) u96 96) u124 124),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u23 Z1574 23),(R Z5362 u84 84),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u107 Z2272 107),Z6084,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u23 Z303 23),Z3434,Z7438,(R u23 Z303 23)⟩,⟨(R u23 Z1153 23),(R Z4863 u96 96),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z1828 107),Z5497,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2495 49),(R Z6336 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3653,Z7667,(R u65 Z440 65)⟩,⟨(R u30 Z1312 30),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z1992 u118 118),(R (R Z5735 u60 60) u124 124),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6524,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨Z1415,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1415,Z1415⟩,⟨Z2093,(R (R Z5854 u60 60) u124 124),Z2093,Z2093⟩,⟨Z2876,Z6788,Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2965,Z6829,(R u65 Z27 65)⟩,⟨(R u80 Z752 80),(R Z4174 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u30 Z1467 30),(R Z5201 u84 84),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2195,Z5974,Z2195,Z2195⟩⟩,⟨⟨Z189,(R u128 Z3292 128),Z7102,Z189⟩,⟨Z1007,Z4715,Z1007,Z1007⟩,⟨Z1614,(R Z5384 u84 84),Z1614,Z1614⟩,⟨(R u109 Z2321 109),Z6138,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3500,Z7506,(R Z352 u87 87)⟩,⟨Z1201,(R (R Z4901 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1877,(R Z5613 u96 96),Z1877,Z1877⟩,⟨(R u49 Z2523 49),Z6394,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z500,Z3735,(R Z7764 u118 118),Z500⟩,⟨Z1347,(R Z5096 u78 78),Z1347,Z1347⟩,⟨Z2044,(R Z5772 u96 96),Z2044,Z2044⟩,⟨Z2757,Z6618,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2997,(R Z6870 u118 118),(R u1 Z44 1)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u96 96),(R Z4307 u84 84),(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96)⟩,⟨(R Z1517 u94 94),Z5267,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2222 43),Z6010,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3324,Z7205,(R u65 Z237 65)⟩,⟨(R u30 Z1097 30),(R Z4759 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2338 45),Z6186,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3572,(R Z7562 u118 118),(R Z379 u16 16)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z4946 u84 84),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u109 Z1925 109),(R Z5653 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2575,Z6442,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z545 107),Z3793,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1381,(R Z5132 u78 78),Z1381,Z1381⟩,⟨Z2061,Z5791,Z2061,Z2061⟩,⟨Z2821,Z6680,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u45 Z3119 45),Z6944,(R u1 Z99 1)⟩,⟨Z927,(R Z4514 u96 96),Z927,Z927⟩,⟨(R u30 Z1534 30),(R Z5341 u84 84),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u107 Z2239 107),Z6056,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z283,Z3392,Z7408,Z283⟩,⟨Z1127,(R Z4797 u84 84),Z1127,Z1127⟩,⟨Z1777,(R (R Z5461 u60 60) u124 124),Z1777,Z1777⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6300,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u80 Z396 80),Z3615,Z7630,(R u80 Z396 80)⟩,⟨Z1293,(R (R Z5026 u60 60) u124 124),Z1293,Z1293⟩,⟨Z1964,(R (R Z5705 u60 60) u124 124),Z1964,Z1964⟩,⟨Z2647,Z6484,Z2647,Z2647⟩⟩,⟨⟨(R u80 Z592 80),Z3831,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1400,(R (R Z5151 u78 78) u96 96),Z1400,Z1400⟩,⟨Z2081,(R (R Z5829 u60 60) u124 124),Z2081,Z2081⟩,⟨Z2853,Z6738,Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z159,(R Z3179 u64 64),(R Z6997 u118 118),Z159⟩,⟨Z991,(R (R Z4612 u60 60) u124 124),Z991,Z991⟩,⟨Z1578,(R Z5367 u84 84),Z1578,Z1578⟩,⟨(R Z2294 u124 124),Z6092,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u23 Z310 23),Z3454,Z7448,(R u23 Z310 23)⟩,⟨(R u23 Z1157 23),Z4868,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1840,Z5505,Z1840,Z1840⟩,⟨(R u113 Z2506 113),Z6352,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z459,Z3677,Z7694,Z459⟩,⟨(R u30 Z1318 30),(R (R Z5077 u78 78) u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z1996,Z5746,Z1996,Z1996⟩,⟨(R u49 Z2688 49),Z6542,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 Z631 45),Z3883,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1421,(R Z5176 u78 78),Z1421,Z1421⟩,⟨Z2099,(R (R Z5861 u60 60) u124 124),Z2099,Z2099⟩,⟨(R u128 Z2886 128),Z6796,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41067 ok41067)
