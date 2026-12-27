import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s23351 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107215269642304) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 954862085505450036) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663171) (lf 639585920856735752) (lf 1663171) (lf 1663171)) (node (lf 16846282987) (lf 7674701315354766327856) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122371432583) (lf 131951596208152) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 122604674154504) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 639588120685297676) (lf 130306155323589) (lf 130306155323589)) (lf 1843393)) (node (node (lf 927828394254614662) (lf 98964502642716) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 116009483894820) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 792711606722494478) (lf 1728707) (lf 1728707)) (lf 3391821)) (node (node (lf 810731505810817156) (lf 1080969474288910366) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998013082) (lf 122606955855914) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160135106764) (lf 107762877792324) (lf 123160135106764) (lf 123160135106764)) (lf 107212987154460))) (node (node (node (lf 1335435) (lf 810727101253779472) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1080980471015964726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 6493992579054663139336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080994218402152620) (lf 8781587032269226901566) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9597722763) (lf 7822284261949826400280) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 1004407179904008204) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 6494001588452941152268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3277077)) (node (node (lf 88520417992845) (lf 918839882200645660) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482805) (lf 129756533358700) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 792721505279934484) (lf 581655) (lf 581655)) (lf 3539297)) (node (node (lf 12282224791) (lf 102263037575208) (lf 12282224791) (lf 12282224791)) (node (lf 532509) (lf 116010288840752) (lf 532509) (lf 532509)) (node (lf 1013431976714698912) (lf 8781397866791225835556) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 16107724828))) (node (node (node (lf 10000343173) (lf 7084360451406527102992) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 918839885556187200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 7674611221371986198536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132507192107185)) (node (node (lf 81000834017453136398098442) (lf 86869874556956) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600049) (lf 1004393985898496014) (lf 7449600049) (lf 7449600049)) (node (lf 44535523123217) (lf 936825695286984716) (lf 44535523123217) (lf 44535523123217)) (lf 3195173)) (node (node (lf 114909770817673) (lf 1008919572671741980) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437512784544503480342) (lf 950373881590972452) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761883) (lf 792724804620124198) (lf 761883) (lf 761883)) (lf 3219847)) (node (node (lf 2080612379) (lf 7084360466799689891884) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705591) (lf 122608298131518) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315726437) (lf 882795693897973796) (lf 7315726437) (lf 7315726437)) (lf 13087260712))) (node (node (node (lf 11208302727) (lf 819738698689249304) (lf 11208302727) (lf 11208302727)) (node (lf 129204227498123) (lf 1004380791356112904) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893197963) (lf 936823496263729160) (lf 13893197963) (lf 13893197963)) (lf 13724904574675183108148)) (node (node (lf 2080514063) (lf 900814488306286620) (lf 2080514063) (lf 2080514063)) (node (lf 3288702993) (lf 116008007139342) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556937) (lf 1071944681774759950) (lf 123709085556937) (lf 123709085556937)) (lf 3178813)) (node (node (lf 7748434236364146507923) (lf 6862963501421172195358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581209) (lf 116009617653798) (lf 1581209) (lf 1581209)) (node (lf 1663131) (lf 801737501433020464) (lf 1663131) (lf 1663131)) (lf 900827137522073616)) (node (node (lf 88521357615247) (lf 7822239241346715402292) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015844192414) (lf 5239505895649074839560) (lf 105015844192414) (lf 105015844192414)) (node (lf 16040911047) (lf 8707800042780114944038) (lf 16040911047) (lf 16040911047)) (lf 131953610481718)))) (node (node (node (node (lf 155659) (lf 109964250038344) (lf 155659) (lf 155659)) (node (lf 1008911880453030032) (lf 1080966177364590646) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115941660810297348) (lf 7674512142180183867400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 882802290967740464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499205) (lf 7084360455804573614104) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416781) (lf 116007604486152) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 792721504743063564) (lf 130306960629957) (lf 130306960629957)) (lf 3252619)) (node (node (lf 44531361898509) (lf 918834384642424860) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 116009886548010) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 8781451897892126474254) (lf 64327135043605) (lf 64327135043605)) (lf 3539279)) (node (node (lf 954862087250813060) (lf 131952938418216) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362559517) (lf 116009886187562) (lf 4362559517) (lf 4362559517)) (node (lf 778271) (lf 1071971071261786192) (lf 778271) (lf 778271)) (lf 107214463729692))) (node (node (node (lf 1089541) (lf 954842291477118992) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 7822284280641524072506) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 7674584199774221926408) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 1062963868517335120) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 7822320290746845429784) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 122604942589964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 7674611223571009454092) (lf 131405666967695) (lf 131405666967695)) (lf 3424537)) (node (node (lf 97316511015049) (lf 131954280759324) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412501) (lf 14966587508) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 738671710534139924) (lf 1728663) (lf 1728663)) (lf 3342697)) (node (node (lf 10330573011789929414664) (lf 131954280759336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11658630516849915559964) (lf 1062965522482430002) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1925349) (lf 8707628904894762926116) (lf 1925349) (lf 1925349)) (lf 819744752982736926))) (node (node (node (lf 11074117765) (lf 7379562399781945344016) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 927847084810944576) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 7674638242969750470664) (lf 114912455598217) (lf 114912455598217)) (lf 16175177937)) (node (node (lf 112709673787531) (lf 102258474024988) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449436199) (lf 950357387439915022) (lf 7449436199) (lf 7449436199)) (node (lf 53331750395921) (lf 1062926485121990668) (lf 53331750395921) (lf 53331750395921)) (lf 3326245)) (node (node (lf 7674566190327676371080) (lf 131956428505116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292327) (lf 1062965521542905892) (lf 12819292327) (lf 12819292327)) (node (lf 1827037) (lf 91270203375654) (lf 1827037) (lf 1827037)) (lf 3408255)) (node (node (lf 10671579283) (lf 7084387488397454164012) (lf 10671579283) (lf 10671579283)) (node (lf 4228309023) (lf 116011631018052) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1062939679261524004) (lf 7315693605) (lf 7315693605)) (lf 878301994975412276))) (node (node (node (lf 13355835527) (lf 918817891967795224) (lf 13355835527) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 1004392885984198664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 1062924286098735112) (lf 59928820162573) (lf 59928820162573)) (lf 16846315707)) (node (node (lf 87420906365067) (lf 1008900880973791260) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055115281) (lf 950350790772703252) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 7010501416418004992014) (lf 123709085556881) (lf 123709085556881)) (lf 3350935)) (node (node (lf 46732801155093) (lf 8264952079822667284510) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341803) (lf 1071972720931880998) (lf 4228341803) (lf 4228341803)) (node (lf 6510321749) (lf 96767761514544) (lf 6510321749) (lf 6510321749)) (lf 107212048416784)) (node (node (lf 8191210140627843104918) (lf 7084387492795500675124) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575601) (lf 7231754255613330292744) (lf 12953575601) (lf 12953575601)) (node (lf 1621353597059760200) (lf 7674638261661448142890) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 900827140340645946)))) (node (node (node (node (lf 1204357) (lf 131955221356622) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7600923349557583544374) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 792721504474628104) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507057873101) (lf 8707800048277673082928) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7379382255801213173892) (lf 810731504266543128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 950349690724188172) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1071944681640542220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3293449)) (node (node (lf 26939175837705) (lf 131953609588764) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816485367955) (lf 116010423418930) (lf 102816485367955) (lf 102816485367955)) (node (lf 990909030104334484) (lf 882783599270068238) (lf 990909030104334484) (lf 990909030104334484)) (lf 3359063)) (node (node (lf 3691241495) (lf 1008905279020367912) (lf 3691241495) (lf 3691241495)) (node (lf 3959791645) (lf 1004407182319927344) (lf 3959791645) (lf 3959791645)) (node (lf 1843297) (lf 10738368616) (lf 1843297) (lf 1843297)) (lf 105564055535644))) (node (node (node (lf 4630585349) (lf 711647908646338576) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 131953878614074) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893165191) (lf 6494001586253917896712) (lf 13893165191) (lf 13893165191)) (lf 1080995317913796814)) (node (node (lf 7453250302387237781643) (lf 810734797835190300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288686631) (lf 1071979316256817164) (lf 3288686631) (lf 3288686631)) (node (lf 8781650092566125297806) (lf 7674638245168773726220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3440925)) (node (node (lf 114910844559503) (lf 131954817695772) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987297813) (lf 1004396186398179364) (lf 64324987297813) (lf 64324987297813)) (node (lf 122059885166742) (lf 792723705108496420) (lf 122059885166742) (lf 122059885166742)) (lf 3309933)) (node (node (lf 1261056275853246472) (lf 954873077803057192) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823350956091) (lf 950367286265937982) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 7674638258362913259556) (lf 1990887) (lf 1990887)) (lf 900827138461597726))) (node (node (node (lf 13221798021) (lf 8265006115321614434320) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 1008911878103760960) (lf 57727649128485) (lf 57727649128485)) (node (lf 114362699792520) (lf 7674647250169005228040) (lf 114362699792520) (lf 114362699792520)) (lf 1085498367919390896)) (node (node (lf 112711552868493) (lf 116553870016540) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228177935) (lf 950367283044712462) (lf 4228177935) (lf 4228177935)) (node (lf 123709085573325) (lf 747685508603494414) (lf 123709085573325) (lf 123709085573325)) (lf 3211569)) (node (node (lf 7674638256168252833928) (lf 819741997224230942) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282405017) (lf 122606553301028) (lf 12282405017) (lf 12282405017)) (node (lf 1810587) (lf 792727003643379754) (lf 1810587) (lf 1810587)) (lf 878285499884830736)) (node (node (lf 12550627467) (lf 7600923344060025405484) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 129756532932712) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676933) (lf 7674638259462424887334) (lf 15906676933) (lf 15906676933)) (lf 1008913530995081268))) (node (node (node (lf 1122313) (lf 131951596109848) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 1004396184519131144) (lf 3288703019) (lf 3288703019)) (node (lf 100344827939109294114947084) (lf 6124958620587021942796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958573)) (node (node (lf 113810124972175) (lf 837768490630152220) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766673) (lf 950357387842568212) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178546321) (lf 747675610448707598) (lf 132505178546321) (lf 132505178546321)) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 1080963976730689566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001528610995) (lf 950356289807319082) (lf 138001528610995) (lf 138001528610995)) (node (lf 761941) (lf 855781796473192498) (lf 761941) (lf 761941)) (lf 878296495538143256)) (node (node (lf 88521357598865) (lf 7527136372163099492404) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575585) (lf 720654014831771656) (lf 12953575585) (lf 12953575585)) (node (lf 1621353596925313064) (lf 8781505956480817807402) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 900827140743299136)))) (node (node (node (node (lf 1204359) (lf 684626310076760080) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 864791192469504054) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 1062937482117349384) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507057823917) (lf 8781713125362212110384) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900803498022609028) (lf 7084387477402337886232) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739125925) (lf 950352989259120652) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 7231862344203410636812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293453)) (node (node (lf 10035389090457605750796) (lf 1008908577555300380) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061901273753084066) (lf 116012436684880) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 974937) (lf 1062927584633618446) (lf 974937) (lf 974937)) (lf 3440993)) (node (node (lf 12282175639) (lf 100064014286888) (lf 12282175639) (lf 12282175639)) (node (lf 4362510365) (lf 122607358509104) (lf 4362510365) (lf 4362510365)) (node (lf 1585320401457348688) (lf 7010510435711887654948) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 116559171977244))) (node (node (node (lf 2483200005) (lf 927820693310341136) (lf 2483200005) (lf 2483200005)) (node (lf 100066766635142) (lf 7600977398250670227520) (lf 100066766635142) (lf 100066766635142)) (node (lf 57729796874309) (lf 8707610875103090622472) (lf 57729796874309) (lf 57729796874309)) (lf 131957436235982)) (node (node (lf 42334217805837) (lf 927828389891653660) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259879) (lf 122606285078542) (lf 4228259879) (lf 4228259879)) (node (lf 44535523156041) (lf 792710508016173068) (lf 44535523156041) (lf 44535523156041)) (lf 3473695)) (node (node (lf 97317584773261) (lf 1008918473160097820) (lf 97317584773261) (lf 97317584773261)) (node (lf 12148056213) (lf 1004400584444756004) (lf 12148056213) (lf 12148056213)) (node (lf 6510288921) (lf 90170691747876) (lf 6510288921) (lf 6510288921)) (lf 3277173)) (node (node (lf 10805780629) (lf 113258154016808) (lf 10805780629) (lf 10805780629)) (node (lf 4362592287) (lf 122608298033214) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 801730901410463780) (lf 1925283) (lf 1925283)) (lf 107212987940894))) (node (node (node (lf 2617319431) (lf 1080980468465827856) (lf 2617319431) (lf 2617319431)) (node (lf 3959791659) (lf 1080980472492359756) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 855758702970912776) (lf 13893214411) (lf 13893214411)) (lf 8255332403)) (node (node (lf 918828891648401546) (lf 810742494416699420) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11142328850567661928462) (lf 1062965520066510862) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 132505178595529) (lf 855771899660582926) (lf 132505178595529) (lf 132505178595529)) (lf 3309875)) (node (node (lf 10134659219) (lf 927828389891735582) (lf 10134659219) (lf 10134659219)) (node (lf 1499289) (lf 950357389050527782) (lf 1499289) (lf 1499289)) (node (lf 1728715) (lf 93469226631210) (lf 1728715) (lf 1728715)) (lf 878300893047848976)) (node (node (lf 10551960982613777399830) (lf 864785694911365164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565935583414) (lf 1071986467847127148) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892455) (lf 8781451911086266007590) (lf 1892455) (lf 1892455)) (lf 900827140072210486))) (node (node (node (lf 40134926082057) (lf 7084261376612771282968) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251149) (lf 950367282642059272) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871749) (lf 7674485122781442850828) (lf 130305886871749) (lf 130305886871749)) (lf 14093884494345342271550)) (node (node (lf 7600770206283894702214) (lf 927840484519739420) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131954281685164) (lf 116008409694228) (lf 131954281685164) (lf 131954281685164)) (node (lf 8855446076609906933904) (lf 7674611224670521081870) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3293509)) (node (node (lf 117110136283283) (lf 837756400565698590) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001260109995) (lf 1004407181917274154) (lf 138001260109995) (lf 138001260109995)) (node (lf 761885) (lf 1062953976402378814) (lf 761885) (lf 761885)) (lf 878307490654584856)) (node (node (lf 123705863954577) (lf 1080969475765305396) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953460897) (lf 6493893499862860808200) (lf 12953460897) (lf 12953460897)) (node (lf 16040960235) (lf 8707800044979138199594) (lf 16040960235) (lf 16040960235)) (lf 1008913531800387648))))) (node (node (node (node (node (lf 155653) (lf 918844288233209928) (lf 155653) (lf 155653)) (node (lf 1008911880453079192) (lf 1008905281033994292) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 8707502788712033533960) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 855780693203468336) (lf 16040943787) (lf 16040943787))) (node (node (lf 110510650499207) (lf 7084324427007554584600) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416805) (lf 1062965519663857672) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 738678309214519308) (lf 114912724033677) (lf 114912724033677)) (lf 16107962560)) (node (node (lf 1187857) (lf 837769590141796380) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 122606553661476) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990867) (lf 8707655914397899292686) (lf 1990867) (lf 1990867)) (lf 3457357)) (node (node (lf 954846693886673028) (lf 864777998329970718) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126002723126591642) (lf 1062965521945559082) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 1062957274937262148) (lf 794719) (lf 794719)) (lf 94568939094044))) (node (node (node (lf 1597579) (lf 837748699420655632) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 1080987068085829686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 6567779555349635563528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994218401956012) (lf 1071961172301643838) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10403029131) (lf 8265006119719660945432) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 950367282910494732) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 7674593209172499939340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3293461)) (node (node (lf 97316511015053) (lf 927847081589604380) (lf 97316511015053) (lf 97316511015053)) (node (lf 3557187621) (lf 129757338665068) (lf 3557187621) (lf 3557187621)) (node (lf 974871) (lf 936836693356052500) (lf 974871) (lf 974871)) (lf 3211625)) (node (node (lf 12282159239) (lf 918839882200645672) (lf 12282159239) (lf 12282159239)) (node (lf 434221) (lf 122607358607408) (lf 434221) (lf 434221)) (node (lf 843877) (lf 6494019616045590200356) (lf 843877) (lf 843877)) (lf 13087260700))) (node (node (node (lf 11074084997) (lf 7084369458605781860368) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 7822347334334842257472) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 765686710423339016) (lf 114912455614661) (lf 114912455614661)) (lf 16175194321)) (node (node (lf 81000834017453136196747268) (lf 94560953106460) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449485327) (lf 950352989393338382) (lf 7449485327) (lf 7449485327)) (node (lf 53331750412305) (lf 8707800028486463782924) (lf 53331750412305) (lf 53331750412305)) (lf 3227941)) (node (node (lf 114910844559497) (lf 113258154016796) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819292339) (lf 1004417077119418404) (lf 12819292339) (lf 12819292339)) (node (lf 1007691) (lf 801732003874881574) (lf 1007691) (lf 1007691)) (lf 3416479)) (node (node (lf 3959660571) (lf 7084369473998944649260) (lf 3959660571) (lf 3959660571)) (node (lf 4228341791) (lf 950373883738456132) (lf 4228341791) (lf 4228341791)) (node (lf 7047258181) (lf 8707745998485074772004) (lf 7047258181) (lf 7047258181)) (lf 878304193461829676))) (node (node (node (lf 13355786375) (lf 837753097467166744) (lf 13355786375) (lf 13355786375)) (node (lf 837764100167843978) (lf 950340894362599432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 8707800026287440527368) (lf 1679437) (lf 1679437)) (lf 8523800631)) (node (node (lf 43432789811215) (lf 918828887084204060) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477609) (lf 116009215361044) (lf 4362477609) (lf 4362477609)) (node (lf 132505178579145) (lf 6125057700878335901710) (lf 132505178579145) (lf 132505178579145)) (lf 3244349)) (node (node (lf 1220629) (lf 774706005782396958) (lf 1220629) (lf 1220629)) (node (lf 105565331554456) (lf 122606687420454) (lf 105565331554456) (lf 105565331554456)) (node (lf 2056347) (lf 855780696961564720) (lf 2056347) (lf 2056347)) (lf 918841536031588368)) (node (node (lf 105014166282395) (lf 8264961099116549947444) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 720652915320127496) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1062940778773151782) (lf 16040911015) (lf 16040911015)) (lf 131954483052598)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927853686511222860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 837769594705231926) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 738678308946083848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941613) (lf 8707746005082144538672) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370117) (lf 7822230218754297856024) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020201997) (lf 1004380791624548364) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 936836692819181580) (lf 121509793800333) (lf 121509793800333)) (lf 3318163)) (node (node (lf 26939175854089) (lf 927841584031383580) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 122606956314666) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762089264516544363790356) (lf 8707718964792682594318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3244369)) (node (node (lf 1237015) (lf 819754091852234792) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 122606955954218) (lf 532539) (lf 532539)) (node (lf 1843423) (lf 114359947657296) (lf 1843423) (lf 1843423)) (lf 100066497314844))) (node (node (node (lf 872488965) (lf 1008885487810871312) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 8265006138411358617658) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503794375) (lf 738665112659066888) (lf 15503794375) (lf 15503794375)) (node (lf 8523735119) (lf 1071971067906293840) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 1080980469002698776) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907596) (lf 1062965519932293132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131405532684431) (lf 765688909446594572) (lf 131405532684431) (lf 131405532684431)) (lf 3522841)) (node (node (lf 114908697059465) (lf 105561572507676) (lf 114908697059465) (lf 114908697059465)) (node (lf 3557072917) (lf 950350791846445092) (lf 3557072917) (lf 3557072917)) (node (lf 1827015) (lf 801722105317441556) (lf 1827015) (lf 1827015)) (lf 3178861)) (node (node (lf 1261056275853262868) (lf 105561572507688) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564735) (lf 1071972721737187378) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 8781415881189735350308) (lf 1990885) (lf 1990885)) (lf 878301993499017246))) (node (node (node (lf 13221601413) (lf 7527136352371890192400) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 1080980471687053376) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362699792580) (lf 792708308187611144) (lf 114362699792580) (lf 114362699792580)) (lf 16175177905)) (node (node (lf 112711552835723) (lf 105557411561500) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228210703) (lf 1004400582968360974) (lf 4228210703) (lf 4228210703)) (node (lf 53331750363153) (lf 76973599424524) (lf 53331750363153) (lf 53331750363153)) (lf 3162407)) (node (node (lf 7674638247921714299016) (lf 123153758814236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282290327) (lf 1062972118612672548) (lf 12282290327) (lf 12282290327)) (node (lf 1810643) (lf 1062940782262845478) (lf 1810643) (lf 1810643)) (lf 3441023)) (node (node (lf 10671579275) (lf 837764097147093036) (lf 10671579275) (lf 10671579275)) (node (lf 8523341879) (lf 116012436226128) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 1071946878650482724) (lf 7852564549) (lf 7852564549)) (lf 864790095440904244))) (node (node (node (lf 11208417415) (lf 927825091356753944) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 950350789967396872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 5460875833932270125068) (lf 59928551661581) (lf 59928551661581)) (lf 16846250171)) (node (node (lf 113809185431691) (lf 131952938418204) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 950352989795991572) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178579089) (lf 738668411193950222) (lf 132505178579089) (lf 132505178579089)) (lf 3375425)) (node (node (lf 46732801187861) (lf 810734802801426462) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840811) (lf 1071979318001647654) (lf 3959840811) (lf 3959840811)) (node (lf 6510321741) (lf 1062946279820984368) (lf 6510321741) (lf 6510321741)) (lf 107212584484888)) (node (node (lf 8191210140627843104910) (lf 8264979113515059462196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581247) (lf 7674476113383164837896) (lf 1581247) (lf 1581247)) (node (lf 1621353597059760168) (lf 792726999885283370) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 918841538850160698)))) (node (node (node (node (lf 1335429) (lf 116561319805012) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 7822284278442500816950) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 801728703729385480) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057873069) (lf 1062946276331290672) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 900799099506311300) (lf 7084369463003828371480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1004392886252634124) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 6125057699778824273932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178765)) (node (node (lf 44531361882121) (lf 100064014286876) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 122607493185586) (lf 133603213615283) (lf 133603213615283)) (node (lf 120960574963860) (lf 8781532962685419290638) (lf 120960574963860) (lf 120960574963860)) (lf 3318163)) (node (node (lf 10268893331) (lf 98964502642728) (lf 10268893331) (lf 10268893331)) (node (lf 483373) (lf 950367285326413872) (lf 483373) (lf 483373)) (node (lf 12986944728738600517712) (lf 1071986464424575084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 107215269134364))) (node (node (node (lf 1409392645) (lf 7084261372214724771856) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 8265042170506912530496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 7010510420318724866056) (lf 15503777927) (lf 15503777927)) (lf 131957436268774)) (node (node (lf 1155085) (lf 819741997224149020) (lf 1155085) (lf 1155085)) (node (lf 4228259883) (lf 116007872921612) (lf 4228259883) (lf 4228259883)) (node (lf 8781650092566125265038) (lf 792710507210866700) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3473693)) (node (node (lf 88520417976457) (lf 109959619084316) (lf 88520417976457) (lf 88520417976457)) (node (lf 12148170917) (lf 950356289404665892) (lf 12148170917) (lf 12148170917)) (node (lf 6510288981) (lf 801730904363253796) (lf 6510288981) (lf 6510288981)) (lf 3342701)) (node (node (lf 88520954929289) (lf 1008916274136809512) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592311) (lf 950373883335802942) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 792723701350400036) (lf 1892547) (lf 1892547)) (lf 918841536971112478))) (node (node (node (lf 7231862348606289805445) (lf 1080969473349386256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 131954281267264) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362699776136) (lf 801715508247674888) (lf 114362699776136) (lf 114362699776136)) (lf 1990771)) (node (node (lf 112711552835717) (lf 123151745089564) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600039) (lf 1004417075643023374) (lf 7449600039) (lf 7449600039)) (node (lf 132505178595533) (lf 765699907113009166) (lf 132505178595533) (lf 132505178595533)) (lf 3244337)) (node (node (lf 1204243) (lf 837756396002148382) (lf 1204243) (lf 1204243)) (node (lf 1499317) (lf 950352991003951142) (lf 1499317) (lf 1499317)) (node (lf 1827019) (lf 801734202898137130) (lf 1827019) (lf 1827019)) (lf 79169333723152)) (node (node (lf 1946329101) (lf 7822284272944942678060) (lf 1946329101) (lf 1946329101)) (node (lf 106115691372703) (lf 129757338239080) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676901) (lf 792724800862027814) (lf 15906676901) (lf 15906676901)) (lf 878304194132918326))) (node (node (node (lf 22541666230281) (lf 83571339657240) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131661) (lf 950356287525617672) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 6272532573176966791180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 14093884496544902529118)) (node (node (lf 113810124955787) (lf 864790088797028380) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607917) (lf 950363984912433172) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353681) (lf 8707610878401625505806) (lf 132506252353681) (lf 132506252353681)) (lf 3178821)) (node (node (lf 83418980840616371656237060) (lf 819742002056183838) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015911211163) (lf 1004399485335765034) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 936846589766008882) (lf 6241820701) (lf 6241820701)) (lf 878300893584719896)) (node (node (lf 106113677910169) (lf 7600923348458071916596) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953460897) (lf 6051171642093026263048) (lf 12953460897) (lf 12953460897)) (node (lf 7449976939) (lf 7674728333653995716650) (lf 7449976939) (lf 7449976939)) (lf 918841539252813888)))) (node (node (node (node (lf 1335431) (lf 7084234350616960499728) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1080973873946099766) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 87970057977864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507057627309) (lf 7674728344649111994430) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1138699) (lf 7379562404179991855128) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 950356287794053132) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 7674584201973245181964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326221)) (node (node (lf 10035389090457605750792) (lf 131953878056988) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 122609506451536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729111) (lf 1071934784022577166) (lf 729111) (lf 729111)) (lf 3473761)) (node (node (lf 10671546515) (lf 864793387331960872) (lf 10671546515) (lf 10671546515)) (node (lf 532533) (lf 1062965522348212272) (lf 532533) (lf 532533)) (node (lf 1585320401457315920) (lf 7674593222366639472676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 116561319460892))) (node (node (node (lf 4630683653) (lf 954842291477217296) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375714) (lf 7822338327135587500096) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120437257) (lf 747672312719130632) (lf 44535120437257) (lf 44535120437257)) (lf 131407344877774)) (node (node (lf 80999653353768227677749252) (lf 954849988058529820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288653839) (lf 950349690858405902) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412365) (lf 7674728317161321299980) (lf 53331750412365) (lf 53331750412365)) (lf 3490079)) (node (node (lf 114909770817677) (lf 131955086163996) (lf 114909770817677) (lf 114909770817677)) (node (lf 99517749035156) (lf 950363985986175012) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973286937) (lf 1062939682751217700) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 10268876937) (lf 131955623100456) (lf 10268876937) (lf 10268876937)) (node (lf 8523358271) (lf 1062972120357503038) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 855774096133701668) (lf 1990851) (lf 1990851)) (lf 107214463729704))) (node (node (node (lf 2617368583) (lf 83565568294936) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 131955623444564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772262603) (lf 7674728314962298044424) (lf 15772262603) (lf 15772262603)) (lf 16846315699)) (node (node (lf 918828891447050372) (lf 819749693805658140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11142328850567259275278) (lf 1062972117136277518) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 114912858284177) (lf 936836692953399310) (lf 114912858284177) (lf 114912858284177)) (lf 3359031)) (node (node (lf 10403094675) (lf 131951998861342) (lf 10403094675) (lf 10403094675)) (node (lf 12953493657) (lf 950363986120392742) (lf 12953493657) (lf 12953493657)) (node (lf 2056403) (lf 1062942981286101034) (lf 2056403) (lf 2056403)) (lf 878301992559493136)) (node (node (lf 10551960982613777399822) (lf 7822320301741961707564) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864796144299327646) (lf 1071986468652433516) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7449944167) (lf 855775195645329446) (lf 7449944167) (lf 7449944167)) (lf 918841538581725238))) (node (node (node (lf 79790579942186610048679940) (lf 711652312464211992) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234859) (lf 950373879711924232) (lf 7315234859) (lf 7315234859)) (node (lf 112713566560397) (lf 639588119879991308) (lf 112713566560397) (lf 112713566560397)) (lf 115457101795695841518534718)) (node (node (lf 927820697673220230) (lf 954862082686615580) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080969475564863632) (lf 1062965520469164052) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609772716176) (lf 8707628892800135020558) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3342661)) (node (node (lf 117108257235077) (lf 7379562407478526738462) (lf 117108257235077) (lf 117108257235077)) (node (lf 855786745484361882) (lf 950367284923760682) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 1071961175657136190) (lf 15101305045) (lf 15101305045)) (lf 900827138058944536)) (node (node (lf 123708011454623) (lf 864790092957876276) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 6567680476157833232392) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 1062942977796407338) (lf 16846266603) (lf 16846266603)) (lf 131954281570368))))) (node (node (node (node (node (lf 90119) (lf 927851487487967304) (lf 90119) (lf 90119)) (node (lf 1008911880453079184) (lf 131953475960884) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 8781289765007005958152) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846250155) (lf 8781505959779352690736) (lf 16846250155) (lf 16846250155))) (node (node (lf 110511187370119) (lf 6715425574329711493144) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288702989) (lf 1071972718918615048) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301325) (lf 747685508469276684) (lf 121510062301325) (lf 121510062301325)) (lf 3162371)) (node (node (lf 9346855575561) (lf 864791188308672540) (lf 9346855575561) (lf 9346855575561)) (node (lf 92484965266054652776169490) (lf 116009618112550) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728659) (lf 8781442890692871716878) (lf 1728659) (lf 1728659)) (lf 3359055)) (node (node (lf 954862087250813074) (lf 1080980469405351966) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362559541) (lf 1071972721200316458) (lf 4362559541) (lf 4362559541)) (node (lf 778319) (lf 114359947558992) (lf 778319) (lf 778319)) (lf 107213926793244))) (node (node (node (lf 1597587) (lf 864770297587531792) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 131953610178614) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 7010501413119470108680) (lf 1630279) (lf 1630279)) (node (lf 1067481769849749676) (lf 8707800059272789360708) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476770955) (lf 1080969473886257176) (lf 11476770955) (lf 11476770955)) (node (lf 792728653582860428) (lf 1004417075508805644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929432590) (lf 8781397853597086302220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3375385)) (node (node (lf 114908697059469) (lf 954868679756480540) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557187605) (lf 130856850292846) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038938879508502) (lf 87970863185940) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3228009)) (node (node (lf 1253401) (lf 927847081589604392) (lf 1253401) (lf 1253401)) (node (lf 434205) (lf 950373882530496562) (lf 434205) (lf 434205)) (node (lf 942183) (lf 7674611236765148987428) (lf 942183) (lf 942183)) (lf 878296495940796446))) (node (node (node (lf 13221568645) (lf 1080963975791165456) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 8265069192104676802624) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 8707628889501600137224) (lf 110514274869385) (lf 110514274869385)) (lf 16175194289)) (node (node (lf 81000834017453136398098436) (lf 98959536488476) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4228210727) (lf 1004396184921784334) (lf 4228210727) (lf 4228210727)) (node (lf 53331750395977) (lf 8781587004781436207116) (lf 53331750395977) (lf 53331750395977)) (lf 3260709)) (node (node (lf 114910844690577) (lf 131955623100444) (lf 114910844690577) (lf 114910844690577)) (node (lf 12282388647) (lf 116009483436068) (lf 12282388647) (lf 12282388647)) (node (lf 614427) (lf 855775199403425830) (lf 614427) (lf 614427)) (lf 3359103)) (node (node (lf 2080595987) (lf 1080963977670213676) (lf 2080595987) (lf 2080595987)) (node (lf 8523341883) (lf 116011630919748) (lf 8523341883) (lf 8523341883)) (node (lf 7047258149) (lf 936838889426518052) (lf 7047258149) (lf 7047258149)) (lf 864785697394393132))) (node (node (node (lf 10134610055) (lf 864774695634042904) (lf 10134610055) (lf 10134610055)) (node (lf 1053944578930204834) (lf 122606285029384) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928820162629) (lf 8781587002582412951560) (lf 59928820162629) (lf 59928820162629)) (lf 1040507)) (node (node (lf 5301739535) (lf 927836086473162780) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 122606285127700) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 6272631653468280750094) (lf 114912724066449) (lf 114912724066449)) (lf 3277117)) (node (node (lf 29139004497941) (lf 6715425577628246376478) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1062965521677123622) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 882802294725836848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1008913528579162128)) (node (node (lf 105014166282383) (lf 1080963978207084596) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592305) (lf 6051162634893771505672) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 1071947978162110502) (lf 15503777959) (lf 15503777959)) (lf 107214598553654)))) (node (node (node (node (lf 1106053) (lf 131955087138892) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 7379562420672666271798) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 747685508200841224) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315497005) (lf 8781532981377116962864) (lf 7315497005) (lf 7315497005))) (node (node (lf 110511187435657) (lf 8264952076524132401176) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315234853) (lf 950340894631034892) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 87970326315020) (lf 130305886822541) (lf 130305886822541)) (lf 3350935)) (node (node (lf 44531361898505) (lf 954863182198259740) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619602099) (lf 116010289201200) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632852) (lf 8781505941087655018510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3391829)) (node (node (lf 2080579607) (lf 837768490630152232) (lf 2080579607) (lf 2080579607)) (node (lf 3959857181) (lf 950357389721616432) (lf 3959857181) (lf 3959857181)) (node (lf 1827023) (lf 129753110380648) (lf 1827023) (lf 1827023)) (lf 107214597963804))) (node (node (node (lf 1409359877) (lf 131951059238928) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 864793391492759610) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512007) (lf 8707601867903835865096) (lf 13490512007) (lf 13490512007)) (node (lf 132507192090831) (lf 1071986461069115496) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476885643) (lf 86864103194652) (lf 11476885643) (lf 11476885643)) (node (lf 1062944631225090188) (lf 1062972117002059788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 8707628891700623392780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3375389)) (node (node (lf 97317584773263) (lf 954873077803057180) (lf 97317584773263) (lf 97317584773263)) (node (lf 7852171301) (lf 1004393987374891044) (lf 7852171301) (lf 7852171301)) (node (lf 1826967) (lf 747687708834709540) (lf 1826967) (lf 1826967)) (lf 3195245)) (node (node (lf 10330573011789929414664) (lf 918844280247222312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592315) (lf 116010423058482) (lf 4362592315) (lf 4362592315)) (node (lf 1876131) (lf 7010555471708161441828) (lf 1876131) (lf 1876131)) (lf 878304192522305566))) (node (node (node (lf 11074183301) (lf 7600923328666862616592) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 954868682575216704) (lf 57727112241161) (lf 57727112241161)) (node (lf 936859236700815496) (lf 8707655911099364409352) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507057660081)) (node (node (lf 95117487743109) (lf 112155286634524) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600043) (lf 950363984509779982) (lf 7449600043) (lf 7449600043)) (node (lf 12396576851988690042896) (lf 666610817155891214) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162411)) (node (node (lf 7674638256168252850316) (lf 16107159580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841255) (lf 1071972720797663268) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810635) (lf 1071947981517602854) (lf 1810635) (lf 1810635)) (lf 3473791)) (node (node (lf 12550660251) (lf 7379562415175108132908) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 1062965524495695952) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564517) (lf 8781713118765142343716) (lf 7852564517) (lf 7852564517)) (lf 878307492533633076))) (node (node (node (lf 13356032135) (lf 954846689523630104) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 1004393985495842824) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 720654015100207116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 138004951548090)) (node (node (lf 87420906365063) (lf 94566456066076) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416572945) (lf 950356288330924052) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353737) (lf 8707601871202370748430) (lf 132506252353737) (lf 132506252353737)) (lf 3506497)) (node (node (lf 83417800140907063963435012) (lf 6863008537417445982238) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911276715) (lf 116009617752102) (lf 105015911276715) (lf 105015911276715)) (node (lf 794717) (lf 1071953479075741744) (lf 794717) (lf 794717)) (lf 878288798956634136)) (node (node (lf 8191210140627843072142) (lf 1080966177230372916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691323553) (lf 630578721601978376) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282128667113555558440) (lf 8707655929791062081578) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 131954483085370)))) (node (node (node (node (lf 1597573) (lf 131956429316192) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 8265006136212335362102) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 936836692550746120) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900154029) (lf 1071953475720249392) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900803497552822404) (lf 1080963976328036376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304007577771) (lf 950350790235832332) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 6272631652368769122316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3244301)) (node (node (lf 44533509398541) (lf 864793387331960860) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816619585683) (lf 116011228725310) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112082825364) (lf 936826794798612494) (lf 117112082825364) (lf 117112082825364)) (lf 3375457)) (node (node (lf 10671562903) (lf 864791188308672552) (lf 10671562903) (lf 10671562903)) (node (lf 483357) (lf 1004417077924724784) (lf 483357) (lf 483357)) (node (lf 12986944728738600517712) (lf 6272640672762163413028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 109964249595932))) (node (node (node (lf 2483134469) (lf 864770297587630096) (lf 2483134469) (lf 2483134469)) (node (lf 3691323431) (lf 1080973874617188416) (lf 3691323431) (lf 3691323431)) (node (lf 8486430125394151096454) (lf 7674593206973476683784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1080995317913796814)) (node (node (lf 42333143965709) (lf 864777994168942620) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288686607) (lf 950340894765252622) (lf 3288686607) (lf 3288686607)) (node (lf 8781650092016033906830) (lf 8707655913298387664908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3359007)) (node (node (lf 97316510998665) (lf 927853678659469340) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170901) (lf 1004399484933111844) (lf 12148170901) (lf 12148170901)) (node (lf 5973385241) (lf 855774099891798052) (lf 5973385241) (lf 5973385241)) (lf 3285391)) (node (node (lf 10268893321) (lf 1008919572671741992) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211743) (lf 1004417078864248894) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 8707655926492527198244) (lf 1990891) (lf 1990891)) (lf 954870333990141982))) (node (node (node (lf 1105927) (lf 864770301748576272) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 7822338331533634011208) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 7231979435594699227144) (lf 1663051) (lf 1663051)) (lf 7852679219)) (node (node (lf 774698310208405636) (lf 16106455068) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449403407) (lf 116008007041038) (lf 7449403407) (lf 7449403407)) (node (lf 114912858316945) (lf 792721504877281294) (lf 114912858316945) (lf 114912858316945)) (lf 3162419)) (node (node (lf 3422724115) (lf 864777994169024542) (lf 3422724115) (lf 3422724115)) (node (lf 12953510041) (lf 1004396186532397094) (lf 12953510041) (lf 12953510041)) (node (lf 2056415) (lf 855777398426681386) (lf 2056415) (lf 2056415)) (lf 107212047613968)) (node (node (lf 10478164980977407000588) (lf 8265006130714777223212) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 130856849883240) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369543845) (lf 8707655927592038826022) (lf 15369543845) (lf 15369543845)) (lf 864791194952532022))) (node (node (node (lf 40133852274697) (lf 711652306692849688) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251173) (lf 1004399483054063624) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082885) (lf 6493893502061884063756) (lf 114912724082885) (lf 114912724082885)) (lf 14093884496544902398014)) (node (node (lf 113810124955783) (lf 900818886352863260) (lf 113810124955783) (lf 113810124955783)) (node (lf 132503030833297) (lf 950367283447365652) (lf 132503030833297) (lf 132503030833297)) (node (lf 8265082710607389065360) (lf 8781397854696597929998) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227973)) (node (node (lf 99516071190675) (lf 7084387480700872769566) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001528610987) (lf 950357389318963242) (lf 138001528610987) (lf 138001528610987)) (node (lf 761933) (lf 1071954578587369522) (lf 761933) (lf 761933)) (lf 878301993096364056)) (node (node (lf 123705863954585) (lf 7822284277342989189172) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581233) (lf 6124958618387998687240) (lf 1581233) (lf 1581233)) (node (lf 7315742763) (lf 882798992432857130) (lf 7315742763) (lf 7315742763)) (lf 927848738507571264)))) (node (node (node (node (lf 1597575) (lf 7822104113566684741648) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1080976072969388086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 6125057697579801018376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497500845) (lf 882809987549134910) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739467) (lf 7527136356769936703512) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 1004399483322499084) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806735) (lf 738667311682322444) (lf 61028331806735) (lf 61028331806735)) (lf 3522833)) (node (node (lf 10035389090457605734408) (lf 102263037575196) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061900174174208146) (lf 14161281128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778263) (lf 8781713106670514438158) (lf 778263) (lf 778263)) (lf 3490145)) (node (node (lf 12282159251) (lf 927843783054671912) (lf 12282159251) (lf 12282159251)) (node (lf 4362444829) (lf 1062972119417978928) (lf 4362444829) (lf 4362444829)) (node (lf 15101304993) (lf 747687705076613156) (lf 15101304993) (lf 15101304993)) (lf 123158389325852))) (node (node (node (lf 4630814725) (lf 131951059337232) (lf 4630814725) (lf 4630814725)) (node (lf 126455045701766) (lf 8265060184905422045248) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729259970569) (lf 6494019600652427411464) (lf 57729259970569) (lf 57729259970569)) (lf 16175194349)) (node (node (lf 81000833945388945089052676) (lf 1008893184392282140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485351) (lf 1004392886386851854) (lf 7449485351) (lf 7449485351)) (node (lf 44535523155985) (lf 882782499758440460) (lf 44535523155985) (lf 44535523155985)) (lf 3522847)) (node (node (lf 114910844559501) (lf 112158642372636) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 1004407181514620964) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 1071946882005975076) (lf 761931) (lf 761931)) (lf 3449251)) (node (node (lf 10805780617) (lf 131956428505128) (lf 10805780617) (lf 10805780617)) (node (lf 69823350956063) (lf 1071972722542493758) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 8781505953182282924068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 113260637044776))) (node (node (node (lf 9597689991) (lf 774702701744455704) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 1004379691844468744) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 8707745983091911983112) (lf 13758980235) (lf 13758980235)) (lf 137455262646450)) (node (node (lf 918828891648401540) (lf 837764092583575580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 1071972719321268238) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 87970460532750) (lf 123709085573265) (lf 123709085573265)) (lf 3424567)) (node (node (lf 12013707411) (lf 86869874638878) (lf 12013707411) (lf 12013707411)) (node (lf 1581237) (lf 1004407181648838694) (lf 1581237) (lf 1581237)) (node (lf 1728667) (lf 1071950180540858410) (lf 1728667) (lf 1728667)) (lf 878304191582781456)) (node (node (lf 10551960982613777367054) (lf 1080976072298299436) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565935583390) (lf 129756532998252) (lf 105565935583390) (lf 105565935583390)) (node (lf 7047274535) (lf 8781505954281794551846) (lf 7047274535) (lf 7047274535)) (lf 954870335600754742))) (node (node (node (lf 79791760605864921497911300) (lf 810731499300388888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 1004417075240370184) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 8707502790911056789516) (lf 130305886871693) (lf 130305886871693)) (lf 1974497)) (node (node (lf 927828394321764490) (lf 1008905279020367900) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 131954281685136) (lf 1071972719723921428) (lf 131954281685136) (lf 131954281685136)) (node (lf 696403) (lf 8781415869095107444750) (lf 696403) (lf 696403)) (lf 3408201)) (node (node (lf 117110136316053) (lf 7600923336363444011038) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998078634) (lf 950373881993625642) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 104464343007294) (lf 15101305037) (lf 15101305037)) (lf 954870333587488792)) (node (node (lf 123708011454609) (lf 1080977172346814516) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 7231763262812585050120) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 8781713122063677227050) (lf 15906726091) (lf 15906726091)) (lf 131954483134528))))) (node (node (node (node (node (lf 155655) (lf 954873085252239432) (lf 155655) (lf 155655)) (node (lf 8265006124671624741008) (lf 7084387493895012302902) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681079912863791333380) (lf 720657313366704136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772246187) (lf 7674728336952530599984) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122371432581) (lf 6862999526919656341528) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315267629) (lf 1071979315988381704) (lf 7315267629) (lf 7315267629)) (node (lf 130306155323533) (lf 765699906978791436) (lf 130306155323533) (lf 130306155323533)) (lf 3187075)) (node (node (lf 26939175854093) (lf 900819985864507420) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319406406334308386) (lf 122606687879206) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1744981) (lf 792711607527800846) (lf 1744981) (lf 1744981)) (lf 3457359)) (node (node (lf 954862087049461892) (lf 864785690750451752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362559533) (lf 1071979318270083114) (lf 4362559533) (lf 4362559533)) (node (lf 1040479) (lf 1062963872007028816) (lf 1040479) (lf 1040479)) (lf 98966985670684))) (node (node (node (lf 7158066364012550996100) (lf 918813493921284112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 7527136375461634375738) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302198343) (lf 7231862342004387381256) (lf 5302198343) (lf 5302198343)) (node (lf 1080994217999302828) (lf 1062957271447568452) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13624254603) (lf 864774699795087384) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907620) (lf 116007872823308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644899552838074382) (lf 6494019602851450667020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3408153)) (node (node (lf 88520417992841) (lf 1008911876090232860) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852171315) (lf 14161281140) (lf 7852171315) (lf 7852171315)) (node (lf 1728711) (lf 6567779561946705330196) (lf 1728711) (lf 1728711)) (lf 3309929)) (node (node (lf 1261021641035644936) (lf 1008911876090232872) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 368669) (lf 116010422960178) (lf 368669) (lf 368669)) (node (lf 1892581) (lf 765702103586127908) (lf 1892581) (lf 1892581)) (lf 878300893987373086))) (node (node (node (lf 10000375941) (lf 7084387473004291375120) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1080977173152120896) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 7231916385199915925512) (lf 114912455614601) (lf 114912455614601)) (lf 132507191877809)) (node (node (lf 95117487743115) (lf 100059182333980) (lf 95117487743115) (lf 95117487743115)) (node (lf 2886000655) (lf 1004399483456716814) (lf 2886000655) (lf 2886000655)) (node (lf 44535388905489) (lf 936825696092291084) (lf 44535388905489) (lf 44535388905489)) (lf 3309861)) (node (node (lf 6493974569610265067656) (lf 116556688949276) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12282388631) (lf 122606553202724) (lf 12282388631) (lf 12282388631)) (node (lf 1007643) (lf 936839992696242214) (lf 1007643) (lf 1007643)) (lf 3383707)) (node (node (lf 3959676955) (lf 819749698637578284) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 1062965523690389572) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693637) (lf 8707800041680603316260) (lf 7315693637) (lf 7315693637)) (lf 878307491996762156))) (node (node (node (lf 11208351879) (lf 900803493189877784) (lf 11208351879) (lf 11208351879)) (node (lf 1053936882281627786) (lf 950349690455752712) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388872717) (lf 936823497069035528) (lf 44535388872717) (lf 44535388872717)) (lf 8523833403)) (node (node (lf 5301854223) (lf 954857684640038940) (lf 5301854223) (lf 5301854223)) (node (lf 4362477585) (lf 950349691261059092) (lf 4362477585) (lf 4362477585)) (node (lf 132506252353741) (lf 6493992582353198022670) (lf 132506252353741) (lf 132506252353741)) (lf 3309885)) (node (node (lf 46731190542357) (lf 7084360459103108497438) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341811) (lf 1062972118746890278) (lf 4228341811) (lf 4228341811)) (node (lf 1810525) (lf 936845490254381104) (lf 1810525) (lf 1810525)) (lf 131954482741264)) (node (node (lf 8191075032088930599054) (lf 819754096684089396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028272) (lf 6493884492663606050824) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857387475110) (lf 8781713119864653971494) (lf 130857387475110) (lf 130857387475110)) (lf 878307492936286266)))) (node (node (node (node (lf 1138821) (lf 112163273293900) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 7527136373262611120182) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 765699906710355976) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429720636300764741676) (lf 936845486496284720) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 684626317392527492) (lf 1080962876816392216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234829) (lf 122606285062156) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629901) (lf 1062937482385784844) (lf 130306960629901) (lf 130306960629901)) (lf 3547567)) (node (node (lf 44533509398543) (lf 1008906378532012060) (lf 44533509398543) (lf 44533509398543)) (node (lf 100617462112403) (lf 122607358967856) (lf 100617462112403) (lf 100617462112403)) (node (lf 120960574963908) (lf 7674728318260832927758) (lf 120960574963908) (lf 120960574963908)) (lf 3424597)) (node (node (lf 3691192343) (lf 864790088797028392) (lf 3691192343) (lf 3691192343)) (node (lf 483381) (lf 1004400585250062384) (lf 483381) (lf 483381)) (node (lf 1826975) (lf 130852622024808) (lf 1826975) (lf 1826975)) (lf 107214866432028))) (node (node (node (lf 2483101701) (lf 79173293146128) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1080980471284400186) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 738665113464373256) (lf 15503843527) (lf 15503843527)) (lf 132507192058063)) (node (node (lf 13624500363) (lf 774706000279355420) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693858444) (lf 1071972719187050508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191291231262545068174) (lf 7231916387398939181068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3391773)) (node (node (lf 114909770817679) (lf 1008916274136809500) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852171285) (lf 950352990869733412) (lf 7852171285) (lf 7852171285)) (node (lf 1630359) (lf 765702107344224292) (lf 1630359) (lf 1630359)) (lf 3244397)) (node (node (lf 1261056275853262856) (lf 927851479636181032) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356244511) (lf 122607492825138) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 7231916400593078714404) (lf 1925351) (lf 1925351)) (lf 878307491057238046))) (node (node (node (lf 13221666949) (lf 7822284257551779889168) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 1080987068756918336) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514207752328) (lf 792708308992917512) (lf 110514207752328) (lf 110514207752328)) (lf 16174948529)) (node (node (lf 112709673787525) (lf 113254932480028) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449436175) (lf 1004407180038225934) (lf 7449436175) (lf 7449436175)) (node (lf 114912858317001) (lf 738678309348737038) (lf 114912858317001) (lf 114912858317001)) (lf 3457327)) (node (node (lf 7674638256168252850312) (lf 810734797835272222) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953510069) (lf 1071979317867429924) (lf 12953510069) (lf 12953510069)) (node (lf 2056413) (lf 91270203473958) (lf 2056413) (lf 2056413)) (lf 3506559)) (node (node (lf 12550627475) (lf 7527136367765052981292) (lf 12550627475) (lf 12550627475)) (node (lf 8523341855) (lf 116012436324432) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 7010555472807673069606) (lf 6778560549) (lf 6778560549)) (lf 900827139937992756))) (node (node (node (lf 7305658333200028598407) (lf 1008889885857382424) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 950352988990685192) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 6051171644292049518604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1007725)) (node (node (lf 113809185431687) (lf 819754091852234780) (lf 113809185431687) (lf 113809185431687)) (node (lf 11215908654132547092496) (lf 1004399483859370004) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085524113) (lf 8781388847497343172622) (lf 123709085524113) (lf 123709085524113)) (lf 3522881)) (node (node (lf 83418980840614172431630340) (lf 7084369466302363254814) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276699) (lf 122606687518758) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321693) (lf 96767761612848) (lf 6510321693) (lf 6510321693)) (lf 107212584583192)) (node (node (lf 8191210140077751713934) (lf 7379562419573154644020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 8707493781512778776584) (lf 12953575601) (lf 12953575601)) (node (lf 1621353597059530792) (lf 8781451913285289263146) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 107214866989114)))) (node (node (node (node (lf 1138823) (lf 16107724926) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 1080969475899523126) (lf 1400995) (lf 1400995)) (node (lf 125907840311429) (lf 87970057879560) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507057823949) (lf 96764808724528) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900803498022609030) (lf 819738703521300504) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 95119232770189) (lf 1004393985764278284) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 6493992581253686394892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260685)) (node (node (lf 44533509398537) (lf 954865381221548060) (lf 44533509398537) (lf 44533509398537)) (node (lf 6863008549520194945170) (lf 122608298491966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729159) (lf 8781587005880947834894) (lf 729159) (lf 729159)) (lf 3408225)) (node (node (lf 10268893319) (lf 131953609588776) (lf 10268893319) (lf 10268893319)) (node (lf 4362510381) (lf 116010288742448) (lf 4362510381) (lf 4362510381)) (node (lf 1585320401457348696) (lf 6494001601647080685604) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 113262784528412))) (node (node (node (lf 4630618117) (lf 900799095143464976) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 900825487046672448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 747672311913824264) (lf 1646665) (lf 1646665)) (lf 131957436268750)) (node (node (lf 42334217707533) (lf 900806791724777500) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449485355) (lf 116009215311886) (lf 7449485355) (lf 7449485355)) (node (lf 1712209) (lf 8781442889593360089100) (lf 1712209) (lf 1712209)) (lf 3408159)) (node (node (lf 114908697043081) (lf 954875276826345500) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 950357388916310052) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 936838893184614436) (lf 6510288969) (lf 6510288969)) (lf 3482023)) (node (node (lf 88520954912905) (lf 131955220398120) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 116011228266558) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 8781442902787499622436) (lf 1925315) (lf 1925315)) (lf 131954482855966))) (node (node (node (lf 1006706695) (lf 7822320286348798918672) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 1080976074177347656) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 7674701293364533772296) (lf 5302231115) (lf 5302231115)) (lf 7986896947)) (node (node (lf 918813498284261508) (lf 8456044572) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600015) (lf 122605076807694) (lf 7449600015) (lf 7449600015)) (node (lf 123709085573321) (lf 801728704132038670) (lf 123709085573321) (lf 123709085573321)) (lf 3227955)) (node (node (lf 3422740499) (lf 900806791724859422) (lf 3422740499) (lf 3422740499)) (node (lf 1581239) (lf 1004399485067329574) (lf 1581239) (lf 1581239)) (node (lf 1826971) (lf 936842191719497770) (lf 1826971) (lf 1826971)) (lf 878288798419763216)) (node (node (lf 10551960965571011592206) (lf 1080969475228434476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864796144299327646) (lf 14160920680) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 129757741613220) (lf 8781442903887011250214) (lf 129757741613220) (lf 129757741613220)) (lf 878307492667850806))) (node (node (node (lf 40134926016521) (lf 6715326495137909162008) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 1004407179635572744) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 6567680478356856487948) (lf 114912724082829) (lf 114912724082829)) (lf 14093884496544365527102)) (node (node (lf 711647915559436422) (lf 918833285130780700) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995944592) (lf 950373880517230612) (lf 105564995944592) (lf 105564995944592)) (node (lf 8855446076609906966672) (lf 6494019603950962294798) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3260741)) (node (node (lf 117108257235091) (lf 1080966175753977886) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816351084699) (lf 950363986388828202) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 104464342908990) (lf 6241755165) (lf 6241755165)) (lf 864780748853870616)) (node (node (lf 106113677910161) (lf 8265006135112823734324) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581217) (lf 6272532570977943535624) (lf 1581217) (lf 1581217)) (node (lf 7449960491) (lf 936842187961401386) (lf 7449960491) (lf 7449960491)) (lf 954870336271843392)))) (node (node (node (node (lf 1204363) (lf 774698303697944592) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 1080977172481032246) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 6272631650169745866760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080994218402152652) (lf 936853183077679166) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2885787659) (lf 7600923333064909127704) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 950363984375562252) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 8707601870102859120652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3178773)) (node (node (lf 79724190736521) (lf 900825483422728220) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 14966587496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974919) (lf 747685509006147604) (lf 974919) (lf 974919)) (lf 3514795)) (node (node (lf 10671546503) (lf 1008908577555300392) (lf 10671546503) (lf 10671546503)) (node (lf 532525) (lf 1071979318672736304) (lf 532525) (lf 532525)) (node (lf 15101206689) (lf 8707610890496253411364) (lf 15101206689) (lf 15101206689)) (lf 16107462684))) (node (node (node (lf 9463472261) (lf 7084324422609508073488) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1080976073640476736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 7231889363602151653384) (lf 57729796874249) (lf 57729796874249)) (lf 132507192107217)) (node (node (lf 81000834017446539126980612) (lf 131951998779420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259855) (lf 950350790370050062) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412361) (lf 8707745985290935238668) (lf 53331750412361) (lf 53331750412361)) (lf 3178789)) (node (node (lf 97317584773257) (lf 954876376337989660) (lf 97317584773257) (lf 97317584773257)) (node (lf 11437512784544503578646) (lf 950367284521107492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 765703206855852070) (lf 1007709) (lf 1007709)) (lf 3187075)) (node (node (lf 720660063086346376) (lf 16107159592) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341815) (lf 1071979319612260414) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 7674728330355460833316) (lf 1876069) (lf 1876069)) (lf 16107724840))) (node (node (node (lf 10134560903) (lf 810731499300290584) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 950337595827666952) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 882780301540491272) (lf 15772278987) (lf 15772278987)) (lf 7852433461)) (node (node (lf 1171471) (lf 864785690750451740) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 1071979316391034894) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595473) (lf 1062937482520002574) (lf 132505178595473) (lf 132505178595473)) (lf 3506487)) (node (node (lf 12013756563) (lf 6715389548831227346974) (lf 12013756563) (lf 12013756563)) (node (lf 1482905) (lf 950367284655325222) (lf 1482905) (lf 1482905)) (node (lf 2056395) (lf 93469226729514) (lf 2056395) (lf 2056395)) (lf 878307490117713936)) (node (node (lf 88521357615255) (lf 7084369478396991160372) (lf 88521357615255) (lf 88521357615255)) (node (lf 105565935550622) (lf 130856044626030) (lf 105565935550622) (lf 105565935550622)) (node (lf 7449927719) (lf 936839988938145830) (lf 7449927719) (lf 7449927719)) (lf 1008913531129298998))) (node (node (node (lf 79791760605869319544422404) (lf 954846689523728408) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703013) (lf 116007604387848) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301381) (lf 8781289767206029213708) (lf 121510062301381) (lf 121510062301381)) (lf 1974465)) (node (node (lf 927828394321764486) (lf 131953475354652) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1080969475564863632) (lf 116008409792532) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1745107) (lf 7674638246268285353998) (lf 1745107) (lf 1745107)) (lf 3424585)) (node (node (lf 117110136283269) (lf 8265006123018195828766) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078618) (lf 116009886089258) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 936856485370658884) (lf 14832804045) (lf 14832804045)) (lf 107212585287704)) (node (node (lf 864779649745617040) (lf 1080980470881746996) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630403) (lf 7674485120582419595272) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 8781451916583824146480) (lf 15906726059) (lf 15906726059)) (lf 105564056043584))))))
set_option maxRecDepth 524288 in
private def p23351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8920a9c01f02a609b410c8029185209d41468e96884711f4247856482a700a40ae8c09000a0c440a98011003e0d943518e6b0d12318c2118c67005230a401c820b0b9a089436186c50e761cd437186a102da0ea40d283e306c5108e0e98c1517d604e415080d48633091c61a4317858a08e461a40058d4600a4614800504321b2c18c8c67062e057460483310846194a365cc6718c200a46148345186a0d0c62b833d0846001410c82471d761b2c18e801f058a0b4c620863918c91b2e2da80291852082c35f873f0d9631841238e4d00b60b145ff8eb91881108e0148c290432108c35140058d4608640148c29000a108e1458275051a2fac6208c63014a17fc761400598ce1a8c10c8ec1000a108c18f8343068a315c61a82c518820a4c05282628847007c0088c15027203541508e7c8013122c2b240059d8200a46148009186a00141238c60801308641a2831f003208e2002cbeb066a30240e98ec1005230a41058c670b9a0c8401c82250d861cec34a86a304320014004826b003e0d4c18f400997d6310404f80bb0206310401482c9058a319462b83e905fa0bdc32082ac800b2fac19a8c0903a63b040148c290416319c2e683210072089436287350d421b0c39d86950d7e1cfc36586a31d8e118c00280bb02063b1462082c9058a319462b85f907d20ab417b40058b6e16a40148c290072086410580050012027c0b88c410a0e14243018c5b18ca108c2ef8011046e0cf418f4ec78186027c6208ec58bfe39f2761c29304d13b063518321066a30243298c669d7f10b401347398176040c17e46538ca616d42d580291852082c2e68039044a1b1439a87390d861cec34a86610ce214246318c5b0c96187c3108463091a0a545f58c4103a6398604f80c288130fec28484088d4731243518e61068a086475f82410bc6319415b8c4106da0b0462b4ebf80ce2ffc15a8c4106da0afc62b4e618d460d147308c489d7b08642d785b50482006418f4eb584323ad2730c2191cc23ad600b801f048216c418f4e6184323984120801900ce0c7c5ff85b5056a3ad2730c5af0bc609ac63282b718811a8e6248219186a0aec73082bd05722ffc6328c5701521a8a75dc20b0b9a0cb410f4eb9815209aa75bc09d020e02ea75ac26b188108fe036823e9d6717942984eb1805230a41968c668e4b1cec392468583a2073c013400b8d0a002a757c1cf06fd3a062e986209c631cec37147338bb617aa36ac6050ac91a1e1fe848d084516fe1fd85cb0a12102a23cc48908f21592014cc670ce2318c2e98c670ce2318c10980290caa314419985be80533a040268c0918ce014462d850900922fac0e98029001e38c4757822706663144108815502e21a7c34386d506160dac3998c409d5f319c3388c63042616fe2df822c8d571cfc36a468f835e1a3c3554ead8abe125a751cea30da93aae0dc83629d033a0473f4ea980d214c2740c5bf1d013a9e1fe84228b7f0a642df4ea58e6a1ce2751c73f0dc13a8623180d69d3f08e411d80170b5e09aa399c21306ca098a2dfcc410b7e312473082b50e66019c5ff4733988216fc62482131cc20adc11e85e318c91a3634687329d3b1cfc3654e9b8d9a096a741c21300a217541184e3198ce0c842df8c4904260c9c1978c511812013411885ab1c620d141a18e8318ad3a662fd85fd0ac93a0e15c8c348b7f3a0c2df449b84263a6411785a70b52126a74cc00d001e08f42d782669d2f318c6208e958bfe099a749c155060939be1628c4105a60b447374e9187fa01442ea841e9d1f0ff402885d508411a8e1b686388d171a2c35146cd8e7e1b32115c2130455126e11e801704cd125624d854d09293a3622e84969d17030c744c7310d331c4c34c4e878066074c1fe809f041e0dac0aa825b0d9a1a1c349869f018605c4231850708453a1634a86f58e761bd2741c29f1cfd1a263388c668b7f084c73d8c5b1d02003c0148049009a2fac60485bf045a0c841998c5118ce08440aa86550a12074c0b8869f0d0e1b54185836506d6098c62045bf809a30240248beb0052003c1fd82130b5216fc2e98c6318ce11ac284840b0dea1a2434a82671882027c13e81d301853a06109822f0ba639fe6338e7d8ce2318a73dc21300a217541174e798e5e39de39d86c29ceb019c11e4e738b9200e41124e718c0e02bc1344e6f97fe31940548e6d8c06099a313c57b0b41188e31185a90c4d03fe3a386b481fb03f400b80fe9cd730a4734c32b1811317e1fd803d0816101c62f84390a12302262fcc670872317a733c0af0ac902ae05585649ccb02a42ff826a9cc7178c2fc863a9cc330d462482b11881397e32782fc9cbb162c72dc4ff0a6139661258243185539162c68e449caf180c31a4a9f953e2a842984e558c0a099a729c66b0cd216f2728ce3d03de393e0e580269c9b177411b45f18e2e17be3a1870c8b4717c42d185ee9c97072c058470f8ae6142c0ea870f0e7a1ac2724c45708d91476291851d0ce9391e2c6842908b2133c2574e45885212ca721c4291c83162c26b84ae8c73180c13546378c7216bc31b4e3f8cea0df635d871f0e9d0dee1be856306f538f60cd81c903dd38ee0e681e89c73160c29985690b2d38de0c881d89c6b15ac264846c9c6715ac2c184c90b2714e42c940a78146029c2b24e3182ba0c6a717c20b0441) (q (ReplayFast.packedGroup 6 0x85473a46e3842e1b8a72ac2171cc9314610b8e548c73085c31c4233842608ca118c2130461106e1fe841a88430ff4210465d8a0619720b0c50502c108b6109822c845f084c1174241842a0902131c21704c516862c585a0847b085411e423b842a08ea11cc2150471144627f85108a2b13fc28a441d87fa107220fc3fd083d12be2c684ae886b0ffc21a426b842e09aa132c21704c909a610b826884cf085c13344b18b1a12c2256c58d095912ce2c684b2896b163425a4c29805230a2002c00518a10c7610c831c863f086418f431b84320c6a0f6c58f03d9079e2c781e69c77163c71d41e98b1e07a20f5c58f03d53bc61ea8ef08d13085c3444e71842e39c224dc291093538f62c78e3c9e4f064c0df4f2584a6114c73d8d3683df163c0f74f238c562742790c42b0a613c7e20284409e3b075c2a284a09e3710a426d84509e33063c2c9c5390b0606bc76985929e27116424b468f8d1e1c82787c03f011d3a6e2c684290a61317e1e58ee093a7163c74d45979e2e165a4e0c50917411c362c5857d09c216822cbc9d313aa165c38688828e3f160c38f470d82ce14cc2c184fd0af2317c38b87430e1a143432f89c10b060d4c76a818f1385165e4ea89d30b2e05ac78745978a6615e42c185970e2e1d0c38684fd1e26143278bc67d13ad3c560e0837c9e27197c7874f11874a3c3e1af89c09d87160c7614f0d81d203b40134f0b8b06165a53dc1c10de107d62c581f511851d1e2c4818d03b11cf653d83e68dff1cf437f4745832a07c404681be8e771d1c2c387450ce91b5e39d86d68783199c2c383c10cc619d2784c56f0cce070c1e38a7d94fa146c28c8e3e9e033c0441f4ecd8b1e10a426d8ecc9ddf199c2c38eee819f033c013450b89fa142a783c2e30e713bb62bb8eec9e0b15bc0e08ed98b123b62736c2171cd93c0e0e8845d0ac938de2c483cd1c6d3c064e780d9016a13246454ee38c960542378c5891dc51a76378869c8e0b1d1c3824e95807e03520d8c2171d29069e0d8851b034d3be61e58ef89dff146c28c83408a1f13fc28746e589fe1b9238fc18f1da91c7638e871f0dda3bf61718efb87760f9a77cc23506813bde26c8e449deb0b643a686cf8e6e1b3a289c4ff0a2538fe2c38e3e9de705fc0bc80269de3163c0d081cd03dd3bbe1e286749ddb02d40ea4eeb88b21592770c5830ada19947704e3f9c7e0762718c58f1c611c460438081004d1b6e3a386da8a4b1d1c38885249d2f3a5c1f34ee98a8e3932377c6f10ddd3b9e3a687078e6e1c1a772c075035d0df62c483cd06f93b8e1e48e369dc319d473e85968a2705f428940a7814e009a76fc4df09653b5e03a81a89313161c3318ed68e731ce433f89889db7163c76d437d8cca0df471b4edd8a6e132c2ca4edb87a238ea761c56f18bd1ad637586ed0e8e1c7c35a871d1d8607621b7c4ff06dd3b6662f818d0e42076435ec6f10d7913a62be84e90b413b5e1e586748dbb1cf436e4ed58ade14e462f81ab1da71c64354c73d0d510df61be8e4c9da31bac37687470e3e1ad438e81d90a82165a53dca7b0e893aae75586b48c6b12a431a4ecf8b0613142ca4ecd81e212ba765c4ff0afe144a764c4ff0a25143e206850e9d8f13fc28740998e3e1c7204bc097001a0262762c58901c20772761c51b0b2d3b0603a84409d730c341bf4a7d8b0e29f2755c7470e2929f62cb87150e8e1ad43a28a7c9d37072c07481e6981314d427e8c089d2f1c7438f86ec9cff199471c8e4d1cfb1c54737c7470e89261e2c38663076e19d239cc739130d39362c38663079a19d2718c3d5034238ea62fc5390b2d316e2148450986b02d403a8be28be313f4299850d0be238e2604c50d03561c343a186a694fb076429186748d771c7c35d46af8e861aba53dc7470dd5230e0ca8e3a8c4f162c31347398742230a37cc4270881088601e82208dcb15fc20685108dc7029473645b98c0618ca11fc2150bca08fa0afc5b50b72057c18e46cb8b7216bc030823c8d87029406a46a382460352344c5ff014a0a6c13440dd815a159206cc0d9001e0372329c3a91c621b0a310c5ff04c917ee2fc82ac88fb019429844238e6a1b921ebc64507de0bf21b8c1e507ad0dbe2bd8512862f02a41334005800a0d1461a834318ae1a8c10c82c51882319c73782951cf9054e0278186800b39fc002821902a6108c1bb836f1882315c16582c5062e2ffc0338c3482a7054c00283650d4608640148c29041617ec32d837906e20c6c6208c5706420cd413a8c0918ce00e42e682250d861b1c39d87130d2a1b8c37c82cd18ca190423e82a117d61b2c0e983a907c61ce223ec0291852319c2e686210c4617442318c5b18be3182211c6a3043200a46148a7b14fa194c23184790846316c5f585cf007a1b2c726847d1c9a00a4614803d0b9e0fec0a9820b1d621a2411285070d8e102c735c7130df13936014828b185111f60148c290416030c34a873b0d8611f2365c09b013e310414a8e948d13074c6048c15066a06e40c24653800a0d94351802918521a24136829505420e046208beb07d200d404f86cb18c2194c361873b0d2a1ce60148c29006a1a8c39c81d31812305419a8eaa8d970a5462082a117d6027c0148c29006a09b4105864118c2319432985f71d361afa344c6a30c96188a329c02918521714105847d9d62) (ReplayFast.packedGroup 6 0x3e667cc8c9704f2368a7ccc271050a32524b6cf97079e0f144b64f9787920efc1e589789f2b14fc7854f938cc606260c485948467174c15182329f23063c0d54baf86fe31441bd4b51801e099a59ccb51175e0cb459c4b51864e0c8c5a84f8f853606c27c6c5410a7e38fa7c5c25f0b793e266368bf1022233527c3c42909b211420b2c1650b053db60b281aa8e7706447b641898e761c520c2c189002206127c2c1670b053e0e275814a9f0302a40134f7f895213e2740c5ff1d013df61e78a7c9ef702941334f799dd21c527bbc4d309613c3e0308f0e9eeb19fc4754f7381ce075a7b8c07702353b161e78ec49edf15a42ca4c5f8cc6317a4c4c66513113db61e48ec49c6f181c05782668dbf1b7c36e86bb0e9638da7b5c1c7078e199c53e4f69809208ca7a8c0e31ea2128a7b3c0e303ad3d960398f189ec71bec3644f618ba2107a7aacf5503ad3d7e05080d49ebb10a42564f118132166220ec04b08393b7e2b084969dab109c3e24b1d96022c141238b1c880b15a429984c5080a3b5246fcedf0a19139e2738f1111bd3d6e3318e749eb317547534f579b0a351c1238d368e371c1c38d4f558a4212827a9c4bb0f893d462a281d69e9f02d479f4f4d831a07047a34f359e6a1d32796c4d91e593d2e2b881690cbe14327a4c59f04113d1e07081d69e8b00640c04f438e0e1ae27a0c045007e125279fc5770d5e1c040ea854508d93cf602380d49e77150c3394f398a8e161a774c0ff1cde38de7748e369e6f07341868ef106fe0dec33583168e4717cc2e085ed0c1e1c4e38987229e6b1c1c2514f33839a07ba798c01f03010c3e0ce830e9e5f02a47364f25879a3c947264f2d885212ba795c18f035d3ca622e84929cb3116c2b241a383463962792c74f1e471aec0ee4f1d879e3c1278bc71501fe075a780c6730a4606a277cce7d1e153b7e2f787171e153b762528ee70ced3b5628585ef0e2e1652749c19b004d39d633285869c8b07b44ecc1e7039a0f624ebc0b1004d0c3e187816093ab116425649d188ae12824e7c545094127360cd8160907f20fc0d749c380a21754119483f8d521c6418547c78e2a0c2a3e2c457093d165e2b78e7489cf237c2cb87c5107e1f1c27384b70c4e27542658f010986273420689d1110710a422544e78f8e1ce444187c5107e01cc46f85790b2e13fc4e189d713b2273404b84e7139e036405a8be289cf14ec2bf84e709a627544e88e75084e1c6437f84418882100c76349d9907e01cc27684e313aa273c06c80b517c62a3c2238e450a61270e3e3873911061f1441f807311be165c3138c1513aa025c2878f008f8f1f1478b82088f8b220c46f87c7139a1f1425b857913b2275a3e2c7c511be165c31389d50f8e27344e184c5139e1ce444180791d263b4c7614ed180ba018c2574e93834e27260b18eca93871f1446f85970c4e275439c88830f8e273403c857909fe2c6c60a8f1913863a4c04a8041008a14523e2c8830f8e273446f85790f8a12dc4e489d989be13ac27989d1139e275422b84271cea1c54382849f0c5627624e4c7c50b3e1a0a3e2c9c913ae220c3e389cd11be165c33e89d913aa080c3328ec3097e131438a89d1139e39bc078857f08b23b1c25884af082a18a421887c49393275c44187c7139a1ce446f8ed1024e220c29d873900f2237c2bc85970cfa27644ea86651cea1c5438c8e6f0dfe1aa476a8441080627240d34ed5884a147c213867313a218a42594ed18a7601e42bc867d13b227546308c2904a231242c9812d0c8a148c5ff8c6505ae3b8274fc041008a1442749c1a31d0f018c2984e7388263b1a3e3c7c709e213bc3414e458316164a3e3c7c711be220c2cb89d71ce601c431389d50a7213fc76189d90e321aa428789cf1c8a12ec4e881af03163a6a722ce7300e21ce46c28e871ace04a43228d891c8a3c8a743c2511a6e069c73d89c89ce7189c4ea873908a63c6c20689d1139e12ec60a8f251b091f1e3e384f113ad27260b185148f8f237c2bc85971106275c33e89d50406276476186650e2a1c5c3828e6f0e0239cc093813f0106022428789cf0f8a18a43288e450c16274422b89c9097611c23e2c7c50f8e19dc33983ab0cc61cfc0d089c29393074c1ca871f13923bc44e14e7388a2114c78d8425081a27444e78457097618ac24f4e59833a009a728c3251d0d1d0e2c28f1c8b07160c76a47418b063b4235ac5830d691cfe2c78e508e1f13f438747378cc63be22f8c5690be11cd62c68ede8e5b160c76e42218b9e0882310c2150c411ca610b8e9e8ceb085c310459b849239622c4c2111d25101e1058e7283b716240ed430b8b06166a184c21106110c1e1088306860b0844185425b84220c12107c20f04b50fee1fd840688170fec205421f8416087a112c20b044912862c284a08a1b13f428645998b0616622c3c5870ce9075e2c481d683bb16240ee46778b0e19da339c5870ce519ee2c3867a894f161425344a58b0a129224fc585093d128e2c284a28447082c111421d84160872360c7410d811c4e3a0872c8e071cdc38147018e861c02374c6e90e511bee37486fa8d231c4c34846a18e6a1a82005c73f001508de2ee820d841a08da0ecc58903b139d629c85958b061652287c57f0a1d19e62c3867889d3162c27448c38b1e230a2dfc03b0b7d0c5e10b83169ccb))) (q (ReplayFast.packedGroup 6 0x16342c782ef01c203944be83f11649096e2c783e300b5001e052858d0b1e407c0038a6d0576298407e812114c9001e31c86030b1a18ec2ec901f0cae001c5b38b63041b17242f5400786ca0c8415d82b915b62b3c56b85c906da17b456584370cde0834003825a8cdf163c19e83df07c60d6c1778103012d195e2c6858f0bbf017408044f5800626b413683210bbe195c337829b09ea2e3a10fc21f0b8a17245e94b8f814a0c8415e82c305822e3c5ca8a6115b600fc2e485f305de087c08186c90d1a3a843074b958b1a163c07e9005023e29b227ac29b0642195c136858d0b1e0af416182c1171e13d407e810305dd13d6017821d0d921a342c6858b15b617242f982ef0c1e040c5c5846309ea10dc4d98ad6971f163c1f18b8f1582016c5674b8f8b1a163c07e8121200a2c1a5c5c58d0b1e040c08b90148cdf000c33785de936717142ed8fb3043d1b4e2ed85ec8cdf16342c782b7057a0b0c5aa8ac500ce028408046598206035a32bc26d0da639dc10f85c50b9a17245e9829b056e2e2a2efc00305ba402c15282bd05862a5c8028a8a846f162c02ac35d0d05000e4d683210a5614b42c790290006408c35f8e9d0cae0a4c54f8055152e0fbc02dc34907bd0156149858d0b1e0154545805b05aa2ac431b8aa905e608dc19e83de80ab0a4c2c6858f015203f408082f105ea01541ef8637067a2ac42ef820c8caf000c814858d0b1e195c5508b7920422efc1679013159d195e1f781c58b1e26cc1ef4003935a402c136858d0b1e2a7400182a716e62e8c36486e9038a2e7c1678ac70142040403382c916ad07162c6858f0bf218dc731863b173218fc5ab85d90b8a17b45ca82c7087e2b1c53a8157823e03f2001d029153a26b4136829b06422e742e4821f0d8e1a4435f86ab1722055c001902b038916960308026838b163c4aa40038642162c2c783e307be0f7419e836506da2e3c12d8003000e2c3c1028203020604cc0d2807b14e9055e1908b9d0b92087c35f86ab1d3a2e442c6858f0cde0f8c1ef83dd067a0d941b68b8f060e096c2d286570cb2001c0ab81c5041a2d5c8028ac71c7e039c4dc466f86422e742e4821f0d8a108c5c8858b0cde2c3c1f889a68cdf2e745c8858f0cde0d94816466f97220c841d481c10ade19bc5878a7d07e226aa816c3dd20570fc458750298aae15541d5902706fe0c34814902b079e2662815d0290b1e2542814c58f07960f244ae5027a04e26841e790270b1e254a813c3c50786163c4ae4ebb85a62d5c80282d7158d2e8e75d8ba2a04709b410f85c50b92408a812c99b12a60ef44d046418b1a190431b502397a60a8455450218b1a40763228636a027048c07e4b4386a2080a4d9d01307b926b6805901d152626b41ad8b310b16163c58182050272048459a82b5157925b62c7896c8c2b18542de49ad968e1634295858b0b1e2c0c10080d1027604cc5a1845114d210fc4d989af097626b280ed00b15260a4c59a901d200a2af480f82c3169d407e2c69010a03b0a4c2c6858f203a2af407e81211605407659682bb166940463019010a037190c31b5019815218e2805d00b0b16163c1fb901786be080a809c5570aaa404a80ac0fd15a53dbe2998f6ea0270c341c148cf9e12233a808c5e30c75403e4d389a50976268a806c2bb16a9402e5478297053a2c2c58782b7164a2c3c15a82b115722c1c804c5e31cc9401e01a821ca00b16342c780a900ce0402742cb9116e60b345cf4961878a0f3c4b040bd806e0fec74280bca00701b403384aea003174c14c86249fff17fc14a83169ff717247fd8e790c1d3ff62ed85c51f663fea31ac5f90bc618fc31a4ffb806a38ba748c4491d213fe631586769fef109c25f84a08c2f18bc21784ac882715fc22c84d30c2e104c2484ff58a6e12fc2ca4ff385860b546e84ff18a6e0c2a7f7c4df05ea19427f6c89b0a1e2272755c5170a42165475581d89fd706841e981f703d93fa63a6874f0e0e026424f85170b293f9e043817b037d365e132826b014a0aba618c2970092036a52bc43914ad307661882510496095460e4c319b2e094c1238c309b2f365c6104deb9bd609c413f8da69bd736cc13a8dea9fcb3f94659827f19393f9614582851b653f8e60b8d49048a34e27f0c04101293f7e7ef8279051636a27efccad04ea327a7eec00f003e060a7edc5d3045d36b6123824b1b593f6634e8720823b02d408e4fd7809208aa7eac60304c9365e1268d969fa7090c39c4fd18ba608b27e7c4a31f9b14f42ca4fcb8ad61652767c56b1d9d3f2607a80f3004d3f1e02680510a213e367c68f799ef23c2a7e2cec71d92013c0c04fc38a9e15441c04fc19c7a3efc0f7873f0ac210c42574fbf8a5e067c2578fbd88c2009a7ddc4b3096214bc2b081ee9f730ad41618d5c9f4f0aec6a64f0d808e012c2884e4f9f4e3c347d381ed03d6067c7274233809208ca7dbc0a101f53ed629c8f0a9f6717b437486c89f6335841b58d509f5f157c2484fad839a07aa7d5c43101de12ba7d4c6631dc13e9e0e4819b03d117c632f85f091bf15a446f4f639ec60fea4e6c1c913991c9e2f6807d0d221c9a7d2c18f02c93e8e25484f69f4300fc06b4f9f897615c622b84a282d305a42b84e93833e3a4a604c4ef08a115c62b88c089f3b39dc34a4f9b854a39541574f999f3209fc13a828b194d) (q (ReplayFast.packedGroup 6 0x19c1a782388d8329dc12a8bb88c7f155c2aa863f0d1a1b041c0895d000625d4368824b1772254c5c0497580ce0d4c11c46d18aae15541c08b5512a62d72360c95d0c7e000c80280a90cae1b4414c86c10492092c540495d8c7e1a34179800312ba40140548b570cae29d41268b9892bb2e442ab855516e60e044a9c3691073001c2c78975079e28b2368c6d10486092453446d194da093c596463f85e60b2c31f868d8b1e2a1a31fcac7159e1a3415c863f203e2b02346cacf05662b12179c2cb0d1a163c2c682f501fa0bcc4bc8ab88d1b0b2c2c586830b1a163c17880fd07f22ae2165c6d110720b2c2c689530d1a2de4167901d177d1a3613683210a5614b4148829505262cf45dd8a9f0b9200d41128a5d0c9e19143648bb5177e1a3423489598be6183a4a9c58d05e618dc5df82cf16f20a541d7483985961b442c682d7119e0bcc31b8838919f163c46783bb078a0f3c1e58975106225ba467c58f119e260c00383b3106225ca467c58d0772039c524483987f22c92165c6d110720b2c15f82b516f10b2e5c882cb16e520e636880df0c7e407c41c8b5d057e2d5a41cc2d105762e4241ac58b0b1e080a418c5570aaa3ae2368c58f07d62a1a360cb670ce22dba337c061047908360308238838b07141068b2d04a22d8a106c24b04862d1a0e2cb351732091c5ab40038006071410688350cde20c436886c107e2163431b80b30c860532360c1c5041a20d436886c110722c941618b0e907307141f8820c8da3071410683f11072163431b86d1164920e600180b3041a07141f888350cde20c42c6858f161e20e4080865700ce05445838643057a2c9241ccb0f01520aac585863d056e2c92418c58d0b1e03f4418883901ce1b02337c58d0b1e040c33780fd0d8120d610681c50b1a163c17882f307da03f441e866f15711b462c689bf0c5626da360c3f115710ebe5dd8671178108360e2820d0aaa155c1bf830d075d01ee082805700f50ebe2c783af09eb13d44ae83c9133113d61e783cb12a10ebe1fb8b16841b071410690270b1a163c27a8acf075e19bc4ac895d106218ac1788bbf1722407c4d643af81ce0eba27ac58d0b1e03f405482f10c7213d45df466f8b1a163c07280e112b108360e2858d0b1e083417882f301fa18dc33786c1158a0b5c5c346c1859a0b2c56f466f8b1e163407e8b79159e15a61678bbe841b000c05982ab0ad219bc1068b788cdf163415982b905822d547318b868ad316345c88b73058a3a147318b56875f16342c5858f136a25644ce88cf13710c1e0818200838b15a418386c1000602cc2c5858f038a0a941d790170da10ebe2c7836d07b9071633781c50aae15541c083af1346268458b466f906a19bc4bc4835852a1b04001826d0b1a2c0c41a901d164920d659185f312a6297231fc63f09eb13d41608eba89eb13d45c8463f95be2efc15f8b9e8ad316344d2858f12aa1b0400180b301ce29c431f82af106a25e42b44a718b1e25544d583cf0d82000c05982a5038a20d44d1c979162d18fe14a86c1000602cc4d143078d82000c05983070c7e20d44d1c2af0b16269c2c689a51356163c4aa83cf0c5626a430d89a30cca15b422b84bb133f3fa433b483585ea26a231fc3070b1a26942c78955106a25e40718568860f155c2aa830712f2267c330837f1342000c05986c1054a0abc72a83af0e5218fc5c849ad85762d724d0c58d05ea051409683af0c6e2efc5da8acf093a26da4cfc58b060e163c5a1499b9f3a02ea4bcc58b0b1e0812183c3071625254e3278ffb08d22c6a330c58f07bd0c1e190826d00061b0458190070d8a3a9435f86ab165217341d083068ad303f455c43078caa162c2c788d3115a235c4a986610ad23dac7bc830692a714cc33046c18aae15542c786c106662a1c1bf46d1961e0f9458b46c18d82266c2c589a71356163c4aa8f0911951b062c786c1071222b42c588d311ae15b47b546c1875e23244d0858f12a6162c4cf856f078f07043328a7c875f163c812858f075e25541e389aa875f163c1d783b112b919be17a8a5c8c7f2d7415d8ace89eb0b0c15e8acf200a2d72177c3c3078a260a12dc5e30479083615b858d177e0ac47318b5c800f163c1dd83b9075a25e2001c9ad201609b4190858d00060b7427a8007005e087436486e904b608341578ab10bfe2aa42e286370c7618fc2ec829b1549083600184f5000e16342c7820d0206042c5c580fd20362b7a106c26d000613d40038321135a00bc10e86c10da2402c12d866f05de0f8c53886030b1a18ec2ec832104da00bc10e86c90dd2083214dc43f0bd9083614d858f041a2a1e1a983de94e3163c1dd83b912b908365dd820d177119be136800309ea001c19089ad005e087436086d10cde0bba52ec58b0d0519be2c5858f07c60f945928bbf16860f7a12dc2dd054e0a942c6858f04b6028408080fd00ce048458382b11615001e27a800305ba402c2c6858f000e0a9c152825b0142055c0808a7100ce0ac4536425b8b1a096c731866f158a0ac4560466f856a403212dcb87056a2b7a0abc58d0b1e055a10fc10301f9001e27a8003000e0a6c5588a5d0b1a163c7318a9705762a2c05485de800f13d400182dd135a402c1368321055e029410f86bf0d921b0474e86ab0dd21b440038a870cae2b7c15d82bf16d62efc12d82bf177e) (ReplayFast.packedGroup 6 0x127a21ac063088a10d2467c1cd03cd220622b8ff6907337e41388e10906f15ec763458b89ca162a418c6330969202e31588168b3713c42c54569983a15a42cd8d9d049e30da402c58703b3148c0ec46c180e6164a344c21b051a3f7a1b9c3730ac91a1e6cb82a68c83190425d84c51009190640584bf1005162e1fe83ff011a11322b4cc1d189636cc1228dd287df0ff41ff844a878714041ff81990a6103ae0758461095d0ed626c8882875f3b0c73e83c0869f14fc2a38ed885d71c547378ff885af0b5c13f828d17390b5e59a828716950b2e02585d10d0d000e16b8003000e139c16589a305d62cd413a828d16e6088c5ce42eb85ae000c00384e70596268c1758271050e2cc41118b4a85d7000c003827f09cd0b2e00182cb069e08bc2d48003000e139c16b8267014a266c175434f8006001c27382d70b16163c024901705d72c3c1428a8e8597000c00384e70aae15541998383069e0b2c175434f8aaa0ccc2ab83830b1e0ed2175c5570aaa2de41c0868904f22a8216bc2eb0aae155416b83ab07020b2c1a7858f12da0ebc7cb83c314150bae175858d0b1e0fbc56780fd025a2c5a175c2d707de2de4810856885af000c1f786c11ffe17fc320826504ce20c400b82d7159e2efc16a823916b90b5e16b86c107de0bac00185ff04ce003c7ed80a507f220e2360c2d707f20fbc0018b1716460bac1ad828f151e029402486219372099a175c0030b1e18844b182eb10622582310c003079e0f0c1e489cb1062271a1d7c58f1f2e25b44b94337866e0dfa175c58f12c60f2c4af42d787de000c17586210dc60ebc58b82d7164918861758003000e139c1f785570aaa18841bf83130d8217fc13380230c8220e42ff82170a56126c2e985e70b791b06001800709ce0ccc34646218006001c27382cb04ca2a842ff828f17750bae4bc81390006001c27383ef0d820bac24d868d0c4217fc4188267002e08e2360c58d0b1e04b44d289551356039c1e78ace85d7000c1f785570aaa0bdc09f82eb0d8220d6199837e8d83098c132800f13711a364678a93051a2ab21f7c3ef0d190ebe2c6858f20250d6e591828d16050bbe10c82170705088e0528f8e838b18242de4007838a0d6c1f18003000e04e417b4007838a0d6c1f18003000e04d417b4007800e07141ad83e300060be417b8103027a048c17782eb0c9619141d78223165a2af416a8b4e844714ac22883210b922c6c532802f04461b1c34886c1087e2d8c56b82d517a91b062c6858f12ae26bc03e80e700b22b021d7cb6717b60b5456d42eb85d62cb45a3824d14d10bae1758a6d048e2a02175c24504a62d8a003c00707c6000c2ab85550b1e0d4c1ef823b047216bc00b826707010a0e09a8f0e84df018404741c586b6000c29581c506be0d4c36083af04de00fc0308095011e090409b85a70b5e178c2258651091a1892137c6c106be0d4c1d781c505de000c39c83e30a5620d4587828304de2c7c53282eb0c92401458d8451029e10fc41b46c1838a0bbc1a9820d05e70bcc360439d8b5e099a02dc5570aaa163c02d837e838b0e741a9800707c6155c2aa858f038a0ccc4d643af8b16163c4cb8881137a256c4df818f0a720ef43318f8c873b000c4ae400787c6163c1ee839d06b60f8c0038b17106a06f453b83af167a094c5dc43af8006012411785d3075d1a2652e8bbb0d122de413a8b3d14e301247ed4a5d84f60a345bc8b3d014a09a402489b98b5208ba1cec0030e720e741c388c8936b04e4102426f84de2c0a4d0c0a504c509be587826f16151b9e024822e87b704cc10243b586a60f6a141cb0316460a0c587435b8dce0f8c2c5858f06b6405c55c435b87c6000c4dc82ef06b60d441da8831000d20e641c8a8e876b14ac2c5852d0b1e2c5c54f8b3d136a2974103435b85de26e400185570aaa163c1ad838106fe401419a89a1151e2c0c5728b1705160ed24d0c33507c6000c2c78979025a29c41f28a9d15de26841dac1d3076929c6295852d153e2cf45ae8b9113423f4a1adc2ef13720f8c001852b0a5a0d6c58b8a9f167a26d44bc8a5d851629dc0968b91049e1ce2177c9b907c6155c2aa858b0b1e0ccc1bf82ef06b6405c58b42ef87c626e42aa855706660dfc2c5858f06a2080c17749b987c61a324dbc655060926d62c5858f037a049c10349ad87be0dfa4d1c9a1153a09fc54949a185160a1459a499d84a20a0439c46e78dce0f8c4cd46d1806a1b424cdc58b0b1e405a4ccc043045d233e14588ce92eb0c341ef495d873e1ce24a9c46911c5233e1478b4a90730a2c58146e787c6163c1a983df119e2c5a1dac8af076a236a179c2f31502093c5a342f384a20bca368c99b04491b0659a8a7504a62e621adc58f06b5195e32a8155061118fe030824086b73e5c4b6800714310bce12a8a6885df0b2c58b42d785ae2ae2165c58f000e0bbc41c42c58bc608ea11bc6990dcd000e001823682af019c11c400385e60b2c001863f0da20b140ab8ac107d60ae45674157858a000c16582f30c7e1b440ab83eb0d820ae4536825516c5055e00181c50452089c2c7858d01fa055c32b805d025602a4155861b0a5615241ad8339012a3b24753844a858b000c16582f30c7e1b445638b571732093453a865701520fac5b982c517211b464a986d1158d254e3688ad704aa29841a7820c8da3)))) (q (q (ReplayFast.packedGroup 6 0x1b6036823c8e830e8441446b58dd61d0435a8e6f0a323ce241dc0cb01a6009a1c8c3890721071628085030ab2156c0e2481d903a20ec03c807310ad207640e88a89d57119421d83fa899b12742664407851a101a73cc36706d635526dcc5f5041d34ae30d84949a5339e411249d993b20f7a693cd271ada3e9c6704d279a4e0b0c16a8d409a4f335415e8cd0865f005c0078092864b0c94195832d064634aa192cd27064a0cbc6dc4d279a4e0c9c6944c95821232225bccfdf051e09ec64a43098caa0c2253ac53b1dc91e6e02e8fb68def07240f346e58e0a03fc0e08b78889b13743cd41db81ce0ee40ed8eab14e9102e0cb81f101da079a029c08d0afe103437284e500a611340bb8b0701923ca20b7c16f0dee102a0b6c15502d93b560e08f170b311eae56587aa9d8b0bcc56549e592220e944f24ec1958e0aac1154ebf8b82177414d4ebd837a023a64fc0a904d5325e64f8c969d77074c0b84eb98e0a39bc25142d9846a0b6226dce6f0e0a18ac26d86729cdb39b475ac017047902ee01981d30175327e13f828d051632d264bcc9f050e0a3c64b4c9f9b6a0a1464f43418cc60d02441c60504c9133e26788829d3b15ac2648598970f132c5c344a3894a128c28f8f3a8f3703c43cd81f90a9a15442578b738a5e079a35ec2bd07cd151e2618b730e2a3a7435e44a783ba076c29085230a8a151c2538ee70cf53a9e38a851a9d4b0f2c11a8ddc9d470d2411c4e6386da18e25c7c5ff062d2e061de8e6f01fe398a28dc1dd03b6146c5c04b738e0a03fc5c74aad85da3dc24e7c6b916e61c1c28b84a48d7b1664185853d0d7926f64e7871515591e6e0fc89bc8cd7047c3cd46078c0e19aa750c34d06da3ad475e826a9ca309e4728495d8ada257274fc19b1f7d2c3e29b84cb01c62c3a304c45b0c11313e3388c4e9ba71c5453bc3cf14ed31862f185b897a706445e94a7781fe29dc6304aad81c6130c6e9830b0a8214f428b81db1e862ab235ec51b0d7929de0708a769d3b15042cc46bd81c61af42514e859dd226c2587c427161d39f626189ce9cc7076c0ee85470a3938fe2658ff09ba7130c2cc89cf0e29367630d84e3092d1d0e26180e30a6e1cb42138715161e1c143a141d981fe39bc33b86790a8e07623a0c3bd0dd61bb43a08e6f01323e5428e4cff85562b1c1524c619cde03fc1e7851d1d8926c638a8598907720ec03a89b0986f31e40888cfe98630f3c3328ff918621d3c28d8099165130c67fc874f01ce3c8a60ec6650ced128638d84a0951f11645474bdb80e606ba3a3c0990d763ed42a0874697ab14e40c683cd0cc63de41a785411c7d2f4e3318e3e97833c443a74bbf80f23c625ddc3cf1ff1273e38280ff01c607740ed8521139d2ee629c8b2896170b9c42244db89762c2a075c4db01d52ed622e80b097332e643a74ba388b212c237bc6a10ded2e7e2618a1e973b11642698496973302641854b9588b23dda209c4ff0b1a1164269861708252e462c68eea8a231054288483f899601d441f4b8f81c63d4429084a4971711642678f5c970f01d408d4b0f8d7203fc38387151f9a1282209c413161d2e062a0859496f3115c0718f5496e71ae407f87070e2a3f3a2a1c42f0e690c562a1849e82c30c540b04b6f98c237141228dde814f14a40cb80a6953f15ac54f4b6b86d635621c8c39109cd14360b3850c96cf059c2024b638ba23a9a4e5c4271fe21c543828f5282f705d44e5405382f6014a5aec219042e0dea5abc61b05ea0aba505c3cf03b51c2650580268d7b1c2435e81d688fb01a423e4b558ada3b625a7c05d004d2d2e27581509397073c4e5441d89061072310c049014a0a5c3104b4789d612525a1ce890c1d2cf6275814c966b1714112405388223a7c7868fc700a52cc625c8ed4965b1034229447588ea1592277c4ef0c4d2ca62b68f0a964b039c44049d189762742591c5d108352c7e25e8e48961f394c2b24347868e14c2585c51f0f89135e21484d708992c1e1ff8ebe9607131c7604aef8ba2112a4bac38312ea0e02572c43100dd2b062d38ac0906316cc1ff85b7080220c243fc4b50c8612ba40ec87f00ee207256bc0511eb12b3e19c804d046116ae2d485ab0cd92b2e11c823b00d63aca335c0af04d511ce1098217054911be237853d08e5187e56585d10aca19ac30f4acb8ba217f430f4ac78ba608c2562c5ff0c3d2b062d7861e956317fc1354aad81c61282554c05d011d2a9675183a895430d3418f4623853e188a54fc457097618ac7f486788ae318ac0728570953b12ec7e54a9784ba0e02549c4df09611cee07f873a951f10c425a4a8b8b1a10a472d46138c2616f205bc60d016e11c2540c7e10fc6009a075c42901d529f6306883894ef151c0ed4a759e861282536cdb504ea37b2534cced04ea33ea532c3ff0a0214c252ec0c7019a009a505c1771e4d272e18889c7832605824dfcdaf051a382a3d5c19700dd1e6e02e803f01251e663cc879b004d1e2e3c6878b004d1ea63d487ab004d26f626e85a0937315840f349b3833e056401349ad84a226ca32fc56f1ef105a632f8168934b063c7b6499b83223c924bcc5ff200125b6332898692c702946184961808608aa4afc0a904c5088629a8f4a8417082c11041f3832a07ca4aec665077a29f24adc4b3096210c47de41f383e63b6a24fc4bf084e) (q (ReplayFast.packedGroup 6 0x3ea1c4c209040a065479943379d2614c20fec427098212920fdc62b1db9075e333867683ab2e6c3388ba083873fd431587150e0a39bc79d849e8237059c28541199222046c48881c3112a075451081670af214d47aa8a2316521c5c2f7850b03ae160c08c41d783aa288448881c3112a059c29a8f5511be288a0eac1d50232075c0fe8f2683af075408c86270d0213bc27484b709ba285c5128a1b143a287c3328427077618ac7fc8ee70f89075651181d50afe287451281c3112a244429c8b290e2a15442a686651be6285c0eb8f1d12e1075e737811903ee136c50f80f103ce07ac29783ab1e7212d20eac9110d82070c44a8911144607544b88f05079e28920eac1190fc21f8c0ea89e51d9205fc72781f70d05075648883d102370e8450b41198236046442281c3112a24447aa8a230ade14e476187170bde143430f8a2082373c9c34080b78232070c44a8911144615bc29c85970e2e17bc2868a21016e28744e48119038622544888a230ade14e42cb87170bde143451080b7143a15fc38c86a90dfe21142878a1b00ea06a42908440816f211448880b508c6288c08c81c3112a046c4b880b7143613ec03a8cc718ce00fc048801701ad02de08c81c3112a24442b785390b2e1c5c2f7850d1442211405a84630e021abc3f087e3072a28240e681d50a8a38d405b84710806271430585151d8e153c1d089e5142e05fc1e88fc3066e09744d980d71db60fe415741d5922202d41ca8a09039a1f843f18eed074e058c1d089e5138a3b2428a8a170a9e100c20883d107020dfc724825d0622287c7498a8101ea3cca08dc8451222070c44a8a230b2e1c5407f8f4c823324440e18895108a04644b8818d038207ec2c9807514360e24511856f0b2e1c5438b80ff0d5e1c047b381d7143e037c0828e470236075450e8a2102c61454201867108dd0e2642281c3112a164c03a8a1b00e207ec08c897108aa28741c4870c88ab24440e081c3112a02d422a8a2102ce14d4387811b08061ab426b86e5143d115648880b50aee07040e18895031a20dc1b7840302c63d3c77686b70d661ac40eb8703143e037c23684551c85164e0fd8911023225c40e081c3112a0634422899714422c0c50e8577016a164c41b836f0806058c7a78eed0d6e1bf435386b30d62075c0d48703143e037c29d846d0df2286c22a8e408b2724445818a1d0aee07ec08c8971038622540c6859314452c0e422811912e207ec4cb8a21038622540c6850f143614ec58189c903512c0e422811912e224440e081c3112a063435280ff1e8d265e48881c1038622540c6857302ce14d40d486a50d4e1aa407f86af0bde1c647b3811b1dda142c2cb8a1f016628742018a2308b215f4268849283f7244408c89710382070c44a818d108a07ec4cb8a2102ce14d40d486a50d4e03fc35781d70212046a4cbc845023212dc0e1861f144615ec2d083898d0207fa0fdc9110382070c44a818d00ea044c0868a1b03ae1adc357811b1442187c2878a23143a3ca41b7411b8ae6059c0ea4119908a070c44a8f250236046451088451be6285c0e188950a6a24440b386811446289433284b70386225426584c9173e2ca450d8a1d08b21c5438c8f5d1cde1aa43148f008237046c7aa8a2282370464510838901be211448881c3112a3dbc390869d0e321aa438a8e6f02ce14d42b98a250cca07ec0d4811b0a460624160867283f7070c792889482330e2406f884503f6288c08c861f8996132479a41198386225448885970e321c84354869d0c3e287405a811905ca265a30fc1c3112a143c7658a1b02c601d40d341fb89fe0e242c789110fc21f8c2bd883706de013c6f98a1703f6189c51283950ce228240e68edb1d2634540798a1f0c56364c240861e8df3070c44a84250852286c29d8b028d631acc38186b10dfe070c44a8911163e28742878a1b0a7601d426086f8963f15dc05a8b1e87130e247aac6811e4d0e2648883890d830e5450443898712285c1e886c11e653d4633284da9e6b28742878a1a96173bcc76446c19446062c4228f35122215bc0e186c111290e2651188451e6a24440e188950ade14e42ca87210dde0f8c1048389141207340f58b0b07560f9a7a5c19503e2233a7a1c5910d053cd679a84cb14353ce6314867692bb07044ae41c392220e8450b81c30d02288a505c0e114153cd62648b9f1c8e28720e1ca17122215bc0e18a250cca3cd450481f31efa25c279ac3951221070e48881c1038625c40f98a089e53058c776438987122442793ca171be70e844884b5587762a7a0e3c1c716a91b063608df29e4b01cc4cb48578ad612ec42b467b878a18ac333867a8b0714247928971031a160a792c1f7072a282476d818b0b0537ce4cb83571351345625486369a27344c6cd824d16dd344e10d825316dd2ffe5ff8d149a1f346c689843d18092ffe5ff843d1a1d31066f9843d188136fe21e8dbe9e470b9416c4f199f320a942734f178a060c72788c19503cd373e6448105182136b66d68dce814f064c0534f0f8c9e0bea786c3a109cd3c2609c812303cd06b603981ac9dd7072c0f34a97804e1a1454b4ee58c5a3d7276cc5591d3539662de8e53133f0c4c32e48a98c56039479a867290b31c1473787c50a3e19ca427c5391dc11d063a0884f0cfe216242bc62b08ae267a414ce590b79) (ReplayFast.packedGroup 6 0x8144e281fd094a18ac2a341fd832212943dc87b703b21ec429b80e50c5607f4382871516510b1e252819101ca0074003802301f216cc55c83c3048233442db863b19c2130c31582d30f72205c35381d9101108063d183a1100106462c7819514c902de05b874b0ed61df4299877f074a1dcc1a98c5f0ee902de1008007003a06240c8802307a612943a58007002a00940c1801d0122130c2c88023058e02dc3ec878b0fba01d40b38c070cfe0822163c539098616442bc85950e321aa438a8585002a0094011801d031e0b1c3cc879509fa109c29286630f450b1e0c785391f22059c53a88068403064429c84a5098616440ec88950af2165438c86a90232063c5ed87be8323001c2c884a50af21d2c0c881d90f6e14e426185910af2165438a80ff031a3d9c0e087a0832314e426185950e2a03fc00a802503061644100801d012206440c68f670e8607043ca41918f621e043da8075032106260e387ed000e071c0ec87e903121e3a0ecc4e307dd06263ae867f03121f9a0c8c167180d06262b7872d0e2a39bc3f7895d12da1eb444a87d2800f071c1fe800703120cfc3e183a70f1d062600381c70fd9001e0c48359094a16442bc8007058e1b7438a80ff03b20642163c591000e15e425282c70f46166438a81d98c560f3c0ec419187d21dfa003c67b0312129400a80250f02001c0c882db0eda1d2c3da818302ce1edc40884eb0f6212fc69142db87fa10041e18549092613ac3db41918cf61e0406883a70f49001e33d8189000e0d5c0c440078f0216443d782030786001c1cc87a6831316442528015004a008c00e85790b16064416387a30f160f343318665031214dc39b41918b1616442bc84a518620b6c3f2819101ce3b522c5c67b002a0094011801d0f721ea42c587af0cfe1eda2c5c663076e1dbc2c587b10a6e3b823b7c7810eda1d2c0c78f850f691d2e1fe87038afe3b1a33dc4a50b6e16cc33d863b1c621d2c38187d70ecb19fc08c47039c621d2c3818765100207cc3bf82f10e3d1d9633286630b2215e41e5862b03863fe43a780991d861d942c581f30fe11d963bc877b07a2237c2728e208e0716442bc8015004a008c00e8793058e1e8c3c581f30cc619941e587030ed51d2e71885910af200540128023003a0e8416387a30f160edc331866503863e4c39bc7950a72162c3b5467b8cf607dc7a1467b87fa0cfc0fb867b0f261c3e1d384e68cf70ff419f83a10cf51b7676189108cf70e7c3c245bb92221dd43bf87151cde25b21f6c3cb0e1d0fa60c681c11ee50f86011801d07a703ec778438d9bd209fc6d2434d89861d9a19fc4eb01a234aa0e3c797136e15b47b587f50f2e15b425281c7136e130c00a8025004600744f28895072a1e2a181ce791ae1071e0e389b685e30ff40b181670a2a204a16dc4bf1012204440b42c7897e1e5440887a0838f0e2c0e3897084b31c5454e41c7939212942db85b3078a18ac31d81c7067e0d3412c80df112a18ac1e283650b7600942d9801d063e1dd412086630cf61d3436782db058e0dac6ec42db85b60b1e11a876e84b316dc1b2802304d616ec01285b3003a3fac18f877504820e3412c8def06060d743b9425984b20b1c15a877105e2375a1c6cd0d19fa33d41f482b11a090d362d985b70c760d94011826b1392129400e876d0202039c1e98d0d19fa09643b882f106990cfe2d985b70c760d94011826b094a18ac1e28997003a0cfc08083d3071a0f846868cfd07da0d36682836b056234241a68cf487c316dc1b2802304d6039c1f083f11be10f8612c82c7056a1e941788e051bae0d341b58dfe87a716dc011826b0b66007412083e11a1a37741638df0871b18ac19f85b706ca008c1358d5d19c209640738fb90f4a0bc46b6433f8c560f140fb83d3067e063c1c643d387a635ea1c6c3c50cce00540128023003a1f7c7fc874f01323b0c3c5433f802a0094011801d06ba0cfc3e4838d0f150cfe1e286630cf61d2c36e833f0e6e1eea0e3c1c714121d5a0e3c9970eca27243a883c5038d282644a89970eca27243a883c50e1e1d6a344c68916f127965e083c093930e2c1b08970938b19fc40b4797932e1e5a2bcc56d0af21e724dbc3950f4526ce33e87fc932f0e2c3408971872a1e4a49ec67d0f4124467fa85990ef6237e25b83ee902313c41f747f5872a1e023cbc3950f3912963cb881107421fd224fc49f0949204633f8810912b163c0d08a64878f0f3c1e346138c32184a422c10717c51f8e607836b18251f8659485191ce91c3e29c8fa88e1b1b743a58f5a8e0714e40c446fd8cc60f2c54f46f98e9a1c1c59846e58ac2124219fc18f06060cfa36fc17d0a291b063318b548d6f05f476546b383221b7c1a046b18d023c34357c67d11d51ab629d8ed68d4f038c5878e7d1d4d1a8e0c787368c4f139424b461f9a5a09446a4460d84a23662305c3490589165e29c89a48b2714e40c78bda882715fc209458389b23d722bbc4c91ec915167698f908a1b119c52b450b895e18ea0b7c5090b8e0554306816e89d3351c1638cda881309ec274403b80761022277c26d1cf513a63388d5e836b017c0da808e89bb05544db44d781421a8a238c471190e09ec64744a59a5e09ec69d449f851a09d46ad4471851e09e46ad446f84e2321a236c26d01b111561d0893c88830bb41f343f980ce))) (q (ReplayFast.packedGroup 6 0x25a01eca6f005e2dfc2e282530d361b1c36486910dd201f401e841d00ea2a6403d8ac30bd617642ee8e6516a500f65bf8a6f005e094c34d86c90dd2171403f8b7d007a1b4c5c2407f80fa29bc01782530d361b2437485c5024a2dc42fd8113021a2a6456182a117063afc2d0403d96fe01f40818a6f005e094c34d86c70d2204945b8829b007a2b0c02b807f161206941f98208807b04945b8864716fe01f40818a6f04a60a6c2fd821b0a4e12a47d184f9007a113c24082ac80fb29bc01782530d361b2437486c70d221a642e2812516e20a6c2fd826d0b462df42dd8b85017e01f402b8059158640245a940bf8c8e29bc21b841d1532172c23180bf013a2b0c0988f7e8b9710dc2e584fa8b7729bc01785c504a61a6c36486e90e65168e21f807d00ae016456185a196a639942ec85ec824b29bc2d08a6f05ba04942d18b7e824b29bc017824f0d361b1c34882dd0b762b0c0928a99022201f402c8b530c6a2dfa092ca6f024a2dfa01ec5fb04da00f2092c24f005e1a6c36386910b762b0c36486e90b8a1b4c5c2812516a619ee2ee85ec8c6b17ec136821b15320aa431a8ffd1709168e2fd821b083a1a9c154429b8536168c537403d88c6120c01e8b7a8b472dc433d85a1805e093c34d86c90dd22df45bf824f087e168a14dca6f05360fd42d046a789fe10dc21e8b7b09022c8a14dc02f0c962e0c2e48b7f04a61a6c36486e90c8a193c5c28b7d0bb60a6a2d0c5a105f91a6e2fd826d1c5e17345c445a18b4219ee2cf8b088b4329bc2ac85270a962df42d081f9025a2b0c257867b16fe302421f89af01ce255a33dca6f04a62dfa20ec4ff083917ee5c485fb0cf119061a4820c8bf717ec32586408cf319c45c146418c820be42fd46418bf60fcc58446339d2e38e2318c1bd161117ee5b8827f16fe094439c45cb828a2c2220ec437087a10fc5bd841d16f916ee02b810b00f916de2db8b088b7300fc280850501422d3a2dbc4ff0a0a06dc0c144cd821a13322d9c57f092d133623284cc8b2b1654147827b194d165665a82791bd90a2614082891691162e2358bc28b0b11a45e344dd97021c521bac6330b7217ea1b9c37506e5133626e843b0dea1c2c26643f9887a318a092c0a1024a12a41fc4579877a1ad229dc0331d75082e29d883e807b00f4105407b805601ea08dc535023513762e38eaa880f0a64740432986521372195c32b080d15de22f8ee48077172c01d45459062001a292c2a314e114462bf8e7289fb0b9c17084e6862f39942d7831689ef03445ab44a7832a3f9c72744a5807e3d7a213c03f014a04dc06a43ef8bea027c37986fb0d9a1a6c10783950185082e2e78f6304150fa6026833904550f86025848d08a23d821e9c57f0a210e261c483d31b62092c6e243d3848e090c70743899bbe37441288d9a869b0d346f382c319e50d3615e82bb1a390c561448315057a0aec63f4315994a0b0c63842f1994232dc16a8c7485b7375470c82d51a050b4e4c888c51316263443e83af13250b3e1e880f11f5907f630d84eb0ca1035e00a801d0122008c06b87790fe61e4c3af8c350fe1064631583bb0cf102de1c48fac800f001c0fe8191016d0b1e2048d6a832306440fe425987421e8a0fec1fd000e1fe433f8007102907f633e86810ff9064633e83a10f4106261d0876a816f0e843ce4007894a16dc2d98007016e06240c881fd102e18ec44a856b0976204440485370b6600743f28241058e07c42ca877f04b21e8a163c56b0976204440485370b6e008c4e585950e2a1c1444080df059e0b546938d3f05ea099a12cc2f10a89088640b867f100107f600380b70312064425284bb0441076e75c89b0838f12ec2b585190a3e165438d87c48323064432088111019064640781c70fd612942db85b3101a204440181db0fe618ec315819083b73fc438a87051cde18ac1dd83151ff106460fb83d11c6235ec1e587da8313001c0c8880d0322129425d87b70312205a0c8c0b7000e129440886410322076c31587b883b7129400380b71022190440881db0a6e096454e87150e0a2c920c8c19103fa272c12cc189101d07f640881db831220220c8c8110f66272c3d840e38a6e2cc43828258816f001c25280b70322038c0ed87b90cfe130c40083b91379076e26181890cca130c3d9862b01f315ac22b8fe910b219cc38a85190b29038e2c884f7003a008c07c84a5016e16dc2d9863103b6038c3db41db8986202c68b4191800e16440c884f7094a02dc00a85b7004616cc31880d7101a130c3d08817016a18ac66241918cfe129405b856d0986166438a81910fe63d444004191894a071c05b867f03b615b426185990e2a0f8473781fd032216ec16387e50aee1f02163c4c3044315b42cc8f510e2907f6407896d0fb5076e3f383a10f1d07661d983e6816f1d8c3b3867f016d0626073862b079e273c25340b7894a1d7c05b8757097615ac22b87550382076a05bc1c70eba12943b4875f0b2202dc360875a816f163c71883c30411001e05b856d000e06243ab84a50ed219940ec87151cde2eea0ecc007094a3fd43b081d9069a16620c4c189000e07f43a8853916521c5438b8e6f0bde0b1c3ac82210e961d02163c76906a626243ad41fd8b1e0ff40f983c30ed21d7c3ad8663076e0e6c77087590a661b7c3a040b7800e164405b8191058e) (q (ReplayFast.packedGroup 6 0x794543416da012069205fc04d050a074c0b680bf02e62aec55f824f0bc619bc52f4173809a044475b86951cee05ca0d2cb2b04a22d820b9c321067608445958345058902fe0b68285009a044401e800b064205cc75b86950d2e39dc2119007165602fc1b283a906760f947508b3a82e70c8455d8abf043a02fc362836508460ea419d83e51d422b320b7c67115c105b61ae804d02da0aec56a82dd0166267415785590a4e18f431b83750d0612bc2688ac082db0aec55d40bf8bc63ad431c40978bc639b2026c097007a002c05f816d15fe05bc7978299009905b6142833309fe074c0b68173034a239c15d85091cf62b420d2c299057619c456c417385762b820b6c1d301660c842ac854b1e5e406414c836502da2f745eb824b11aa190c24b8bcf08d223320b6c16d0ce22ea20b6c1d300660a14059855909fe152c0aa83290db21aac34586e102da14ec1d481a50a120f8c3388b21178e079456b8e8f0c4e07fa05fc0970c1600f4005833316da2ba40b980bf1e5d05ce0e9828502e60d940198b6d16b22afc1948eb7044b1a6436c417382e63f545b680bf853219c45b24097866600f400583210aba156c1bf901902e60a1404b8b5b15d22d6455f83e50066074c1b380bf1d6d05ce30182170a0614042f185bd04523f520b7c2bb1569025e15c82bb159901363388afa807b025c026803d04e6095c0b7822505ba02cc19982a503a605ca112c33315cd084659a82250b9a2f5a0b7c21b012e00f412b82dd01660a94321827311d60ac40e9816e82e7190c4754111806a00cc57340b989fe149c1084097809a086401e80b30ab2140c280854b02e6025c2fc81110926174405c85bc8223013401e8173012e2bdc1398257016613fc293811108ce2bd4108cb6316460114228411185ba044431e89dc812f2bdc059854b04e6027c12b82dd0ab20aac57d84970bea11a44718ae315f21704307872b0d9a36e41b48097072105ce0e982730166152c12b82dd02e60aac2ac849711c60844119423788ce1612119cbcb08d22f42108c32104e602cc2a5825705ba05cc1558559092e238c026833304222f343388bce842300cc139809f022a11a405d8b490d2a39dc59a4173809a00f40e98273016608cc12b82dd02230ccc152404d807a0134139825705ba02cc281850115e2074c0b982110bf208cc152822904260442119c63d11d508465d280b30ab2152c5d482ab092e254a0b9c04d007a0ad456484a9203504462de85e305622d6204bc3f115e500f601e82b7012d00f6026803d056604441b281728223095c2ae855b02220e0c18682b7056a055c56e41738a06141415b8bab15422ef205cc5e3017101361b5855d0ab6095c1808383022201320b7cae9056e0ad457e900915690446139809f0642074c46482e505c602ec05fc2370751013615b8afd009a02e61588ae8809b4024026409785622da203fc1e5040501f61258b44809b0ad455a403d856e2bf201cc0431d7900b655285888017002c01c8b2f1712149433c400b807a0d740168b7115320a1401e8039165e002c11380430e72025c537400b89fe1414026818315322bac0e9855d0a9600f401c8b2f0ab6156427f833307062e2403e8b7b15ae3a3c0058449092e39ec30d892900af0e2c48d400b89fe00e45978aeb0aba2a640e9803d06662dd42ad8383171201f45bd8ad708c63a3c32a8155042200cc0168b71050a0c845378111018a1a5434986d7060a0c241b3833d16ee002c1b88b08801700b45b88a9914de04445618057013a002c3a984e5029501f6284891707162492026c02d16e22a64142803d064200e4597855d0ab614a40d2804d15d600cc0e9833306a22dd41c18b8902aa05b432a869f0d421aac34b83051d6e0d9c5618b770c620dc40df404d80722cbc19c803d8a0a140c2ad855d009a00f41c1404d809a2a6401c8b2f046601fa026c02d00722cbc059804d14de010c760404d8166140c282831d16ea00b401c8b2f00fa02e40268cff07d102e60168b7115d6074c462809784aa2dfa01ec31b06860e02016c039165e00f4016407f80fe2e0a03ec327171100b65c4802d00720fa4597402d96fe2bac01c8b2f1cf62dec284807d14de00b427f85270a5210f422789db012e06940df83f301722a64024852504562e0c190833302de2dd205cc4ff13b615642a580b3017229542498499028a193417f40b9817224b204bc52700fa113c5378b7b087a156427f854b103a2c2409c814515322df4249846714a901fe3388b8880fb00e45978b8900fa26642e9867880fb00e4597803d97120a7c33c4039807202fc5754039971200f403f8039024e2c2201dc04516c500e603f85fb04da00e45bf85c5066208943638e6b007a01f404b8b7b007610e45be81411611025e01e85fb0aba15642808505008a0a6c5a9821500c229744eb407d80fe01f401e407f812e2dec0b9807f16a50a6e5bf803d008a1b2437485fb043613fc5b882bb15860a6c210843702490a6e2d685d10b720aa203fc07f15860b5415d8b8516e20b441eb8b7680ff00f4022807e82e700f402280610c62023a092c5c5048e19ea04bc5fb04da00e45bf85c5066208943638e6b0d8a1a8401e85090b7e00ec21b846309fe1d0404b832f034a05cc05a8fa1153102fe01e80410b6d01fe3188aa880fb04fc584407b886e) (ReplayFast.packedGroup 6 0x222a1f9c937074228ec33f8a5887e33b642c14363811a3c6a1a1c73d130d07ae0f5828d051e32720f5ccc9051637220b9c57d1721033605c83f28037006c0fb850d06c605cc28681eb01990866317854283d703c4778830909be18f47dd84b10e6a15342af842f06863f1432e8185017207ac19286131fa105ce286801b019a07dc078830909be113431e8b951f7612c477b87350a9a157c22f842f06c60d0c7e2865d030a0fec19281eb02e507b64fd888913ee0fb44ef41eb8432084c19240cd80361434078830909be07ac17a8fef0c5a07b410983f10c720aac09980cd0846182c7e043fb91e622244f889f713de2d9c4fa43f18a1a006c0fb80f11de20d8a0f6c2f501e20c2426f82af054e1a1c09982171de2107421141eb83d607dc26f82dd0ca218bc316826703da04cc1f883fa83db0b741818f0709cd07ae0fb81ed027e04cc4b08c9709ce0e6c0f541ed83ee137c0f6813907e2194431786e307f708f47eb856906ea1ce20f6c0f109be11340a58645172a3eec77b83ab03da139c1b18ef107460fce4f4839511e507b61cf81ec873313147f841ed83d60f9c37680990732217447488e311c214e476741eb8742236200dc0f109be0fec00d86450951006e26f80f1003614bc180855f06120fcc2b082ef034207ac33f83d88037137c078830907e60fec0f381ed0ac23b3433f89d900361402286c0f103e206540f6867f06b22762280c645029d12a60a7803f0299108e078814b019a297474f8ae4883b0b1411f873487e33eac22c83f08037004c00d835901290fee07884df09621cd42b08b7287e703c40138e9f13723eaa1f2c55107050e361c6827507c90fc6006801701b5016602c85dd0e4d0fa613a8c3c8613100418443e5871a09c46d843d787ae09d413f8d5087af34c41388d2e87230ffc20084ad000d0dd61ba839104e20a1c6d443919b6a09ec6d1437584fe0a34536437186223aba1a8c6030c750cc60528268865f2d44117430987fe0c0400343038b2a09c4143828519590c0626f84ae85ff10246ad42d181e22a4a15cc26312be02b40f3418d88b2185a0c0c01f002203520b2c18d02c901060db804103010ace16e8117021630da154cc0b048e303214dceb30cdd0a261818e7906d2354a0fdc0e503f5099637586ed1cde02643f041d184ce38dc13281d10ac90a062e3803707f509ce14f8e7a846f17141298e2e8467048c7db421d9af60adc1618d55193e33620ffc00d1e8905b630d80d1092d04460078f30817f3b0478c40b987420e2c478407d8a0a3c5a026c2370b162f3201ec5c91a52183a016c16d007a002c0168233067500b6190802d02da044405f807d043a1b24374804d01722ef45db85c50e6502e60ff8321005a05b408880bf00fa08743628423009a00f400582bf05822bf456e81d307ca02e2119c5030a0a0db41a1831e83ff00b40b680bf05ba02cc157873881730ea41b28e5480fb05b4573802d05ba02cc03e82af03a62354324861b168202e44668467167d06962d78e64817f0a040b6803d00160a24136804d169a2e3c05f416d805a05b457c81d303fd05b6026802d007a002c1428739053207fc0e98afd15f606942ed85c102da1c4c2f541ff89fe234446a867f0cfa235c46588d307ca14cc7d48353118d069627f8afd15f62bd42ed8ad71d1e118c21b872282df2bec5ee8509178d01f601682850e7100b6026803d0016149c016816f03fe01f40d2416f834a092c0b741a5850a069401680b30ab213fc2a5823304e62b5c747849716c2112412a8a6a84e700b41198b6515d201345b48b5f0b8e11ac0b6872f0dea16fc5b64233834a00b4026803d0016149c0ffc5e703fd069601681a482db17cc235860e817f0b0c55d402d82da02fc190828503a60844106833d04660d141a48b37005a2cea119c33d04a20d141a48ba7176e00b61b383e5005908461088251049e29fa108ca6704aa2d120b6c03d001605b40268211042e3ad41198a851cca0b0c52f42338a02141402185a4842307fc12a816e83ff085c28185010bfe05ce2e985bc82db02fc01e800b09fe05b412a8bd7050a074c0b782991cf6239c2848bc482df2f5c3388bd082db02fc01e800b02da0a140e98a8902de0a643388a8282df13fc73d88e70a1229e20b6c5a7009a00f400582170a0214140218061045e009c14c80a902da2f641618ad882db00f400580430a02141410b8061004e02a40b7803d0016169c021822f0a02141410b8061004e0974394809b04da02fc026833d06420ccc08380bb0d2a1b5c1618bab0cae2f7a05fc04d007a002c10b85010a0a2bf405f8af904aa298c0218061004e02a41618ab4817f2b9c1288af8809b00f4005804d017e05b455a821705ba02cc281850105762ba42f18097055e184c1ba416d817e402457482b9009a02fc01e800b2032084457940bf807a002c02680bf1e5e4064804836504da04440e9816d057205ca03ec24300f905ce0b9804d022200f40058f2f04da40641b282dd01660abc804816d064208cc121821d03fe194a119cb3b04230db419d41ff843a07fc231863d158107fe363869905ce03120b9c03d0016085c16e8f2f009a02cc15780a90c06140c28085270b7a184c30e85d11cae0cec2548e6315de2ecc5db850d176105b6190816d16560874362842307520f8c1f28b0516b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2a08dc1cd0cee0eac2b985990c8e184c11384190bad03ae29c811b18be03aa08dcec30e2e17bc38a83a11432284c33281670236100c19f8a0f09b6101450883b5141903ae1d0871f149902661ae83a106a6224c075881b114e198c19b88a118be0f2c29b8e7501323fb219bc35d074214cc1a9875c81d70d741d086a10ef61ddc3bc877d02fe22741a98893114a229c3bc877718be1bf429b889f113603c426f8ef70aee14ec04180ea82ff13fc0e6858f09323b2c0bf85111de610cc19b477d86ba0e841a98893114214cc62f88a68e3f059c38f477b86ba0e843bd8353072a281c29c8c5f14591dee1ae83a1072a22623bac3090ebd144627f857f0a2215cc2e6470f87aa3cda0d3c353141e3b2c2878163141a069c03c899485b30b7c16c40558b220152350c3a106ba1c3a343c5a904521864343411d9c663f64264811c8b5b16b474f45998b5a3f0208fc11f0d4115ae2b5859880b3093402c43ef84fa0fba2cbc3cb0b2d1dce0ab8239033e3cca3b8c5330a7221b22bcc3bd0af11dbe77c83c08edb1e741d087f88ed328541d0890e8cd3186c329867b09d619a23b3c8c10742260a3b1c3a112391d8648283ed10c91d7662f88928eb318ec32846eb92fe0e8445e45798dd615e407f8e6f0a8214fc40246ed8dda22923a9c5091ac91d4610b8f810e7d03ae76680eb0a9a2c2a0bac175138d15ee2bd85128e97211c1d088228e8725ec1d088b68e6f033c24a45458cce1512399cc111ad2094c69841739cd230a2080c17302011cc6087811517c11cb60898c748e4f30045fa824717e511a60898c6e800311a400047238e4632a40868c728e4704140898cf88e370a6473d45b78ad616da385c5a70e151c4e1a585308e1716bc312432f8bfe0a642e9832e8e13047c3cd46f783361bda2d6c3ff080216b218ec36506391bee14b89a084cf09b413346f9853a3da227dc43709f51bd641683a110a51b9602f8e8681ab09b406a422d8aa21b92115c22d045616a45a846f38a9e3ab2376c3a110e11ba62a88ede8dbb26a41d088d48daf293c1d08948801311ec004453b88a2316c29d46d58272127a369ce8b0c5908ce0338232873b08e411d8017073906ce0d985308d830ccc32e450b802e003c04a42e38a160b8c17288528a1720f417389a8866f163c19b4447a032180c303850a84df010c137413780c200fc09b8446883f10dc20f40f7820603da353c6a7105909de13b86c0836b00fc09a81b48d93027c13e80c28d8b180c06046c1806a3982062c05d04662e2c33540c185263dea000c5c10c5a031439880010d32030235ac8e309762392223c1b50126111c29846b38ba60a7c4cc40bd887202f2062c0c51d12256205ec4670b8602f2353c2e712511a8601f8aa88d3f039449146978d3e24541df8904875b1a5c1d683bb12391a7e1d683b312051a6e34d80e101ce213234dc83301ca25f20afc15f0ac91a5e48a83c512551a5630386d48d271814336469183ee38c233dc2f501a22cf21e6c3cd17a519e61fb8e308c8f394c32346699e8203b404a45d989fe17622ddc62b13f915161e285ba8613001c07883090a89195e7f387088ca70bd40688b4a8c8f3e2c1c044a783e2129a07cc4bb01f118d61e686b28bdb0e444ad40c9819217b2318c39b017118b62e08958899b00c4266423782423d7a017c02f046d0a0623582808ae719a44cf44a5823e129208dc5730235185e0338ea28c2b117c492457789b215da053c52d014d07f617a81fc8c1701c468945fb8bb61c8a2f8cf891b9e042c42243d3862227320bfc17f07a517b62758e8c83b7130c31581da8b3318ac2cc44b587fe100425a416d89d605b22f5c3a5140517761d289e31e2a280a1a1c3b70685165e31585968bb33acc27f85110afe173672988288b97138c5964599897616647cf4411882214522dfc1f107b2129a2ddc62b0df23fe20e3c62b038e2d522dbc4c5177d166638d85988b5b12bc003449981a203a422e825d1c9511de2a585590931036623b80d88b4b03c47a5406d8a623acc03645a38c3a18521f3c3b305c60f9a268c57d09a23c4a2d0cd411ad20934608459781ca3c8a2cac55d03cd05ae0b585f08b170e944b44589874a22322c2c59f0ca101be076806e81331d3c04c8e9c8a87374c74e453b885618ea22fc67f08be2512280ce6f1311117e33f835d074a27fa1bfc55f0ac20dfa226c54f0abe124a1fdc05d151d0c061ca83f307f6113448b894506b219fc492890d128e0c042b6844111a10c063a0866307660c0445d8f4b01be03c4468893f046a0b8c0c8862b1de90c067748715165219946188537133624fc49680df08b210a4180444d889a117c280444d87f611341af84a888830ecc11a84410dd61bb436d80991dfe3c2a286c33f1d0613da25ac4b5000d11361fd844d0cfe296a226c67f03e60f1c4c243fb87f61134286892506a60e6c47d450d8cfe2512280c3a11451113622683fb06a612a61d083a513e9117e33f8a2e889b0d5c1fd43c78ade0f1a1fdc3fb083a0d74226890d0742284a226c44d124a14e459487210dde0ecc1f382e311a1033e06480ce889b0e8429c8c5f1499108e24182ae883b107443683a11141107633f88aa859f07dc16743fb87f61074486853918be251a20ec3fb083a0e944f0441d9d861c64354859707da28021fdc86d074a) (q (ReplayFast.packedGroup 6 0xbee0c786bd068107ce1aa84e683b323b435888e900de139c0ec88e1103e38fc39086ef09fa3bea0ecc81f07da1c540ec88af14ee23b20ecc1f3085216343c2878303b20654298850501e623aa0ecc6b11eea139c1f687210dde207c27e81f30852163410481d911b606842988559161a0bec322858287db1ac447481f3103e3a7471c88e307d610341da88ea86ab0e6c46c41f391da239440f862b06aa217435888e90a8e07cc457435581ca18ac1aa83c18d5e23a21aac4c30a723ae43e341f3903e0fb427381f306aa237447688db07821d3436785970e710fb640f86b111d223b40fdc4c3077605dc29f853d03f6147c454405391ca1e0c26184bf0d6a207c02988e087d7117c27383a111cd0f462228530879f0e841cd88fe879b28f41d0893887970e8449a43c98ff60e843cf43bf8f960e843c343198c162dbc18c8c28875f0934649437d92560f3c45a436184f6339217fc2ff051a0a2c64742ff99060a3c69d42c7858e09c417f435d86ba09fc1468d6a86bb34c41438d3a86af322413f8c8281f3199407c4337815238dc62885648603325c3618374859f14e429b8866844f0b3c113890285a704640b288d481c3038407288b883db14fc1e641ad831e06b203cc69504d501be340835d00f20b4c03781ec85a70d7416942198432234a169c30100f20d841ab838f05a6217c477816512010c0603c82d191920d844318357123a059448142cf844e0f144894227877e0f2c48e42199296243c0b2886e83db0e941ca89ea834f1ccc0d38c0b04aa34e20f4c3391d91076e68f824b1a4906ae240842280f31a0403c4169809208c205fc23b047216c400c831a80f305a403c80bf03560d741ab81f30b120e944c8816513c506ae0b4807906ba17aa0b4c0bf00f207cc437894b11a6059433c890e80f302fc03c81f300aa0d5c0b483ed0ec905a633f887080f302fc02a88d706ae244c1ae890100aa07cc439818f0a721e8c1e88b5d165205a438c845f0d52164c79581ab105e01e40b181f71c9e104449941658d460f2c38640bf817e05941ae83570bba162a0b2c67f129102fe1b083f507ee0fac0ed835d06ae19fc05f84f502ca21d44a78fa512a1059678283a510f902fe05f816503d207b476187150db61a8c1d2896483db0f2c43b416590f625cc7d2896a817f07a41e780bf02ca0f2444b41db86c20fd41fb83eb06ae19fc45f81db129a0f3c0f4cd63162a2c5c6bb824b159635120edc8d710b622b45ea88c68387083476241a9849630320d3c73304a2093c60b417f8c864044801825a817f0d740e080bf0a7222141be889082d7306c3388c18823b2d7454b411b8922088c24940bf8ade3c2c38a80ff038202fc37889e6817f197c08c406f8cfe0e5451883c712ee015608e8055074201bc1d2835f0f9501be08d811d074202fc08d806f02d605fc02a811d06b2065454583a1074a277c4f7853718bd05fe08e84a882d704742998055074205ac62f835913bd01be037811b0ade05dc08e83a1074a27ca037c11b023a0e8403780bf874a27ea037c11b00de0e5408e80550742069c2d283a5108101be1d0811d0eea046c0bf8055072a15bc0d481db00de07c442687410cca18ac07c884b06b2210c33180be80df06a402a811d0ade0e844618e31075607a4037884d1086199442b8663109602fe0e1850f109101be0e6840b032a274c46788c300de3f9c32b866b004e06ec09489cd06da02fa0f4c3a114260c0437e8a4283b70e843ba874b14520d642df41a9823a01541d081a903e205ac42041a9823a0e540d38055032a233c06f88c3075638c408e83a10cca0e9442089f313be18ac7fc86fd131e1d344f886cf0a1a0b6427341a787420e944f440f39f0e022c042802701e61184796417781ca076a08dc35f00a901be3a28177011a166c0ca81f11fce274c253806f0692046a0bfc11d1e8501be0138b0700dd04761b080548237163c0ab8595159501561d28055023a0e842c881ed023a015408d8591041238c4066411d874a19fc02a8a050cfe047429c8c5f06ae046208ec3a50cfe0154447411b874a01540bf811b0b220e840f6411b82fe046c02a811d034e3bc471880df01e2049c1d28ec30e2a39bc38283a113f627cc31584a30ad612fc4f889ef0c563b0c38a8e6f0742199433985230b963e144fa41a7874a05fc02a80cc823b05fc02a83a1023905fe33f811a823b0e94444411b9e86015408d85391d861c64354811d0d2204644d28c5f1409047608d83571d861c64354853900aa04644d28a05075e27b208dc05502fe0f4434882cf0ee604741d2811a82ff01541d28395110d04761d28884823718dc43e88910b763a92075c3a1072a28a204cc3a1072a289a02ac77b0b220d7402a82091c62026476187190d520e840758a1910aa164c4d540eb8ef616441ae8055041202641f68e311d861c6435481cd0742210c0758a13034e265403982e5023903ae76187190d521c5473785390742059c07581e9075639d42918f8481d7062c0d4807313290156350805505ea1dec1a980991d861c6435487150e0a14e41ae858f07420c2407584ff1596046c0c783ed0ffe26ac0bf8a41035e16dc0388a3709e23e1c2288a49084a12ec4e88ff31ea5046e18483531cde1f5450c81a70cca136c50880f109be086408d862905a21cd42a684610862) (ReplayFast.packedGroup 6 0x116c74182ab193e0dc40bd81e50a7a0f4428841c1816a00440bc81c90a0a03c4275858f09de08bc24a82fb0b4e048c3ac41798ba608bc1e740b581d203b42758213004e033c02884950c9613ac10980ed019e03a4013805100860cfc24a81b1016a15840a881f702420794249855f02cf0e040b1c3a702330e7c1c98914816b084c01380cf00a2124a03ac3390666273202cc5c3087a016202bc06f02ce015c4fc83a51251015e0b3892900ea26040e0845f016a1d3c35d8f431416015a05ac45f0cca059c03a898108be393424c407582ce24a422f8055084a015c03a836f0af6058c45283530232063c05a8a350d5a140435240b592520f2441b840306de05e402781630a1e28fc05a84110e921c0479f8b1f096e291c21484010b5a3972208c353085d059e0b38f4300ad09b61368410866309b4198433784da0cda180c26d0601014e6ce80528aef3e6c0294007800e014a0b6c16d00a506ae0d58052823b0474029457384da1c3a2b7c26d0e1514fe34380528a7b19a4029453b84da3a5204bc26d012d08ae136822a8a6b09b4373439d84da0e7206cc26d01b114b61368f3c8a5319ec02945118ca6014a1fac3f500a506c613681b083a309b40e842b984da0ae2252c26d094906061368180846f09b411b431784da0c5a213c26d084d07f60fe805287db0fb4029450d84da2e3a19fc33f00a5135e13684d689fb09b44cc44f784da270a27ac26d1e1d139e136888289bb09b471b44db89ee014a25ac26d175d12a61368674877f0efc02944a784da3cba251c26d12bd11ce13686e288c309b4738441984da3142151c2a300a50a7e14f8052852f0a5c029429d853a014a150c2a100a5034e069805285330a6402942918522014a14ac29500a50a4e149805284bf097c029426184c2014a065c0cb00a508be136822e85ef09b417b42f984da0be2131c26d04c50bd617a8052879f186c029434384da189206dc26d01b509a61368268855f0abc02942d38c3a014a152c61900a508a6114805284bb0a9402940c7818e014a0d6c25d00a5059e0b3845e80eb01bc169805708be01d40b3c665073600941d0810306a60464353834280eb01bc02b845f125201d40b384191149059e49481670a6a0d4c08c83cf0d4a06b436e43cf86a6140408c42d3928a0e845254057884a01bc20c8473079e0e844a686f50dda015c23088bf03f238c4169446188c212661a9811880af0e8402b4473883201bc3768a53125201d41a9811902ca1b72230c66503b307641a140d181a2014a22fca5307422532217c9890231109603786d6883310641af8075874a01d220cc419084701bc494441986be0f3a209ceeb004d104609a8e9488170a1c664440999120a1c6474405885e12ca0ffc1ff1fc1001e003883a8803001c7e440f3800e03ca08ec00702390ffe003875087fb001c2ec43f7800e17321fac0070b45033e00380ce87db001c30943eb800e3a4a053c007014d0f0e0038e588783001c20943bf800e29720d1c00703450ef60038684876b001c3884391800e394a1bac0070e7d0d8e00385bc804f001c013435586aa372413a8dfa86ab0a3413d8da684b30964146828f19350d3e1a7827f051a384a1a7cdc9050e36ca1a0c271183d0c2e709828f19650c260038736815720e413d82871bd10196003852d0a52019434280ab004d057e5c989c115d901f603e815e854f0a7473d42599b8e0a2c6614221851e322a103c4091b0d024603780910f960e943c8409187360242100c64d0559062610b821308e63e6402940d7854e0dd4029409180de0efa03ac3a100e90096012807580de27e2012c3a111fd008e2a78fae803b001c10b8f80800f01bc00e80070d050056626843d1c15001e33e80150612001c012806f00461fe2012c0070441008e3d783c70f25001e00a881107421e541d087a300460e841f18007002a0c242c6876d0a6e1dac1e1856d0f023de43c6402387c609643b6801507420c241858780802b01bc00a876d003b19f40124015831201bc29c8201002a1d7c1858b290eae1c54737896d112a1d6a00ac06f06aa0d04012834f00de0d543f884cb031201d42c88023002a00740488007040e305426980d686ab062429c820116521c54737896d0e421a74012834f000e10041ff887f01be0b9c5c3839b0fb20d4c3e7420180de08021a7c00707fa0ed21a0c0550f250c2e29c83bd0e8e0d3c3a786770c520e4425a84b701be1374185418980de008c0c48778860710e462c40258f4201bc1d087fc804701bc011839b00460e943c94023800e16341e183fd00461f5c3c987cd0dbe1fdc4d9876d00aa1ebc73f880080470e843aa8789127a00941d0801d002a008c1fe86df0f32001c2c683c30f161db471c83030e2a1cec3c04303802a008c00e80070b1a0f0c01280550f161e8c1db83fd1f520e6c29983410dbe1e62155c3030556014a1a0c7d100aa1e22156c2ad0d12014a17dc45b1d321242175c4f108a507ce2628f1e83b3199431a82bb1335014e02983a100de139a029cf7509ce014c1dd88ec80a723ac33f83c103e623b40ec88e505d614cc29c83eb00a62172175c66505d62ca20ecc8ed09ce07647d488db07360d4c46c41d983b214e429b885d06c623820f9c8ed09ce07cc17d835f10b90bee29c830b0e2a1c8436d8e6f0dde307417d835311b5))) (q (ReplayFast.packedGroup 6 0xe402884ff0a0a0ce40c3416f807213bc03784ff15ae15642a58273054e189c02982fc809b19c4544403980720ce4026415f82be2aac1438a9a82bf0a141478b9a809b149c227816f02be01340e2800b1742084c2dc851682df01342738527053a113c09a846c82bf01340e2815f02de1494251416f854619c45cd415f809a071400582710546057c338816e838b139c4b1415f809a00e410984ff0a0a01bc15182970452146c117874102be12d40e2835f04dd071629386430bce0712117c083077d057e4dd82ed14950136293804d089d03ae559802d1741013601c804d0d6603ac117815f050200b4559422f89fe1854117838b122d08be2ae85d30086156c199822f05320e0a075c039009a1acc037855d0ab613fc29e8281074e0a6407583ef86660e0a140c15f005a1422026c03909ce01bc27f828107e614d4555802d009a0fbc5cd45358a6a11ac3388bc88a6b19c45594281807205bc21b85350ce20a021f7c1431cbd0a065e48ab3006e0a04235802d07de057c148800a8a6b0e9c2b3816f0a6a0a3c559456789fe0e7c30a453582de0a3c284ca8d0a122a8a290c0b1004d00e628d8043158e146c29a808d010a00e4290453d95fe074c559453580de149c28d844b0a4205047a44521964219c4593451b8a4e113a28bc2b515c1139e25a84e300ad12d6293844a89432a6c13f8a9088b70a2c6d843e984fe32621a0c3e904fe0d0219dc33b064a03ca1a0c3411841115e590828d1601104621f843b19790fc66e2828d1c510f8e69b828d1b0d0d86534828d06c10ee61dc827b051a36921dccdf904ea371a1d8cc1f04f630b21b0c36114d10e1e66182791bf10cfe19f8cab051e37ea19fc27b04f2332216ccdfd04ea3732131caab05162d22100c4dd06e603720fdc20104b9037626e84e701ba098a0f7c01b11e5077608180d4839709ec6ca4191990a31b416a8c9081e7006c33f89fb003619fc079867d13ed03ce00d867f11e601541e389668173115c25d83b901ce0cfc0ee851b0a42128200dc025074224041d0801b116219f447e85791dfa231200dc3a1003623bc012867d11fa240433183b70172213c42f40b981720e8400d88ef12020edc33180250cfa23f407985a51e9623e406f862b16aa064447b874d08b61b3c16c88c481e70e84410801b11de03cc47e856d08822312079c67d0049006e01283a112020e8400d867d11f9006e1d0801b11f207ec41080f311e23bc471880df024204b4074856b11ee004426d84b5055d03ce1d0801b11f207ec41080f3097623dc008838709b503ce33383b10742006c47c835910be14e4208401b8742240433e88fd0742068428b801b01e6208200dc0f103de38f40e5801a81e703cc1f183f101be3bc406643f1874223d471f87210d3a132c55688c481e716440d0809107420f8c1dd8a8b11f638e438a8e6f07e223c47788e3101e2082474d850501e50fc633386770c520fc2294c67d00ad145e1f183d5019910465cc8ff886fb10441be45119d82097202ccd9701ad00c601880588a0301bc330442f8cb610ba12ecf9904b90ff610a83fc855f325c157445f88be09721f2c54f07c90fa61f48c20896b06c47cc44a3801609c413d8b9a8933091c619449389de05e424a448f9f32117e32582ac88b7004426d442f86f21a4a159c2b316660a1c5a442b384fe0a345cd41fd874a247a08ac1fd056631b408a8cd48567043c64a4109820a00a4159810917f110461f183b907761d9a17dc4111c21041608282fa884b1094143828d18411096626827f185910461468db086af1044142835688230d5c1458d308807330c1438cb0880302a425a84a287a7015446543d1877a0e0a159c3d1056600a21e8c2b30e610f2650a805512090e56428805510490dbe645828b1a6d0cfe07f87150d721c1c54e851713a10c3e32d866c8613092c306410d886e025207cc92b1242249c07c89228213043c0848be6820b043408242fb986e045c39640bf868a02fa10cc1b9040507f66b38c8b020e336a0fbc3a11225070674c85d1068506be1d08902833f0e844394105856630dc0828cb0833728ac1d089188317062c493838b1231062e1d0819a8023004402b40cf8ba608ba05ac3d3061e0f6203ac4331cb5004600884eb019e0bd4068814b0a5207c419f80b50426163c03a850b1d1e02541f5811980c6396a03ac0cf079e034417a833f1d060aac00884eb029601c429481f103f201bc206844503fa01d40d680c90a96159c314858f088e0d4c790818b02320e8402a819b872a28aa08cc69704321dc478587150e3239bc3548c1d035e21ca03ac01109d6033c17a80d10296020c05a821300ea009a067c4eb019e13bc08c819b1e121494116419b819e13bc3258b468233033c27784eb0426067c0cd864b0611033e00884eb042604640fb86f7029a053c06781c082330e9c08c41c189d6004405a81e709de05e411641198232084c275801103821bdc0a6814f119e033e02f80ce838300447a58ef103f20e7c0b3c9270ec224aa05ac0490086052a008c0e9016a0f3c0d88011038207dc2a8854f03ca059a0e0c011016a123c1e785d309d613f477140b5816a13bc27580b501e2125409185350b4e16a43ac40b581d203b4109833f00a2009c03a8e828023163c05a80110a0a066c0bc81c105ea05b419f80d10abe) (q (ReplayFast.packedGroup 6 0x15442ae85570ac60084009848d0c2213bc0e8825c8027008433e8013055e13dc03782af06be00441984013804202542ab855d0aa219f427780d70026032403780b68027008427780950566004c2a885630096029c06b80d5014608dc1ae40d5839a07c415c40a380de0084277809509060acc00980a30cfa03540ad83b50432053a06ac0d701aa0ddc19d40d581ae155c2ae855101b903260e680dc804313bc04a80210146012c06a80950042028c025864b026a01bc02685570aba15441cb80d901ba08040e6846b04890086037864b04360252009c0c90c96084c10b80c90026008410a80950ac20ab4241864509ae09b425882cb01b21ef210dc6e909d613d2064c273091a062205bc20306b9025603780c909de0254275848105ee0aba04ac0c909de025405b84ef072a01bc026848f0c960bdc1a9816f073a03f20b7c13f05fd03f60f580fd051a09d207ec1eb045e0a3c1d78be4816f268c157816f08f1025606486f30c96032437985550ab6153c277867d04ba025419b84a906f20cec037821b08de3c4405b409589de032412e86f30aaa156c2a781b1066e12a400b814b029a0de419d81b7012a3f72064c48b091a03f415980c909de0b5c09c8419093d0e5e10a8acb034601b21adc4510a5e01b216bc41901ad0ace277848d00f903f6037848d01fa00b415982f701fa0b5c016c4ff005a3a3a16bc48d056604e422b40fd80de123423d848b1722159400184f705ae0d6c037800309ee03cc2c780fd072e1a6c56d828d15790156037892b00aa29421ecc06f1c89023604681c086830d041b0c45303810d561f3804c865b11647ae81c0859f01dc02641ef977e01320e0c1ef03820e8449841ef838219f40f7426f80de0f620e0c06f038219f451a41c180de09bc48f81c10e860f1c51b41ef874209bc49981ef065a241c33183b71dc20d7c167432d86a607ba0fecefd009907be03783a103fa07ba137c06f06aa28ca104c06f04110136037826f0742235c23683610cc60eec204832d109e0e6c026885a88db00e4137c06f081209bc4aa88cb065a0f1c4d544098cfa01bc36e44019ade1d4c6904269807e010c15741c180de11b205bc54f04ba0abc2ff842f067602dc7638268816f01bc12e842f055e0cec2b1854f02de268c0e0804f0952102420c8201080202dc0c18017012a3e0a284c65b06750d061c68deb087e0d021edc06f07b507f6037839b03f90d8603788c7074226521adc13906b50b2e1b083b9093a0b2a1cac06f0729139e037868282c701bc0b144cf899e092412a8dde899f383c1268dd0896b328c1478de08947149416344a1997219c465a449987e63132201c499051e100a24cce11050a330a242cd0304f633da236ca3300aa247a1c7c25d090e035a1aac3a1125d0c7e02484d685fb0ccc05f42699fba099a131c38f04fe0a1464d421b840a0d5a0e5c06f05f9043e03782f6819b0334318810e8003044c000418184c60a341478a9081b3072c1aa407d80fa03640c080d708e619420c0c2af01b319fc17b407d896e01f410d82ae80fb193c06b80a505660b5c296846d0302036419d8485085e15941bb826906a601f2134c31f0b6a09a2235c3a706f90be603782f8806f00dc23586c90b8e17d45a1446f83720822230c47916c5116e1f588ce830f1c0c0c3444f826a0bda008c20300220822204c01f09ba037420c81cf0ac90e1e1c3828f04f632a21d8cdbf18510d361d88dba86070c0c62b8e1b087a387a181c30318aa10fc70e430388760c0a18ac311004d0b6e16d8315051e0bc216dc34d05b50fd61428bee87e70a1c1478be687a737a413c8cb083ff061428781fe877f0efc14282791aa10efe2378c8886630cc46b58285191d0cc6147840880fb118403e83308763376c1218e0285630ac46ac427d987e09f45f440958a1e105404a433d926a24ec26182f5104d0b46168891d0cc60cf434b81ef109e0d7c43141ed9d0a15040f643a390ca01544514395874e0e8c0f740ad815a399a196c9a70742234a193c32d185e0c9c611432d86460cb462942738426085c06b4245848a09ca17dc2fb050e09fc6e3438f88b632c2171c2e310a2209442a838f078e20ca1c7c39505c719f442942d989961324261891f1242133c49142cb85b209ec1468daa8437193c32582588397086c11781cb076109161658ddb048a3162165c253093109d612982471871086e146827504360d541298c44854f30e41238c68839709340e5427384e636ea140c24d1a5909ce6cc824d184909be1e989a6845f367c6e4824d18590896081806f09e9071605280da82df1284142828b166505b602c81178c0617e406b410f871e0e9448a40eb8742014c40c401b8736006a029c39b009b0d7c00d403987360d4c00d402581e60092016c16f007213bc11783330072014403784ff15ae084c2ae855b0ab2152c016817909c6014c0b681d5052e002c1c180eb0ce22f3c5d6836b0e96045c087804d0b722b82016c03900de13fc56b802d0596034417181d481d72ea45e6836b0e96045c0878a830b722b62016c22f0666071427f803915ae118c0758671005a2bb45cd8a9b171a00cc38d81d30016027c1b580c3044a0ca2016c22f038a03ac338803900de13fc56b82130a0600b4555871b07ea002c15b8aaf0bc62a9c54a824b0db908be7418038838b) (ReplayFast.packedGroup 6 0xbd627281c0811302240e042eb888a070216bc4430381020e04181c0810b02140e0408b81160702165c42d03810ace21581c0854f0ebc1d08908851b0b5c1d0886085030a041d08862835f06bc159428b86ee0e844354287866e0e8448541f788aa0f720cfc19f059506760fb83de81931d8c064417f82fe31820c7cbb90a72063c3474161833a05820a7c2e5009901f602b807d074a03fe1a980f281bb13b40e0407d80ae0e94079835f00f9035625e857080fb14a406a807d0742015206ac3a100fa14a41e48285074501f629483a100fa0b5c06e8f15059501f61d0807d08d6053c78a80d480fb0e84761871501fe01f41e38a7b07bd01f629c807d18be115a142c165009909fe27081c0821304240a5c14b004109f61e9828504e232a213dc2230681099e02883bd08c109666208439087e30fa117cdf71bea10ec62141e188a607040f0822f08523122117c439087e311a0f0c453045e070207ec0fd07d232ba0efc1df03c108be7078c4b087638220f1c5d309f907860f081e306e908ae1e583b4844308dc264827483d70c2c142840a83af12641f983f483230644142828f1c15071626584c7079902ae17d8963015506466578287197d0606229842282df036418681d0826b1c5473781d68247110402640fd850a0a2c6d740eb854e08ba059c34d061236b203ec8b3074203aa037c2af01ae01bc21280a5016614ea037c2af00de035c052804b01b60c0424f805680df01f402b807100de0bac07e407d80fa015a07ec1c1087a0d3a059c13306b901be4df8287137e09fc6e1403185ea192c327806f016600c413e813f08e100c607e849b05ea02cc037864f0c96040c09184b5006204fc1108d868063114c0e08031051e0fe4714412381fa126c17a80b300de193c322864b02460704229813f025204d40b78c8f08ce360a0b7c28f032104d6037864b01662d1c17a839f074e08da091c0fd09360bd432580b30c8a048c09a828f1c5a135c6f1812905aa3462091c43705ea03f4115806f0c9602cc21f8439089a13f42d4826706be142a07ec2f500de192c059864f02de07ac12c8453038210fc21c844c8167192c17a84ef00de060434682ad009a02cc07e8413073902ce03782f50c9613bc0b7406f8c9e191432582f5024601bc00980b300960712059c64b05ea1914327812300de13bc36a406f80de02cc22981c104f6133431084bf026909ee0378453038202cc1468621026a310413d83f8851b114c0e083f107f20a341d843f987f23892266c4cd087e10e4613828d18b9133626b828d1b82372c61584cd19d5135e634843b1c4d12fe21f843918ba09ec61f44a788a607045ff843f08722ff2181c30306c111365f4828f18b91046009844c806304d42088beb006232ea208c41108722fa2251c4bf0976070411b801308a509f6229827d0381127e00984da891f385421e8e0c802b00547094469856a0adc68744299c0e10f47074413869601b217fc2ff0742250206ec3a301b90f5e27181c0822b053408a8020867f19242734147828e17c4010425789460f5a09ec4f1038104e637b8412826b11a408784ef04ae04f409a813908a6070419f842908763602214c469021e095c09e81391b090cfe234810f04ae04d409c8c1684af10a412b832f1955095e23484ef04ae0cfc3598bed093e3304229848e893f11a408781451919123e20881c088d30a7414f8429999219c46654423887a07021adc2af158a097219cc29f09290b8e21481c084ef004c1e740218a520b8c1d0882b105e00845dc87210dde07f2126c4bb14f9086e21182f50435044e021866f0536169c0018230813312dc26081c108a612f424e85db01320a74148829f0226300c107c5c10c5a1cbc39285e8822712f424e84b702261c8c63e862d0e561aac7418333067231dc6408c6b06d60ca204cc4c1097a127408185db096e09342e28099005e094c7d940998382297c5308099180617ec1ad872681330a8414a8be117ee00d404f8ffd0bee1c9c0e583cf08d22cd435f86c70d9a1a64107827706ca0262234c321064602fc5fd424d8982070425e849d096e2aec2348bf3157a17ec126835b19c511a66768bf3054211a217bc86907420bda1bcc94307420de21c3c36500b109f61c3833f087210fc13e8c5c889f194425382aa80df01bc227448380de26d2008c06f00210e8e03783a285b301bc16c42e380de0b8a237c06f0d3d0f2603783c881f301bc07c416780de059a05ac06f0169066e037819a88db01bc375418b80de062a1e6c06f07990df6037837c88d701bc3b4409980de026222bc06f0ecd01fe037807e883301bc80743ad80de0eb2066c06f0199102603789d887cf01bc4ba400380de000a02dc06f00b508160378204840701bc10143df80de28621eec06f14810ed60378a38875f01bc507439780de248a1bcc06f14910dde037889e866f01bc50842ff80de291217bc06f11390b5e0378892859701bc45342b980de2452159c06f140d0a06037889884eb01bc493426d80de241211bc06f1241086e0378824843301bc432420180de24aa0e8c06f07b9056e03788b4829f01bc4bf40eb80de25ba06ec06f10f1036603783de81ab01bc52840c980de28b205bc2150426029e2b4804c814717fc133850d001e007c2f640959fc6094c140402180de03ac1714013812a)))) (q (q (ReplayFast.packedGroup 6 0xe5c03e82ff01c20134086c56d08820a1c778810c812f015c33e8629096e015c03183a5038a0a84149829d024a2b6c56c8cfb0592025c67941c580ae12dc14483cf045506e668d8cef04a63012017c057053a049468d802f087e018c602412580ae049426582ff172a0712031c4b7007e076c0498063096504960928ceb0b9225643978e770656333466e81b902a104962ed820e8133015c26084bd013200bc33e8206805f0a741498add15be346c6778cfd0b8217d4307872f1cee1c940178125180a025c67a4207898601f4315894a81330a4c68e8d1919f6026416682c91a16190467941db899619f417f41d389960bfa0d4c2b30381069e1b28576834b120420f41a38c92015a0cccd3d1b1e091c6a641818a5e0cda0b8c07d04e9055611a846a826f0e9c1cf8274825708dc25c8396812f08540308239047a025c759411581ae123412e40db85961b940e04067806e036c58c8b1b00ce01347ab823906960a6a033c0671aae017403084e881b700dc69b8d85182a094c026403780ce355c05d8037040e09e43598c8b01b612343258622806f02ec14f8d87053a322c0338d57022a35fc03e8036822b02ec0338d57053e361c2fa829d191601442ea8e83159e0ccc6918e511ae5036e6c28c15030235fa033c0db00ae019c08a80310256043c148412b81b6019c08a836f052a030e6c386711b15019e02b80db191604ac6b38fff0062361c1478291009a361469b80a91eae094c0338157182a03dc71880c282570b7405d40db81b602ea083c07d046d036e06d82931ffe0c7c1f140db99b602ec11182930d8a0f8c6c4849b05aa351a05dc0330099027e0528658812f00fc0cc81a3011e031a01dc3450692093a019c0330016025c30f803b0016069c01980970c3e19040058033012e187c09b824e812f092c1218d388077002c0d38061026e19041e380970076402405481571cca0dfc71885e50bbe03dc09584ac812f04dc00583c700763eb41bd403b81920d9c0d2400b82e200ec04b85250ba6002c12b831709fa051a005c299049e0d2430b81070015025e04b803b02e2027c05d82970c82093a05dc09f012e00ec0b880bb0065030e365826a81770aac0308043042608341a480bb004e06b413080c9034a096c1b3821c81770184021821301760ef433781610b4e2b3a05dc349055603240d283671afa19c46bc409f806605ac12a8d8d0ce2364204bc03b00660ba412b80970662015c052828900920e7406d403b806605c401d80c3035100ee01d81a9008614942e98ac7159e13f419081db0532027c12582b0813f350c6428d3f0caa055404f81d306d60c1436c86ab0d321b8405d82ed075105c6019833305fa00ec02181a9158e05c20d4cd4f049636420b8c333006602fc061c0c30ce23632061c24b0ce2352a01dc03b04aa06a201dcd490492305a019cd69056e16846a082471a6235bc021832f04ae354411385250ba62b1c6448acf06420ccc04f8d211ac23ec40aa803303a60ca436c86990d16030c0b884630a0e00ec200432f9ade0cbc3388d6a856f04dc6b082b706920d2c6b18367019238ec1bdc07d06f90d761ae8056856f08340ab81a7028e1494113cd6b0ce235ba09bc34505fa08340d3410d87160322083c2150546051c030863f008614441e883bd0abe02c4013817b011e04340a682f5027a2b02005c157044e0324005836b19a5002e113824f0a0203247d8800b0fc609545b5400b81922dac12882c50192041c1b58d2f0016149409b82898ca2015a083c2ab0512321c08380570c920532144c36b0191093e144837b0191089e0d28d531ac2089c15a8cd6844f402415b8d74834b089c0d28c9e844f032412782270c8235c2127c04d1ac2304c0a3824f0df634ca113c365044e0d9c5898b110825089e03e8226878f35dc69a82511ac509de0688031073a080c01041af87ae194413b836083371bcc20883ce819306bc294819b078e013406483e98a721c7459443df8112020c1ba428188b2040a06ec0dd00ad06be0d7828087631b94298809305d50b4632781ca85730ec402b41af8a5201f415c82d106b206ba1eec13d06c10f4e09e8056842f085c02b43cb879e015a1e3c07d05710ed6018805681d303a401343a1859614c2168c19b07420e6c16843b186160b8c19b43af85660cda1d2c2e309650e8e17181c082070b8c25740938206024a1a7c10309f50826081834e811f040c04740fb820603ea03dc10300f5081608182048397040c0e5415182060822087c103021d00860a8802082930524010414d829a008217ac2f5004102260448020827b04f4010408381060082046c08d004103460688020873b13ac010437789aa00821aec4df004104be0978020827704ec0104145828a0082090c121004104c60988020825b04b4010413f827e008210bc4f3004104ae0958020828305040104143828600820fcc1f9004103b6076802081df03bc01040f181e20082074c0e90041031e0638020826704cc0104081810200820f8c1f10041021e0438020824f049c010412982520082018c031004102ae055840283932ffc1b0409580e20252051c217014502d60e480b484af095c1df4093886e024a1a7c43709f10d3621b841a868310dc21041c188a2070219bc44b03810c2e26c81c0861311240e04301881a070217dc40f0381) (q (ReplayFast.packedGroup 6 0x18e02881790baa03a41a083d70de60a740d7856300a205e403285d5003a000c01682130c020c3c0ba851306820f5c03180070de502c614b9019021101962ea80510a9e11fc244857f0682019406d8291016219142ea81198c12084c0d486c106c502c603280db0522007423f848b091215fc08c85d500a20d042a8854d000600b410982eb0c8a04a405885310326022a094c4ad0a62065410f40db803a11fc24584890afa15fc03281190baa01441a085510192000c01682ab01b60bac144862920320a040c5838b0182151c02781b31e21036e15585d500a20d0406d41198baa01441a0808d00620aac06dc109203206ba032c57d09cd007608c8291003a0ccc1f2401d82320a44032817b003a036c001802d1e0604a4096867d040a07341f7412d8232072c00e411980ae01940bd805102f2046409480cb035a0aaa094c5d500a2084c0138197023a0404045411d959e06fa08cc67d00a205e4032817b003a036c001802d042608140e68009055606b4013811908fe11d208cc0030dca04640f281088233073441a4065803a0194076c04d00ae19f4057c15100650196032801d01b60a7414f8291039619f402885d5015e0d042bf8b9d0c9e074c10340af8c8a182410983d70dd20e0c18981a906c5019600e80db00a201ec047830900be0174032829d053e0a44374838107060c340e5867d02a21022032c01d00a2023c02e801700ae084c33e8065060e02ea032c15108b5007605780650062007409380ba803b00740688051015e01940bc8031055606b41ce867d01b6084c01080ed004e01fc1b840ed803a02bc032867d01da09da00ec0d1015e0194018805102f20aac001802d02f611f400e410181d20d02057c0af01df0e7402b40e9959e3b2a057c0d100a203a40a6814b023205e433e86e9015e0042074c0d101b6000c02885d5042600c414f829102321ba41c1812902920c34074857d0afe0d041658011005a1eaa074c6e907060c34189821300a204a400185d5005a0fdc21987ab0dd2052400881f907cd01960018051005a084c074806508fa0ef2032c0db02320194080812d02f601440688003005a11e415580ef003904060688021053e0a4437483ee80cb05ec2ea805104260bd423f812f068201940be81be81d301340748131025e00ca074c0db00060144016821301d215440e783bd00ca3aa2074c11901b6000c028802d042611e4077810107020f4418880e902dd04060688291035a007401083710022079408040ef81da03bc1f38291038902be06880db000601442ea802d042602340bd80810682047401381290afe02bc1b9412987a22ed418a4119809a04640a081430065046609f800300a2084c09483bd00be0462094c003042600b402880db027e15fc0ff8479025207120ffc3771722116476883bc827f034406d800300a21754016821306820bd404183bd04ce04a40e284d109cd04a60688213027e04a414883e7176a116a06dc0db0402015a06dc5d504260e440ff82b300060144016821b01b607041af808e843707fc10cc3d7042b09fc27341ff8ac6153c02885d504260d0402681ff00ae19f41e0820100ee074c01485130c9e025a107cc4f189907fe2ea80510682015c0ff820181a20e740cd41ff8d6e01ea0d0c0a503b904ae3278056820b0d8412c822e81ff19f40b9407984de15542a785630ab601e40528605193e04ac0a58109020a10bc19380fe825716ac2aa854f0ac6156c03c8605193e07440d081e7003e003c349812b0a120d4c020412b86a608c203ec07d025506d603e821a830f01f4368418580fa128a0b9c07d0441000603e800082d301f419e416780fa0b620aec07d08dd03e603e80f882b701f40b340e180fa03820acc07d0da502f603e80bc82a701f41d640f380fa2432060c07d072d02fe03e886e812301f4136407580fa1852035c07d0431018603e820080b701f44a5404f80fa056a023c30b0745006602b805b075e01842a5854902d219f402385a7009e1be419d85af018200c40c681d30772034c05f8019009901860b4867d008e169c02786f900b60cec018818d0922043c2ac855301a6013405f83af03a6006600c8093063100662d8801908660d1c18d404782d2013c02d822d004616bc060804707060332023c04702ba061a02dc04f02d2169c025805b00c206141a082b303760702030c04f02d2016c02680310cfa0634079830103a601dc75881bb03fd016e026804b0062063433e80f300b60c040e98077042a05cc0da80750125016e74185a706820cec1598645017e179a027c1690062063433e80f30b4e1254741820f009e0c940268ecb017e179c159834103a63d0418c404f841e05a424a8e83055a1ba401885af02a609ac02780f30122016c013850502ba056459c83b10a620c9c16782b280b7169c2d884330bce018405f806b00b60ff41a081c082a7125400f845d0b66054a107c64502d3083c33e85a70512178c0c680f302d201f414480d708e603440268389073609d42618396841f083c24a421580fa163c10f80e115a5074e26081d2841f3a0c157420782a2019a04bc1510175022e045809683b70bbc1e141c58c6e0a22092c1cb0065025e042802680c7065c1d0402f896e015c03183a500fa19f41cb82e7024a025c68282a1005e3472092c4b700ae018c1d2807d0cfa) (ReplayFast.packedGroup 6 0xbe21880f6803314a4009829d001600ac026801902a200bc08f806504660634732402f802600ac00c815101320a4c01d802e8133004c015801902a2044c0058067009a0a740508ba303a600bc14181a9047500be009802b00320544089800b00ce0134150829d08c601940cc802f093a0262050c11f02ae019200cc013009a0a8414e800b0056044c1ac80e906be006411d80a1018a0c641cd81710996130c06cc047018102861ac800b01d2044c0158ba301b2065405083d881b30dec24180d901c23362009c013021e00aa009c00b002603741b080ed002614a4005802b02a2019c09b839f02cd03761ca8529001600ac09b8393073e132c71f81190e2a39bc0b783c91312018202ac4cb02e5002e015800b009a086403b805505ca121c107805501ba03b60de80ba81bb00ac16880ed0055032606e80c881630d94058405781fe015a03cc36500f2015a023c04700ad06360c68056832f066c02b418b87ba015a0c2c18500ad060e1b28ab082fb113c02b40138026015a0bdc50900ad05e619d805682ef07ec02b416d86ca05b20b0c161019105d622f805682c70d940b1417386ca062a0b7c573019105ae02b83650a7d05961b2844682a70d940a9415f8b0a015a066c365019905661b29018829b0fb402b41499e6603220a3cb9500ad05161f380c882870d94303413f877a032209ec1f5019104c677880c882530d94394412586ca18e2089c64500ad0406321805681df18f402b40d1839a0322052c62f00ad027e1c080c8813b38ec064408f86ca0742019c36504dd00c61ea80c8802b0f6c019400b80620054169800b055e193c018801505a6002c04e82ae8017002c0188015045200ac047809f0cfa0094050c39b0039027e015808f042a167c104400b809a002c02ac64f0139005600a80bb00aa02760e5802a80ab027c00ac09d002a139a00ec20502e2030402a856d02ed005604e802b00620f3c32782ab003a11dc26982050b1e0054054847d01f50056018809d005605441eb83cf0c9e0abc1af84d320360074231804d046209a400a409d8cfa00ac026859f0249005617280148093000c1908100806300ac11280d1013a034402480310a520292018c0d10092014401880a100ae033c1eb40d180620e3c03784870a1a051c2cf833e813b027402b80a1006200ac1eb80130342033e0eb8191087a07aa050c649080d027606782ab00560b840ee839f014212140ae808f8a52134c2734031811e010c01582e10a5200c404e80a5090e129427384d3090a0e7c0ae40a589ce1924155409d811e078c015808f0a52054421384e709a600dc102819502be044c32182da811f0e3c21381a3055d00c6018838f084e0d5a018c08f00621924198408f805607740528487058d00c61988407077d00ae0778030802b00541078671094200ac2478d071c2e02740ac4031876a015c01880d1011e004c24a812903c604b60a5850d025d023e1e7808e8043052c0f280208063034401883b502370f2c047400980120132044c0070671020e1c5839b0192009412f81da8063020c01882f88107034402b867d00261254096825d01120f740c081b109521374286811b0106023400f857f030604c4101814c82630ffc1b6833a825b015c06880890925034602b80d1002604b2097c1e104e20412096c031009a04b416f81e0825b00c4096408f811e1252096c133017504a613180fd08723f9208ec1ad0191022604482fb06c1023e00382ae80bf017c0ca808e8233081403341018dca03a404740dd877a1482031c5d10511007600e80dd00c5025671880c880b3035c1b6805880c7018c0264073802e1962031c063003a0c240038073000e007418482d7012a015a074c35f0049025632782f3009608445cb8b3304a629ca039c2d10ad101967f180950551018e00e813d09cd012e3898aca803b001c074804b027605140d5801d000e03a4025813b028a0402025c00700960b440d5404b809614a41a7834d054a01ca025c529000e018c0258415069e193c080406380ca0b4403141018c920aba074c057013f01343278032803b0abc2e8801c80e7193c031c0070356018a032c5d10349018e15780d70096027a01bc0a9005b017407d401d883e012c1ad4007800e3a0a008c30b00ad001e1af8007009a14a4008806b003a0024026835307920594030401d853e06d4035815102e601cc01b8e9102d500462948007009a2b5c00880af05220e2c064833307ca07a2008c0070baa014420f85290022139c0268031027a0d4c00e805b033e06740c78071008e07041bc823f0976133a00ec04d003a02fc14683b704ca3bf200ec04d02ca0fa4235401185ee0f345dc87151cde0d4c153896d03ed00261018032800f14a40038011001202ec01884e68013002405d800702a1002600381510522001c00e80030012014401686e5011d002600482dd0baa03241d5804d066603a43f18073083a01ac31980be80130ccc1274007842601440048063010a0234001802d00ca001c0c983b080cb0024031830900ca0144109805702f2125c374845d01160ccc0ba40db87160302004c5290012139a031c5d500a21adc1a040098baa0144080806300a205e42ea801d000600b410983d701b6191405881c1055614bc16580d1001204740ef820481b70f5c031805102f217540d782910231))) (q (ReplayFast.packedGroup 6 0x6e000800f0a72006c0fb8c5f00720a9a00dc00f076a00e400e83d3003500762628bb90e421bbc0fe856d03de067200dc01b073e062c0e081a9000e0b2c12080a680372ee439086ef00e2063c0268efd0339003e294800e80330ed40a080cf07a5003e007820300320d642354019801e016c332800903b211b2007c1f1017e016c007828508d5003e01c80098a5205c2001c163076a00240078133055e03bc0014017820e12ec060400380020ed4004800f02660abc12e81830136050c0938141096200742d88003086a01343378389019a0e2c08380c1003212ec015817301ce006a001c3b5001e050400e8009026609741578183002e00ec0018111066a054c32e804d00f202ca001c0010012003c1da8133055e097400e8503030605ec0668003015a167428a8580803b0ed4004800f02660abc12e8183003e062400e831d008205e200bc3b5055e09740c180170b6209041a980cc803707e4027400f8036002400785b50a060ed41c38021024203bc1da83870446029c01183e10a5e14ac0364023876a062c0f084690209002600d8529000e00240c583b500460a2431480b1020a0da40b9838b0ada14dc785813500c1008e0038009076a0a6415180cd020a052c1b4835f00fe0c0a004c007004600b402183b50282084c0998127030200a41448ac70a52023400483df06a600ca014c3b501de00a4155402d8086084c2d385b1003a08c2014c6030c760b8c0b24023819a00041c5810700c215d429481730a6e1dbc1a9809080370ed41ae814107a6085c09d81a30556006c012802300020e1408380c101c605c2011c025070a03043158060801f003c09d817700360332007c38b00020ed405b8107001e0534144816d000e02c40f0810505560ad409081c9094e34642328d10801f000408383b50b5e003c1448387014a001c03080c10a8a062a007c00f019900860d3814a801f0ed405b800f02a6008c00382a3060600840474023876a029c12e85e30bca04841f084b30045007600783b5028204cc09382ab04ba05341c58001020e001c03083af01de151420280c0801f0ed40b5801b001e180c1b185e30bc202940a0801d000e0e2c011c001020e03040308545066d0076000815302820ed41c58107018201341c480b30976023c0fc8170801f000400d8127026605041da816b051205340c18979001e026c00e80198002050c2588321076a00a401685c5030e008c16189ad003231e2011ccb1004631d2016c02d1b62008c673402d85860af41608ce90c82338a014c3b5064201340168db719de0aec15f8028805b09442e28187196d00a61288da10c8236f200ec14309620c8400e82b3009a00ac0148e1505760afc6f286411c4500ae0018ceb15aa34041218cf10e26070a014c2c31c1e008e24e80da803b000420f801d00460b0c00080191c55008e00080191c1d00766758d1118f6173c0c3401b803600741a98128803b0ed419080a70532057c074838b06a6056a00dc3b5024a05640638101029500661c5807c802b0184027817103da0242009c001055e10e40c8800b8baa107a002c00104fa098c4bc840280030054009800b0236044c00080130796002c294802b009a0464103801900ee00147a0809307f6006a002c01307960054005846318522fac6328c63000a00d42f983230079006e0ca801307960054005811b01120ab4374802b006e06f40f34019801600ac29480010232004c1e58207032a163c00a811b009a022415686e9065a006c0e080370032079a00dc0130016005408d80890796125429382eb00da0c6200cc00b037a0702000c0130016005408d808907961254294802b00320134102801b043e074c0708cdf1572333c66e8ce1156e31b4000824717e23344175804a8037004c1e580150016046c04482ad0056051c4ea80a9005d006600983cb002a002c37484950a5200ac02680191746074c17d801b003a017c0f381bd02a10076015852900162e8c17f80e50026005408d804d0112016c31581b88037130c08680c08033002c294802b0032006c196838b02e6130c060401b8a52015401540198026002c00a811b009a0f2c04484950a5200ac00c818d065a03d473284cb00ee05c402d83bb0036105c04980eb048a19c401881551875006e009800b002a046c1e58089055a1ba40cb80828033004c1e580150016046c04482ad015214a401581d3006e03ec03481c0802b14a40098023005601640e98029019600641e5827301a6025c0168085011601340c9801502720dd40db801d016a006a02cc01900260f2c04c8029005601342c682e5015e00540ea819506b206f429884ab07b100a600c8013013200a4003847b022a05fc053402980460064005802b03c20d8426582e702e1008e005801900260f2c04c802b0232008c02c805d000e00a40f0810b03920794033405d82da029c01882c480b3002c00c801307960264011802b040e017408b8059037605e202ec013000e008c005802b02320f2c00c82070196034c13983eb013a00c404f83d90e12017404982b8813f002c01581bd040d02761ac80328047002c015801302320f2c10380130196034c00c827307d602640508149013a03440118297201200ea011c0130016027c06b80070045028600c800b0056054c0a78e008133002c00c828900260f2a01dc1bd014d) (q (ReplayFast.packedGroup 5 0x1ac294810702e20e6438a8e6f001e3bbc291820a801f00040038061001e000c006852902a205c408380950a86013a007c529001a001c0ad400d80160014007801080170004003805700050016000800700c2002c00680c10c5603e40008007020e018400180d50e0e1d343328ff907560f14002400d80160034007c001000e14a40b88107001e0e62006c001000e14a40b881070016000c08c8195001a3f2c007c7151cde01841ac89890121003617180070a5205c42c685331cb601d2005c0030a52081a003c0070a52016c1dd800305ce00e4235873d12d9001e00380030ada048a003c0010016000c01c839f000e0a9c0ce8e9d0cca1c5438c8e6f0dfe1aa41cd8025009a003c2c3851d0a32147c5ed828d0dbe03cc00682b900ee07ca007c03907760672005c39b0015003600080390ada000c22082a7033a071c143400b8016000c2c88039073e0094006835f02a10036026800d041a2c740018175007e0122006c001009a000c032823902ea0034039400b8002000c2c88039073e002c0268025052a03a40a88113001e019411f8157025612cc10384c902d1003e2c8800302a20134106807b163a0004001812b018601242648045057205a2005c003004a16441af80968007000c1da80ba800b04f41bd40038006003c2c880050242002c098801e8017000400d8005020e04cc00785910026005400584c5008d004e00d800f0b22005a002c3b5001e164400980050036018404886650032013c00a899b096e037c0a54019801e1644009801b002f07c40ad40138002000c00d8107001e16440308359040604c407880df0ad60302002c1270006006c00785910026000400d8107024e0ed40c48005001e164400181f1010206dc0468087027e131400a8161004e047428880c90abe0512009c2030262056a005c001002d00161da801d00160504099812704d2001415782ab09ba0a240f5801309fa169c0818350801700741da806f003a0ed40108023000200741e9801900a2002a011c17d02110086000801d076a006c007813b0c42041c055824d098a036200ec3b5004200740008021076a006c00781a301de008c2e883430bfe17f412e838d024212c40c280c0804709ec0964021800215bc00d800f0b220ed40a08133024e078c002825d01de3f942ff81b101460d0c04d806301fa02f4337841905e2092c1288c92803b00044bc81a309de04ba00dc00f00360074029828d0766067c1328354803b006c007801d0042008c0f880290172115a014c00f003a071c0104023838e067a010c01b000600840f8813101e20a2a010c00f0b22007e1ac8202803b000400d835905ed) (ReplayFast.packedGroup 1 0x8007020e00140608061000605742b58008800b00040038061001600140088003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23351 : (runProg 6 (evenMask 217) (s23351,get4 s23351 0) p23351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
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
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s23351 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4588 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z825 u78 78),(R Z5642 u127 127),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6743 u116 116),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2718 113),Z7661,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z172,(R (R Z4948 u56 56) u84 84),Z172,Z172⟩,⟨Z1107,(R Z6012 u116 116),Z1107,Z1107⟩,⟨Z1981,(R Z6899 u122 122),Z1981,Z1981⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z352 u87 87),(R (R Z5126 u78 78) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1254,(R Z6234 u16 16),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7113 u116 116),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3672⟩,⟨⟨(R Z506 u78 78),(R Z5273 u56 56),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1516 u94 94),(R Z6432 u116 116),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7378 u16 16) u116 116),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4755 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R Z5694 u56 56),Z906,Z906⟩,⟨Z1781,Z6781,Z1781,Z1781⟩,⟨(R Z2782 u126 126),Z7805,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z5015,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,Z6072,Z1137,Z1137⟩,⟨Z2018,Z6947,Z2018,Z2018⟩,Z3417⟩,⟨⟨Z381,(R Z5149 u78 78),Z381,Z381⟩,⟨Z1307,(R Z6278 u16 16),Z1307,Z1307⟩,⟨(R u43 Z2223 43),(R Z7176 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3764⟩,⟨⟨(R u107 Z557 107),(R (R Z5372 u84 84) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z6486 u122 122),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R Z2483 u108 108),Z7408,(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R (R Z4176 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u87 87),(R Z5767 u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,Z6812,Z1859,Z1859⟩,Z2870⟩,⟨⟨Z271,(R (R Z5072 u78 78) u127 127),Z271,Z271⟩,⟨(R u23 Z1157 23),Z6116,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2056,(R Z7022 u116 116),Z2056,Z2056⟩,Z3489⟩,⟨⟨Z397,(R Z5173 u78 78),Z397,Z397⟩,⟨(R Z1385 u28 28),Z6326,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2301 45),(R Z7308 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3868⟩,⟨⟨(R u45 Z622 45),Z5433,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1585,(R Z6624 u122 122),Z1585,Z1585⟩,⟨(R u49 Z2523 49),(R Z7469 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z4312 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4909 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1078,Z5960,Z1078,Z1078⟩,⟨(R u109 Z1931 109),(R Z6869 u116 116),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u23 Z308 23),(R Z5093 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1204 23),(R Z6162 u122 122),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2086,(R Z7065 u16 16),Z2086,Z2086⟩,Z3598⟩,⟨⟨Z455,Z5211,Z455,Z455⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z6382 u116 116),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2326 109),(R Z7332 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z4016⟩,⟨⟨Z752,Z5592,Z752,Z752⟩,⟨(R (R Z1624 u87 87) u127 127),Z6713,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2613 113),Z7553,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4498 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4620 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z829 u78 78),(R Z5659 u56 56),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1755,Z6758,Z1755,Z1755⟩,⟨Z2731,(R Z7668 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z180,Z4981,Z180,Z180⟩,⟨Z1111,(R Z6022 u122 122),Z1111,Z1111⟩,⟨Z1986,(R Z6920 u16 16),Z1986,Z1986⟩,Z3322⟩,⟨⟨Z357,(R Z5130 u78 78),Z357,Z357⟩,⟨Z1278,(R Z6242 u16 16),Z1278,Z1278⟩,⟨Z2175,Z7125,Z2175,Z2175⟩,Z3688⟩,⟨⟨(R Z511 u78 78),(R (R Z5323 u56 56) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1522 30),(R Z6442 u122 122),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7385 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4762 u78 78),Z35,Z35⟩,⟨Z927,Z5711,Z927,Z927⟩,⟨(R u107 Z1815 107),Z6787,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2787,(R Z7833 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z5023,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,(R Z6084 u116 116),Z1144,Z1144⟩,⟨Z2032,Z6965,Z2032,Z2032⟩,Z3434⟩,⟨⟨Z385,(R (R Z5153 u56 56) u78 78),Z385,Z385⟩,⟨Z1317,(R (R Z6288 u16 16) u122 122),Z1317,Z1317⟩,⟨(R u107 Z2234 107),(R Z7200 u122 122),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3800⟩,⟨⟨(R Z587 u16 16),(R (R Z5378 u56 56) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1540 30),Z6518,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u113 Z2507 113),Z7419,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R Z5773 u127 127),Z995,Z995⟩,⟨Z1876,Z6823,Z1876,Z1876⟩,(R u128 Z2880 128)⟩,⟨⟨Z277,(R (R Z5077 u78 78) u84 84),Z277,Z277⟩,⟨(R u23 Z1161 23),Z6126,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2064,(R Z7027 u116 116),Z2064,Z2064⟩,Z3496⟩,⟨⟨Z401,(R (R Z5183 u56 56) u78 78),Z401,Z401⟩,⟨(R u92 Z1391 92),Z6334,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2313 109),(R (R Z7315 u16 16) u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3882⟩,⟨⟨(R u109 Z657 109),Z5454,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1589 23),(R Z6646 u122 122),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2529 49),(R Z7479 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4913 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,Z5972,Z1093,Z1093⟩,⟨Z1959,(R Z6874 u116 116),Z1959,Z1959⟩,(R u109 Z3150 109)⟩,⟨⟨Z328,(R Z5097 u78 78),Z328,Z328⟩,⟨Z1213,Z6178,Z1213,Z1213⟩,⟨Z2090,Z7074,Z2090,Z2090⟩,Z3613⟩,⟨⟨Z475,Z5242,Z475,Z475⟩,⟨(R u30 Z1468 30),Z6390,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2330 45),(R (R Z7338 u16 16) u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z4048 u127 127)⟩,⟨⟨Z773,Z5598,Z773,Z773⟩,⟨(R u92 Z1656 92),Z6724,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7572,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4660 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5665,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,(R Z6767 u16 16),Z1772,Z1772⟩,⟨Z2763,Z7674,Z2763,Z2763⟩⟩,⟨⟨Z189,(R Z4990 u127 127),Z189,Z189⟩,⟨Z1122,Z6042,Z1122,Z1122⟩,⟨Z1990,(R Z6929 u16 16),Z1990,Z1990⟩,Z3357⟩,⟨⟨Z365,(R (R Z5134 u56 56) u78 78),Z365,Z365⟩,⟨Z1286,(R Z6250 u16 16),Z1286,Z1286⟩,⟨(R Z2203 u108 108),(R Z7153 u116 116),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3716⟩,⟨⟨(R u43 Z531 43),(R Z5347 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1527 30),Z6464,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨Z2435,(R (R (R Z7390 u16 16) u116 116) u122 122),Z2435,Z2435⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4768 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z933 u84 84),(R (R Z5749 u56 56) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1828 107),Z6794,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2834 u127 127)⟩,⟨⟨Z244,(R Z5060 u78 78),Z244,Z244⟩,⟨(R u23 Z1149 23),Z6092,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2046,Z6976,Z2046,Z2046⟩,Z3454⟩,⟨⟨Z389,(R (R Z5161 u56 56) u78 78),Z389,Z389⟩,⟨Z1327,Z6300,Z1327,Z1327⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R Z7295 u16 16),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,Z3816⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5384 u84 84),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1576,Z6602,Z1576,Z1576⟩,⟨(R u113 Z2512 113),Z7428,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z5782 u127 127),Z1002,Z1002⟩,⟨(R (R Z1888 u108 108) u116 116),Z6833,(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,(R Z2889 u116 116)⟩,⟨⟨Z289,(R (R Z5082 u78 78) u84 84),Z289,Z289⟩,⟨(R u23 Z1165 23),Z6142,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2077,(R Z7054 u16 16),Z2077,Z2077⟩,Z3546⟩,⟨⟨Z405,(R Z5196 u84 84),Z405,Z405⟩,⟨(R u92 Z1442 92),(R Z6344 u122 122),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2317 109),(R Z7320 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3976⟩,⟨⟨(R u109 Z664 109),Z5466,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,(R Z6674 u116 116),Z1601,Z1601⟩,⟨(R u113 Z2554 113),Z7506,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4452⟩⟩,⟨⟨⟨Z141,(R (R Z4917 u56 56) u78 78),Z141,Z141⟩,⟨(R u30 Z1097 30),Z5980,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1967,Z6887,Z1967,Z1967⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨Z335,(R Z5116 u78 78),Z335,Z335⟩,⟨Z1241,Z6190,Z1241,Z1241⟩,⟨Z2094,(R Z7090 u116 116),Z2094,Z2094⟩,Z3620⟩,⟨⟨Z484,(R Z5254 u56 56),Z484,Z484⟩,⟨Z1505,Z6402,Z1505,Z1505⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7345 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z4064⟩,⟨⟨Z808,Z5609,Z808,Z808⟩,⟨(R u128 Z1661 128),(R Z6732 u16 16),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R Z2654 u56 56) u60 60),Z7609,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4733 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5671 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1777,(R Z6775 u16 16),Z1777,Z1777⟩,⟨Z2773,Z7682,Z2773,Z2773⟩⟩,⟨⟨(R Z193 u84 84),Z5002,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1128,Z6050,Z1128,Z1128⟩,⟨Z1994,Z6939,Z1994,Z1994⟩,Z3378⟩,⟨⟨(R Z377 u16 16),(R Z5143 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1302,(R Z6270 u16 16),Z1302,Z1302⟩,⟨(R u43 Z2213 43),(R Z7163 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3760⟩,⟨⟨(R u107 Z548 107),(R (R Z5362 u84 84) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1531 30),(R Z6476 u116 116),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7403,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4792 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z5761,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1849,Z6802,Z1849,Z1849⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨Z267,(R Z5066 u78 78),Z267,Z267⟩,⟨(R u23 Z1153 23),(R Z6108 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2050,(R Z6980 u122 122),Z2050,Z2050⟩,Z3464⟩,⟨⟨Z393,(R Z5167 u78 78),Z393,Z393⟩,⟨(R u92 Z1347 92),Z6308,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2249 43),(R (R Z7302 u16 16) u116 116),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3847⟩,⟨⟨(R u92 Z603 92),(R (R Z5402 u84 84) u127 127),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u23 Z1580 23),(R Z6612 u116 116),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2517 113),(R Z7442 u122 122),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4890 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1044 23),(R Z5824 u56 56),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1918 109),(R Z6858 u116 116),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2911 49)⟩,⟨⟨(R Z297 u78 78),(R Z5089 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1173 23),Z6154,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2081,(R Z7060 u16 16),Z2081,Z2081⟩,Z3560⟩,⟨⟨(R u65 Z434 65),(R Z5201 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6358,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2322 109),(R (R Z7327 u16 16) u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z4000⟩,⟨⟨(R Z747 u16 16),(R Z5472 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6690,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2575,Z7519,Z2575,Z2575⟩,Z4480⟩⟩,⟨⟨⟨Z161,Z4927,Z161,Z161⟩,⟨(R u30 Z1103 30),Z6002,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1975,Z6895,Z1975,Z1975⟩,(R Z3236 u64 64)⟩,⟨⟨Z348,(R Z5120 u78 78),Z348,Z348⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z6214 u116 116),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2100,Z7101,Z2100,Z2100⟩,Z3639⟩,⟨⟨Z495,(R Z5267 u127 127),Z495,Z495⟩,⟨Z1510,Z6420,Z1510,Z1510⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7373 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z4084⟩,⟨⟨Z812,(R Z5613 u56 56),Z812,Z812⟩,⟨(R u128 Z1671 128),Z6736,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2708 113),Z7619,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4592,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z826 u78 78),(R Z5646 u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1731,Z6744,Z1731,Z1731⟩,⟨(R u113 Z2720 113),(R Z7662 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z174,Z4956,Z174,Z174⟩,⟨Z1108,Z6014,Z1108,Z1108⟩,⟨Z1982,(R Z6917 u16 16),Z1982,Z1982⟩,(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨⟨Z353,(R Z5127 u78 78),Z353,Z353⟩,⟨Z1255,(R Z6236 u16 16),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7114,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3675⟩,⟨⟨(R Z507 u78 78),(R Z5276 u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1517 u94 94),Z6434,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7379 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4757 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R Z5698 u56 56),Z907,Z907⟩,⟨Z1782,Z6782,Z1782,Z1782⟩,⟨(R Z2784 u126 126),(R Z7809 u116 116),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z5016,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,Z6074,Z1140,Z1140⟩,⟨Z2020,Z6953,Z2020,Z2020⟩,Z3418⟩,⟨⟨Z382,(R Z5150 u78 78),Z382,Z382⟩,⟨(R u30 Z1312 30),(R Z6280 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2224 43),(R Z7182 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3794⟩,⟨⟨(R u107 Z558 107),(R Z5374 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u62 (R u30 Z1537 30) 62),(R Z6488 u122 122),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u49 Z2490 49),Z7411,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z4188 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4839,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z5768,Z990,Z990⟩,⟨Z1864,(R Z6813 u116 116),Z1864,Z1864⟩,(R u128 Z2874 128)⟩,⟨⟨Z272,(R (R Z5073 u78 78) u84 84),Z272,Z272⟩,⟨(R u23 Z1158 23),Z6118,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2058,Z7023,Z2058,Z2058⟩,Z3491⟩,⟨⟨Z398,(R (R Z5177 u78 78) u127 127),Z398,Z398⟩,⟨(R u92 Z1387 92),Z6328,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2309 45),(R Z7309 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3875⟩,⟨⟨(R u45 Z628 45),Z5444,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u23 Z1586 23),Z6630,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2525 49),Z7470,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4910 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1089 u87 87),Z5962,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1943,Z6870,Z1943,Z1943⟩,(R u43 Z3018 43)⟩,⟨⟨Z309,(R Z5094 u78 78),Z309,Z309⟩,⟨(R u23 Z1206 23),(R Z6170 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2087,Z7068,Z2087,Z2087⟩,Z3601⟩,⟨⟨Z459,(R Z5221 u127 127),Z459,Z459⟩,⟨(R u92 (R Z1460 u84 84) 92),(R Z6384 u116 116),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 Z2327 109),(R Z7335 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z4020⟩,⟨⟨Z753,Z5593,Z753,Z753⟩,⟨Z1625,(R Z6715 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2614 113),(R Z7557 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4500 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4624,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5662 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z6764 u16 16),Z1756,Z1756⟩,⟨Z2734,Z7669,Z2734,Z2734⟩⟩,⟨⟨Z182,Z4985,Z182,Z182⟩,⟨(R u30 Z1112 30),Z6032,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1987,(R Z6926 u16 16),Z1987,Z1987⟩,Z3326⟩,⟨⟨Z359,(R Z5131 u78 78),Z359,Z359⟩,⟨Z1279,(R Z6244 u16 16),Z1279,Z1279⟩,⟨Z2177,Z7148,Z2177,Z2177⟩,Z3691⟩,⟨⟨Z512,(R Z5340 u84 84),Z512,Z512⟩,⟨(R u62 (R u30 Z1523 30) 62),(R Z6444 u122 122),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7386 u16 16) u122 122),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4763 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),Z5712,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1818 107),(R Z6788 u116 116),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u23 Z2807 23),(R Z7834 u116 116),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5043 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1145 u94 94),Z6086,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2041,(R Z6966 u116 116),Z2041,Z2041⟩,Z3439⟩,⟨⟨Z386,(R (R Z5156 u78 78) u127 127),Z386,Z386⟩,⟨(R u30 Z1324 30),Z6294,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2235 107),(R Z7246 u122 122),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3810⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5381 u84 84) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1572,Z6522,Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z7420,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,(R Z5775 u56 56),Z996,Z996⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z6824 u116 116),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,(R u128 Z2881 128)⟩,⟨⟨Z283,(R (R Z5078 u78 78) u84 84),Z283,Z283⟩,⟨(R u23 Z1162 23),Z6128,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2067,(R (R Z7029 u116 116) u122 122),Z2067,Z2067⟩,Z3498⟩,⟨⟨Z402,(R (R Z5186 u78 78) u127 127),Z402,Z402⟩,⟨(R u92 Z1394 92),Z6336,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2314 109),(R Z7316 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3883⟩,⟨⟨(R u109 Z659 109),(R Z5463 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1590 23),(R Z6654 u116 116),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2530 49),(R Z7480 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4914 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1094 u87 87),Z5974,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,Z6884,Z1962,Z1962⟩,(R u109 Z3151 109)⟩,⟨⟨Z330,(R (R Z5098 u56 56) u78 78),Z330,Z330⟩,⟨Z1215,Z6182,Z1215,Z1215⟩,⟨Z2091,(R Z7077 u116 116),Z2091,Z2091⟩,Z3614⟩,⟨⟨Z478,(R Z5246 u127 127),Z478,Z478⟩,⟨(R u30 Z1471 30),Z6392,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2331 45),(R Z7339 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z4052 u78 78)⟩,⟨⟨Z774,Z5603,Z774,Z774⟩,⟨(R u128 (R u92 Z1658 92) 128),Z6725,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7573 u116 116),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4692 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R Z6768 u16 16),Z1774,Z1774⟩,⟨Z2764,(R Z7678 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R Z190 u84 84),Z4992,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,Z6044,Z1124,Z1124⟩,⟨Z1991,Z6932,Z1991,Z1991⟩,Z3372⟩,⟨⟨Z366,(R (R Z5137 u78 78) u127 127),Z366,Z366⟩,⟨Z1287,(R Z6252 u16 16),Z1287,Z1287⟩,⟨(R (R Z2204 u108 108) u122 122),Z7155,(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,Z3756⟩,⟨⟨(R u107 Z542 107),(R (R Z5351 u84 84) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z6466,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R Z2456 u64 64),(R Z7392 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,Z5756,Z934,Z934⟩,⟨(R u107 Z1830 107),Z6798,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z247,(R Z5061 u78 78),Z247,Z247⟩,⟨(R u23 Z1150 23),(R Z6094 u122 122),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2047,(R Z6977 u116 116),Z2047,Z2047⟩,Z3455⟩,⟨⟨Z390,(R (R Z5164 u78 78) u127 127),Z390,Z390⟩,⟨(R u92 Z1335 92),Z6302,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2243 43),(R Z7296 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3817⟩,⟨⟨Z596,(R Z5385 u84 84),Z596,Z596⟩,⟨(R u23 Z1577 23),Z6606,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2513 113),(R Z7429 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4224⟩⟩,⟨⟨⟨Z87,(R Z4864 u56 56),Z87,Z87⟩,⟨Z1005,(R (R Z5785 u56 56) u127 127),Z1005,Z1005⟩,⟨(R (R Z1889 u108 108) u116 116),(R Z6837 u122 122),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,Z2893⟩,⟨⟨Z292,(R (R Z5083 u78 78) u84 84),Z292,Z292⟩,⟨(R u23 Z1166 23),Z6148,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2078,(R Z7055 u16 16),Z2078,Z2078⟩,Z3547⟩,⟨⟨Z406,(R Z5197 u84 84),Z406,Z406⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6350,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2319 109),(R Z7321 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3979 u78 78)⟩,⟨⟨(R u30 Z688 30),Z5467,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1604,(R Z6676 u116 116),Z1604,Z1604⟩,⟨(R u113 Z2555 113),(R Z7507 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4472⟩⟩,⟨⟨⟨Z158,(R (R Z4920 u78 78) u127 127),Z158,Z158⟩,⟨Z1098,Z5982,Z1098,Z1098⟩,⟨Z1969,Z6888,Z1969,Z1969⟩,(R Z3232 u64 64)⟩,⟨⟨Z341,(R Z5117 u78 78),Z341,Z341⟩,⟨Z1242,Z6202,Z1242,Z1242⟩,⟨Z2095,Z7091,Z2095,Z2095⟩,Z3632⟩,⟨⟨Z485,(R Z5257 u127 127),Z485,Z485⟩,⟨Z1506,Z6404,Z1506,Z1506⟩,⟨(R u45 Z2336 45),(R Z7347 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z4072⟩,⟨⟨Z809,Z5610,Z809,Z809⟩,⟨(R u92 Z1668 92),Z6733,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2682 49),Z7612,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z5676 u56 56),Z883,Z883⟩,⟨Z1778,(R (R Z6777 u16 16) u122 122),Z1778,Z1778⟩,⟨Z2776,Z7797,Z2776,Z2776⟩⟩,⟨⟨Z194,Z5012,Z194,Z194⟩,⟨Z1131,Z6054,Z1131,Z1131⟩,⟨Z1995,Z6940,Z1995,Z1995⟩,Z3380⟩,⟨⟨(R Z378 u16 16),(R (R Z5144 u56 56) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1304,(R Z6272 u16 16),Z1304,Z1304⟩,⟨(R u43 Z2214 43),(R Z7164 u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3761⟩,⟨⟨(R u107 Z551 107),(R Z5363 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z6478,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7405,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4793 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z5762,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1850,(R Z6804 u122 122),Z1850,Z1850⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z268,(R Z5067 u78 78),Z268,Z268⟩,⟨(R u23 Z1154 23),Z6110,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2051,Z7016,Z2051,Z2051⟩,Z3465⟩,⟨⟨Z394,(R (R Z5168 u56 56) u78 78),Z394,Z394⟩,⟨(R (R Z1358 u94 94) u122 122),Z6318,(R (R Z1358 u94 94) u122 122),(R (R Z1358 u94 94) u122 122)⟩,⟨(R u43 Z2251 43),(R Z7303 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3854⟩,⟨⟨(R u92 Z605 92),(R (R Z5404 u56 56) u84 84),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u23 Z1581 23),Z6616,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2518 113),(R Z7463 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z4264 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4905 u78 78) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1067,(R (R Z5859 u56 56) u127 127),Z1067,Z1067⟩,⟨(R u109 Z1924 109),Z6863,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z298 u78 78),(R Z5090 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1174 23),Z6156,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2082,(R Z7062 u16 16),Z2082,Z2082⟩,Z3572⟩,⟨⟨(R u65 Z437 65),(R (R Z5204 u56 56) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1451 92),Z6370,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2323 109),(R Z7328 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z4004⟩,⟨⟨(R Z748 u16 16),Z5475,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1621 u127 127),Z6692,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2576 49),(R Z7541 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4484⟩⟩,⟨⟨⟨Z162,(R Z4936 u127 127),Z162,Z162⟩,⟨(R u30 Z1104 30),Z6006,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1976,(R Z6896 u116 116),Z1976,Z1976⟩,Z3237⟩,⟨⟨(R Z349 u87 87),(R Z5121 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1251 u87 87),Z6218,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2101,Z7103,Z2101,Z2101⟩,Z3641⟩,⟨⟨Z500,Z5268,Z500,Z500⟩,⟨(R Z1513 u94 94),Z6422,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2356 109),(R Z7374 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z4088⟩,⟨⟨Z813,(R Z5616 u127 127),Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6737,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2712 113),(R Z7623 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4574 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4596,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z827 u78 78),(R (R Z5649 u56 56) u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,Z6745,Z1742,Z1742⟩,⟨(R u113 Z2725 113),Z7664,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z176,Z4979,Z176,Z176⟩,⟨(R u30 Z1109 30),Z6018,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1984,(R Z6918 u16 16),Z1984,Z1984⟩,Z3317⟩,⟨⟨Z354,(R Z5128 u78 78),Z354,Z354⟩,⟨Z1275,(R Z6238 u16 16),Z1275,Z1275⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7115,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3680⟩,⟨⟨(R Z508 u78 78),(R Z5299 u56 56),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1520 30),Z6438,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7383 u16 16) u116 116),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4758 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R (R Z5704 u56 56) u127 127),Z908,Z908⟩,⟨Z1784,Z6785,Z1784,Z1784⟩,⟨(R Z2785 u126 126),Z7819,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5017 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u94 94),Z6080,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2021,Z6956,Z2021,Z2021⟩,Z3432⟩,⟨⟨Z383,(R Z5151 u78 78),Z383,Z383⟩,⟨(R u30 Z1313 30),(R Z6284 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2225 43),(R (R Z7183 u16 16) u116 116),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3795⟩,⟨⟨Z565,(R Z5375 u84 84),Z565,Z565⟩,⟨(R u62 (R u30 Z1538 30) 62),Z6510,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u49 Z2496 49),Z7417,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4845 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z5769,Z992,Z992⟩,⟨Z1867,Z6814,Z1867,Z1867⟩,(R u128 Z2875 128)⟩,⟨⟨Z273,(R (R Z5075 u78 78) u84 84),Z273,Z273⟩,⟨(R u23 Z1159 23),Z6120,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2060,Z7024,Z2060,Z2060⟩,Z3493⟩,⟨⟨Z399,(R (R Z5179 u56 56) u78 78),Z399,Z399⟩,⟨(R u92 Z1388 92),(R Z6330 u116 116),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2310 45),(R Z7312 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3880⟩,⟨⟨(R u45 Z631 45),(R Z5450 u56 56),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u23 Z1587 23),(R Z6634 u116 116),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u49 Z2526 49),(R Z7474 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4911 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1090 u87 87),(R Z5968 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1955,Z6871,Z1955,Z1955⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u23 Z310 23),(R Z5095 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1207 23),(R Z6172 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2088,Z7069,Z2088,Z2088⟩,Z3602⟩,⟨⟨Z471,Z5235,Z471,Z471⟩,⟨Z1466,Z6386,Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R Z7336 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z4032⟩,⟨⟨Z758,(R Z5594 u56 56),Z758,Z758⟩,⟨(R u30 Z1627 30),Z6716,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2617 113),(R Z7558 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4512 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4636 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5663,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R Z6765 u16 16),Z1768,Z1768⟩,⟨(R u62 Z2754 62),Z7670,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z185,Z4986,Z185,Z185⟩,⟨(R u30 Z1113 30),Z6034,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1988,(R (R Z6927 u16 16) u116 116),Z1988,Z1988⟩,Z3328⟩,⟨⟨Z360,(R Z5132 u78 78),Z360,Z360⟩,⟨Z1281,(R Z6246 u16 16),Z1281,Z1281⟩,⟨Z2178,Z7149,Z2178,Z2178⟩,Z3708⟩,⟨⟨(R u43 Z519 43),(R Z5341 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1525 30),Z6450,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7388 u16 16) u116 116),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4764 u56 56) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z931 u84 84),(R Z5716 u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1819 107),Z6789,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2816,(R Z7843 u116 116),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5057 u78 78) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1146 u94 94),Z6088,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2043,Z6967,Z2043,Z2043⟩,Z3451⟩,⟨⟨Z387,(R Z5159 u78 78),Z387,Z387⟩,⟨(R u30 Z1325 30),Z6296,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2237 107),(R Z7293 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3811⟩,⟨⟨(R Z589 u28 28),(R Z5382 u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u23 Z1574 23),(R Z6526 u122 122),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2510 113),Z7426,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z5778 u127 127),Z999,Z999⟩,⟨(R Z1885 u108 108),Z6825,(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2882⟩,⟨⟨Z285,(R (R Z5080 u78 78) u84 84),Z285,Z285⟩,⟨(R u23 Z1163 23),Z6138,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2072 u56 56),(R Z7048 u116 116),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z3517⟩,⟨⟨Z403,(R (R (R Z5189 u56 56) u78 78) u127 127),Z403,Z403⟩,⟨Z1397,Z6338,Z1397,Z1397⟩,⟨(R u109 Z2315 109),(R Z7317 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3884⟩,⟨⟨(R u109 Z660 109),Z5464,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,Z6658,Z1591,Z1591⟩,⟨(R u49 Z2531 49),Z7483,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4915 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5976,Z1095,Z1095⟩,⟨Z1965,(R Z6885 u16 16),Z1965,Z1965⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨Z331,(R (R Z5101 u78 78) u127 127),Z331,Z331⟩,⟨Z1218,Z6186,Z1218,Z1218⟩,⟨Z2092,Z7078,Z2092,Z2092⟩,Z3618⟩,⟨⟨Z480,Z5247,Z480,Z480⟩,⟨Z1503,(R Z6394 u122 122),Z1503,Z1503⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7340 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z4056⟩,⟨⟨Z775,(R Z5604 u56 56),Z775,Z775⟩,⟨Z1659,(R Z6726 u116 116),Z1659,Z1659⟩,⟨(R Z2651 u56 56),Z7574,(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4696 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R Z6773 u16 16),Z1775,Z1775⟩,⟨Z2770,(R Z7679 u116 116),Z2770,Z2770⟩⟩,⟨⟨(R Z191 u84 84),(R Z4998 u56 56),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1125,Z6046,Z1125,Z1125⟩,⟨Z1992,Z6933,Z1992,Z1992⟩,Z3375⟩,⟨⟨Z369,(R Z5138 u78 78),Z369,Z369⟩,⟨Z1292,(R Z6262 u16 16),Z1292,Z1292⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z7158 u116 116),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,Z3758⟩,⟨⟨(R u107 Z545 107),(R Z5353 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u62 (R u30 Z1529 30) 62),Z6472,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R Z2457 u16 16),Z7398,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4789 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z941 23),(R Z5757 u56 56),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1833,Z6800,Z1833,Z1833⟩,(R Z2836 u87 87)⟩,⟨⟨Z262,(R Z5063 u78 78),Z262,Z262⟩,⟨(R u23 Z1151 23),Z6102,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2048,Z6978,Z2048,Z2048⟩,Z3460⟩,⟨⟨Z391,(R Z5165 u78 78),Z391,Z391⟩,⟨(R u92 Z1336 92),Z6304,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2246 43),(R Z7299 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3823⟩,⟨⟨(R u92 Z599 92),(R Z5398 u84 84),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1578,Z6608,Z1578,Z1578⟩,⟨(R u113 Z2515 113),Z7430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4232⟩⟩,⟨⟨⟨Z88,(R Z4867 u127 127),Z88,Z88⟩,⟨Z1008,Z5790,Z1008,Z1008⟩,⟨Z1890,Z6856,Z1890,Z1890⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5084 u56 56) u78 78) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1167 23),(R Z6150 u116 116),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2079,(R Z7056 u16 16),Z2079,Z2079⟩,Z3553⟩,⟨⟨(R u1 Z414 1),(R Z5198 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1445 92),Z6352,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2320 109),(R Z7324 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3980 u78 78)⟩,⟨⟨(R Z693 u16 16),Z5468,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,(R Z6680 u116 116),Z1610,Z1610⟩,⟨(R u113 Z2558 113),Z7508,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4474⟩⟩,⟨⟨⟨Z159,(R Z4921 u84 84),Z159,Z159⟩,⟨(R u30 Z1100 30),Z5984,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1970,Z6889,Z1970,Z1970⟩,(R Z3234 u64 64)⟩,⟨⟨Z344,(R Z5118 u78 78),Z344,Z344⟩,⟨Z1243,Z6206,Z1243,Z1243⟩,⟨Z2097,Z7092,Z2097,Z2097⟩,Z3635⟩,⟨⟨Z488,Z5258,Z488,Z488⟩,⟨Z1507,Z6406,Z1507,Z1507⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7350 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z4076⟩,⟨⟨Z810,Z5611,Z810,Z810⟩,⟨(R u128 (R u92 Z1669 92) 128),Z6734,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u49 Z2688 49),(R Z7613 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R Z5683 u56 56),Z904,Z904⟩,⟨Z1779,Z6779,Z1779,Z1779⟩,⟨Z2779,(R Z7798 u116 116),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),Z5013,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,Z6056,Z1133,Z1133⟩,⟨Z2006,(R Z6941 u116 116),Z2006,Z2006⟩,Z3399⟩,⟨⟨(R Z379 u16 16),(R (R Z5147 u78 78) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1305,(R (R Z6274 u16 16) u116 116),Z1305,Z1305⟩,⟨(R u43 Z2221 43),Z7167,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3762⟩,⟨⟨(R u107 Z554 107),(R Z5366 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1533 30),Z6480,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u128 Z2477 128),(R Z7406 u116 116),(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4795 u56 56) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z5763,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1853,Z6806,Z1853,Z1853⟩,(R u128 Z2868 128)⟩,⟨⟨Z269,(R Z5068 u78 78),Z269,Z269⟩,⟨(R u23 Z1155 23),Z6112,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2053,(R Z7017 u116 116),Z2053,Z2053⟩,Z3467⟩,⟨⟨Z395,(R (R Z5171 u78 78) u127 127),Z395,Z395⟩,⟨Z1360,Z6320,Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R Z7304 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3861⟩,⟨⟨(R u92 Z608 92),(R (R Z5408 u56 56) u84 84),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1582,Z6618,Z1582,Z1582⟩,⟨(R u113 Z2521 113),Z7465,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4286 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4906 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,Z5956,Z1076,Z1076⟩,⟨(R u109 Z1925 109),Z6865,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2942 u122 122) u123 123)⟩,⟨⟨(R Z299 u78 78),(R Z5091 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1201,Z6158,Z1201,Z1201⟩,⟨Z2084,(R (R Z7063 u16 16) u116 116),Z2084,Z2084⟩,Z3575⟩,⟨⟨(R u65 Z440 65),(R (R Z5207 u84 84) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z6372,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2324 109),(R Z7329 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z4008⟩,⟨⟨(R Z749 u16 16),(R Z5484 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6694 u122 122),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2579 49),Z7543,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4492⟩⟩,⟨⟨⟨Z164,(R Z4939 u84 84),Z164,Z164⟩,⟨Z1105,Z6008,Z1105,Z1105⟩,⟨Z1979,Z6897,Z1979,Z1979⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R Z350 u87 87),(R Z5122 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1252 u84 84) u87 87),Z6222,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7104,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3653⟩,⟨⟨Z501,Z5270,Z501,Z501⟩,⟨(R Z1514 u94 94),Z6426,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2357 109),(R (R Z7375 u16 16) u122 122),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z4100⟩,⟨⟨Z823,(R Z5634 u56 56),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6741,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2713 113),Z7627,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4576 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4600,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z828,Z5653,Z828,Z828⟩,⟨Z1754,(R Z6748 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2726 113),Z7667,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z178,Z4980,Z178,Z178⟩,⟨(R u30 Z1110 30),Z6020,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1985,(R Z6919 u16 16),Z1985,Z1985⟩,Z3318⟩,⟨⟨Z356,(R Z5129 u78 78),Z356,Z356⟩,⟨Z1276,(R Z6240 u16 16),Z1276,Z1276⟩,⟨Z2155,(R Z7116 u122 122),Z2155,Z2155⟩,Z3684⟩,⟨⟨(R Z510 u78 78),(R Z5317 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1521 30),Z6440,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7384 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4760 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z5709,Z926,Z926⟩,⟨(R u43 Z1789 43),Z6786,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2786 u126 126),(R Z7823 u116 116),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5020 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u94 94),(R Z6082 u116 116),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2022,Z6959,Z2022,Z2022⟩,Z3433⟩,⟨⟨Z384,(R Z5152 u78 78),Z384,Z384⟩,⟨(R u30 Z1314 30),(R (R Z6286 u16 16) u122 122),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2232 107),Z7191,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3799⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5377 u84 84),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u62 (R u30 Z1539 30) 62),(R Z6514 u116 116),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u113 Z2506 113),(R Z7418 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z5770 u56 56),Z993,Z993⟩,⟨Z1870,Z6822,Z1870,Z1870⟩,Z2876⟩,⟨⟨Z276,(R (R Z5076 u78 78) u84 84),Z276,Z276⟩,⟨(R u23 Z1160 23),Z6124,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2062,(R Z7025 u122 122),Z2062,Z2062⟩,Z3495⟩,⟨⟨Z400,(R (R Z5182 u78 78) u127 127),Z400,Z400⟩,⟨(R u92 Z1389 92),(R Z6332 u116 116),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2311 45),(R Z7314 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3881⟩,⟨⟨(R u45 Z634 45),(R Z5453 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,Z6638,Z1588,Z1588⟩,⟨(R u49 Z2528 49),Z7475,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4912 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),Z5970,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1956,(R Z6872 u122 122),Z1956,Z1956⟩,(R u45 Z3121 45)⟩,⟨⟨(R u23 Z320 23),(R Z5096 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1209 23),Z6174,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2089,Z7070,Z2089,Z2089⟩,Z3603⟩,⟨⟨Z472,Z5237,Z472,Z472⟩,⟨(R u30 Z1467 30),Z6388,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2329,(R Z7337 u16 16),Z2329,Z2329⟩,(R Z4036 u56 56)⟩,⟨⟨Z772,(R Z5597 u127 127),Z772,Z772⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6719,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2626 u116 116) u123 123),Z7561,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4648 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5664,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R Z6766 u16 16),Z1770,Z1770⟩,⟨(R Z2757 u56 56),(R Z7673 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4987 u56 56),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1115 30),(R Z6040 u16 16),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1989,(R Z6928 u16 16),Z1989,Z1989⟩,Z3339⟩,⟨⟨Z363,(R Z5133 u78 78),Z363,Z363⟩,⟨Z1283,(R Z6248 u16 16),Z1283,Z1283⟩,⟨(R (R Z2202 u108 108) u122 122),Z7152,(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,Z3710⟩,⟨⟨(R u43 Z522 43),(R Z5342 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u62 (R u30 Z1526 30) 62),Z6452,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7389 u16 16) u116 116),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4767 u78 78) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z932 u84 84),(R Z5739 u56 56),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1827 107),(R Z6791 u122 122),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2819⟩,⟨⟨(R u65 Z239 65),(R Z5058 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1147 u94 94),Z6090,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2044,Z6975,Z2044,Z2044⟩,Z3452⟩,⟨⟨Z388,(R Z5160 u78 78),Z388,Z388⟩,⟨(R u30 Z1326 30),Z6298,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2239 107),(R Z7294 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3813⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5383 u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1575,(R Z6528 u122 122),Z1575,Z1575⟩,⟨(R u113 Z2511 113),Z7427,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,(R Z5779 u56 56),Z1001,Z1001⟩,⟨(R (R Z1887 u108 108) u116 116),(R Z6827 u122 122),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,(R u128 Z2886 128)⟩,⟨⟨Z286,(R (R Z5081 u78 78) u84 84),Z286,Z286⟩,⟨(R u23 Z1164 23),Z6140,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2076,(R Z7053 u16 16),Z2076,Z2076⟩,Z3540⟩,⟨⟨Z404,(R Z5195 u84 84),Z404,Z404⟩,⟨(R u92 Z1440 92),Z6340,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2316 109),(R (R Z7318 u16 16) u122 122),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3885⟩,⟨⟨(R u109 Z663 109),Z5465,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1592 23),(R Z6666 u122 122),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2532 49),Z7504,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4436⟩⟩,⟨⟨⟨Z139,(R Z4916 u78 78),Z139,Z139⟩,⟨Z1096,Z5978,Z1096,Z1096⟩,⟨Z1966,Z6886,Z1966,Z1966⟩,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨Z333,(R Z5115 u78 78),Z333,Z333⟩,⟨(R Z1227 u56 56),Z6188,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2093,Z7079,Z2093,Z2093⟩,Z3619⟩,⟨⟨Z483,Z5248,Z483,Z483⟩,⟨Z1504,(R Z6396 u122 122),Z1504,Z1504⟩,⟨(R u45 Z2333 45),(R (R Z7341 u16 16) u122 122),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z4060 u84 84)⟩,⟨⟨Z776,Z5608,Z776,Z776⟩,⟨(R u128 Z1660 128),Z6727,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7585,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,(R Z4552 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4720 u56 56) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5668 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1776,(R (R Z6774 u16 16) u116 116),Z1776,Z1776⟩,⟨Z2772,(R (R Z7680 u116 116) u122 122),Z2772,Z2772⟩⟩,⟨⟨(R Z192 u84 84),(R Z5001 u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1127,Z6048,Z1127,Z1127⟩,⟨Z1993,Z6934,Z1993,Z1993⟩,Z3376⟩,⟨⟨Z372,(R Z5142 u78 78),Z372,Z372⟩,⟨Z1301,(R Z6264 u16 16),Z1301,Z1301⟩,⟨(R u43 Z2212 43),Z7160,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3759⟩,⟨⟨(R u107 Z547 107),(R (R Z5359 u56 56) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1530 30),(R Z6474 u116 116),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7399,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4790 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R Z5760 u127 127),Z960,Z960⟩,⟨Z1837,(R Z6801 u116 116),Z1837,Z1837⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨Z263,(R Z5064 u78 78),Z263,Z263⟩,⟨(R u23 Z1152 23),(R Z6106 u16 16),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2049,Z6979,Z2049,Z2049⟩,Z3462⟩,⟨⟨Z392,(R Z5166 u78 78),Z392,Z392⟩,⟨Z1341,Z6306,Z1341,Z1341⟩,⟨(R u43 Z2247 43),(R Z7301 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3830⟩,⟨⟨Z602,(R (R Z5399 u56 56) u84 84),Z602,Z602⟩,⟨Z1579,(R Z6610 u116 116),Z1579,Z1579⟩,⟨(R u113 Z2516 113),Z7431,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4870,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z5792 u56 56),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z6857,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5087 u78 78) u84 84) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1168 23),(R Z6152 u116 116),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2080,(R Z7057 u16 16),Z2080,Z2080⟩,Z3557⟩,⟨⟨(R u1 Z420 1),(R Z5199 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z6356,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u109 Z2321 109),(R Z7326 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3984⟩,⟨⟨(R Z746 u16 16),(R Z5469 u56 56),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1619 u87 87),(R (R Z6682 u116 116) u122 122),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2574 u116 116) u122 122),Z7509,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z4476⟩⟩,⟨⟨⟨Z160,Z4925,Z160,Z160⟩,⟨Z1101,Z6000,Z1101,Z1101⟩,⟨Z1973,Z6890,Z1973,Z1973⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z347 u87 87),(R Z5119 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1248 u84 84) u87 87),Z6210,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2099,Z7095,Z2099,Z2099⟩,Z3637⟩,⟨⟨Z489,(R Z5264 u56 56),Z489,Z489⟩,⟨Z1509,Z6418,Z1509,Z1509⟩,⟨(R u45 Z2338 45),(R (R Z7372 u16 16) u116 116),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z4082⟩,⟨⟨Z811,Z5612,Z811,Z811⟩,⟨(R u128 (R u92 Z1670 92) 128),Z6735,(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u49 Z2694 49),(R Z7618 u116 116),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4753 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,(R Z5689 u56 56),Z905,Z905⟩,⟨Z1780,Z6780,Z1780,Z1780⟩,⟨(R Z2781 u126 126),(R Z7803 u116 116),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z5014,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,Z6070,Z1134,Z1134⟩,⟨Z2017,Z6942,Z2017,Z2017⟩,Z3412⟩,⟨⟨Z380,(R Z5148 u78 78),Z380,Z380⟩,⟨Z1306,(R (R Z6276 u16 16) u116 116),Z1306,Z1306⟩,⟨(R u43 Z2222 43),(R Z7174 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3763⟩,⟨⟨(R u107 Z556 107),(R Z5368 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u62 (R u30 Z1534 30) 62),Z6484,(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u128 Z2481 128),Z7407,(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R (R Z4174 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),(R Z5764 u56 56),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1856,Z6811,Z1856,Z1856⟩,Z2869⟩,⟨⟨Z270,(R (R Z5069 u56 56) u78 78),Z270,Z270⟩,⟨(R u23 Z1156 23),Z6114,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2054,Z7018,Z2054,Z2054⟩,Z3488⟩,⟨⟨Z396,(R Z5172 u78 78),Z396,Z396⟩,⟨(R Z1383 u28 28),Z6322,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),(R Z7307 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3866⟩,⟨⟨(R Z613 u108 108),(R (R (R Z5414 u56 56) u84 84) u127 127),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u23 Z1583 23),Z6620,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨Z2522,Z7468,Z2522,Z2522⟩,(R (R Z4300 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4908 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1077,Z5958,Z1077,Z1077⟩,⟨(R u109 Z1930 109),(R Z6867 u122 122),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u62 Z2965 62)⟩,⟨⟨Z300,(R Z5092 u78 78),Z300,Z300⟩,⟨(R u23 Z1202 23),Z6160,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2085,(R Z7064 u16 16),Z2085,Z2085⟩,Z3578⟩,⟨⟨(R u65 Z449 65),Z5210,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6374,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2325 109),(R (R Z7330 u16 16) u122 122),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z4012⟩,⟨⟨Z751,Z5588,Z751,Z751⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6702 u122 122),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2588 49),(R Z7552 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4496⟩⟩,⟨⟨⟨Z165,(R Z4946 u84 84),Z165,Z165⟩,⟨(R u30 Z1106 30),(R Z6010 u116 116),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1980,Z6898,Z1980,Z1980⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z351 u87 87),(R (R Z5123 u56 56) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1253 u84 84),(R Z6226 u122 122),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7112,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3654⟩,⟨⟨Z505,Z5272,Z505,Z505⟩,⟨(R Z1515 u94 94),(R Z6430 u116 116),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2360 109),(R Z7377 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z4120 u127 127)⟩,⟨⟨(R Z824 u78 78),(R Z5639 u56 56),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6742,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2714 113),Z7640,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4586 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23351 ok23351)
